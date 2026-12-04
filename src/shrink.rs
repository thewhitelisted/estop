//! Deterministic 3-pass delta-debugging trace shrinker (Fuzz + SMT `verify` & `equiv` Pass 3).

use crate::eval::{EvalWorkspace, MachineState};
use crate::fuzz::{RawStep, build_counterexample};
use crate::ir::{ObligationId, ObligationKind, ScanMachine, Type, Val};
use crate::smt::{Counterexample, EquivCounterexample, EquivStep};

const DEFAULT_EVAL_CAP: usize = 2000;

#[derive(Debug, Clone, Copy)]
pub struct ShrinkOpts {
    pub dt_min: i32,
    pub dt_max: i32,
    pub max_power_cycles: usize,
    pub max_evals: usize,
}

impl ShrinkOpts {
    pub fn new(dt_min: i32, dt_max: i32, max_power_cycles: usize) -> Self {
        Self {
            dt_min,
            dt_max,
            max_power_cycles,
            max_evals: DEFAULT_EVAL_CAP,
        }
    }

    fn nominal_dt(self) -> i32 {
        10.clamp(self.dt_min, self.dt_max)
    }
}

/// Evaluate `raw` and return `Some(first_failing_scan)` iff every scan `0..=first_failing_scan`
/// satisfies `[[assume]]`, respects fault budgets, and `target_ob` fires at `first_failing_scan`.
fn reproduces_obligation(
    machine: &ScanMachine,
    ws: &mut EvalWorkspace,
    st: &mut MachineState,
    raw: &[RawStep],
    target_ob: ObligationId,
    opts: ShrinkOpts,
    evals: &mut usize,
) -> Option<(usize, Vec<ObligationId>)> {
    if raw.is_empty() || *evals >= opts.max_evals {
        return None;
    }
    if raw[0].power_cycle {
        return None;
    }
    let pwr_count = raw.iter().filter(|s| s.power_cycle).count();
    if pwr_count > opts.max_power_cycles {
        return None;
    }
    for s in raw {
        if s.dt_ms < opts.dt_min || s.dt_ms > opts.dt_max {
            return None;
        }
    }

    *evals += 1;
    st.reset_cold_start(machine);
    for (k, step) in raw.iter().enumerate() {
        let _ = ws.step(machine, st, &step.inputs, step.dt_ms, step.power_cycle);
        if !ws.assumes_hold(machine) {
            return None;
        }
        if ws.violated().contains(&target_ob) {
            return Some((k, ws.violated().to_vec()));
        }
    }
    None
}

/// Full 3-pass deterministic shrinker for fuzz counterexamples:
/// Pass 1 (prefix truncation) -> Pass 2 (DDmin scan deletion) -> Pass 3 (signal & fault simplification).
pub fn shrink_counterexample(
    machine: &ScanMachine,
    cex: &Counterexample,
    opts: ShrinkOpts,
) -> Counterexample {
    let Some(&target_ob) = cex.violated.first() else {
        return cex.clone();
    };

    let mut raw: Vec<RawStep> = cex
        .steps
        .iter()
        .map(|s| RawStep {
            dt_ms: s.dt_ms,
            power_cycle: s.power_cycle,
            inputs: s.inputs.clone(),
        })
        .collect();

    let mut ws = EvalWorkspace::new(machine);
    let mut st = MachineState::cold_start(machine);
    let mut evals = 0usize;

    // Pass 1: Prefix truncation
    if let Some((k, _)) =
        reproduces_obligation(machine, &mut ws, &mut st, &raw, target_ob, opts, &mut evals)
    {
        raw.truncate(k + 1);
    }

    // Pass 2: DDmin scan deletion (chunk sizes from len/2 down to 1)
    let mut chunk = raw.len() / 2;
    while chunk >= 1 && evals < opts.max_evals {
        let mut i = 0;
        let mut changed = false;
        while i + chunk <= raw.len() && raw.len() > 1 && evals < opts.max_evals {
            let mut cand = Vec::with_capacity(raw.len() - chunk);
            cand.extend_from_slice(&raw[..i]);
            cand.extend_from_slice(&raw[i + chunk..]);
            if !cand.is_empty() && cand[0].power_cycle {
                cand[0].power_cycle = false;
            }
            if let Some((k, _)) = reproduces_obligation(
                machine, &mut ws, &mut st, &cand, target_ob, opts, &mut evals,
            ) {
                cand.truncate(k + 1);
                raw = cand;
                changed = true;
            } else {
                i += chunk;
            }
        }
        if !changed {
            chunk /= 2;
        } else {
            chunk = chunk.min(raw.len() / 2);
        }
    }

    // Pass 3: Signal & fault simplification (with binary-search integer shrinking)
    run_pass3(
        machine, &mut ws, &mut st, &mut raw, target_ob, opts, &mut evals,
    );

    let (fail_k, viols) =
        reproduces_obligation(machine, &mut ws, &mut st, &raw, target_ob, opts, &mut 0)
            .unwrap_or((cex.failing_scan, cex.violated.clone()));
    build_counterexample(machine, &raw, fail_k, viols)
}

/// Pass-3-only simplification for SMT `verify` counterexamples (BMC already minimizes scan length `k`).
pub fn simplify_smt_counterexample(
    machine: &ScanMachine,
    cex: &Counterexample,
    opts: ShrinkOpts,
) -> Counterexample {
    let Some(&target_ob) = cex.violated.first() else {
        return cex.clone();
    };
    let mut raw: Vec<RawStep> = cex
        .steps
        .iter()
        .map(|s| RawStep {
            dt_ms: s.dt_ms,
            power_cycle: s.power_cycle,
            inputs: s.inputs.clone(),
        })
        .collect();

    let mut ws = EvalWorkspace::new(machine);
    let mut st = MachineState::cold_start(machine);
    let mut evals = 0usize;

    run_pass3(
        machine, &mut ws, &mut st, &mut raw, target_ob, opts, &mut evals,
    );

    // Re-verify through concrete evaluator oracle; if anything unexpectedly didn't match, keep original.
    if let Some((fail_k, viols)) =
        reproduces_obligation(machine, &mut ws, &mut st, &raw, target_ob, opts, &mut 0)
        && fail_k <= cex.failing_scan
    {
        return build_counterexample(machine, &raw, fail_k, viols);
    }
    cex.clone()
}

fn run_pass3(
    machine: &ScanMachine,
    ws: &mut EvalWorkspace,
    st: &mut MachineState,
    raw: &mut [RawStep],
    target_ob: ObligationId,
    opts: ShrinkOpts,
    evals: &mut usize,
) {
    let nominal = opts.nominal_dt();

    // 3a. Drop unneeded power_cycle flags
    for k in 1..raw.len() {
        if *evals >= opts.max_evals {
            return;
        }
        if raw[k].power_cycle {
            raw[k].power_cycle = false;
            if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_none() {
                raw[k].power_cycle = true;
            }
        }
    }

    // 3b. Snap dt_ms toward nominal
    for k in 0..raw.len() {
        if *evals >= opts.max_evals {
            return;
        }
        let orig = raw[k].dt_ms;
        if orig != nominal {
            raw[k].dt_ms = nominal;
            if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_none() {
                raw[k].dt_ms = orig;
            }
        }
    }

    // 3c. Default entire unused input ports across all scans
    for p in 0..machine.inputs.len() {
        if *evals >= opts.max_evals {
            return;
        }
        let def = machine.inputs[p].default;
        if raw.iter().all(|s| s.inputs[p] == def) {
            continue;
        }
        let saved: Vec<Val> = raw.iter().map(|s| s.inputs[p]).collect();
        for s in raw.iter_mut() {
            s.inputs[p] = def;
        }
        if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_none() {
            for (s, v) in raw.iter_mut().zip(saved) {
                s.inputs[p] = v;
            }
        }
    }

    // 3d. Per-scan input simplification (binary search toward 0 for ints!)
    for k in 0..raw.len() {
        for p in 0..machine.inputs.len() {
            if *evals >= opts.max_evals {
                return;
            }
            let def = machine.inputs[p].default;
            let cur = raw[k].inputs[p];
            if cur == def {
                continue;
            }

            // Try default first
            raw[k].inputs[p] = def;
            if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_some() {
                continue;
            }
            raw[k].inputs[p] = cur;

            // Binary-search integers toward 0
            let ty = machine.inputs[p].ty;
            if ty.is_int() {
                let mut best = cur.as_i64();
                let mut lo: i64 = 0;
                // First try 0 directly if default wasn't 0
                if best != 0 && def.as_i64() != 0 {
                    raw[k].inputs[p] = Val::from_i64_wrapping(ty, 0);
                    if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_some()
                    {
                        continue;
                    }
                    raw[k].inputs[p] = cur;
                }
                while (best - lo).abs() > 1 && *evals < opts.max_evals {
                    let mid = lo + (best - lo) / 2;
                    raw[k].inputs[p] = Val::from_i64_wrapping(ty, mid);
                    if reproduces_obligation(machine, ws, st, raw, target_ob, opts, evals).is_some()
                    {
                        best = mid;
                    } else {
                        lo = mid;
                    }
                }
                raw[k].inputs[p] = Val::from_i64_wrapping(ty, best);
            }
        }
    }
}

/// Pass-3 simplification for SMT `equiv` counterexamples (re-verified by dual concrete oracle).
pub fn simplify_equiv_counterexample(
    ma: &ScanMachine,
    mb: &ScanMachine,
    cex: &EquivCounterexample,
    opts: ShrinkOpts,
    ignore_case: bool,
) -> EquivCounterexample {
    // Align B's input order to A's canonical input order for concrete replay
    let mut b_in_idx = Vec::with_capacity(ma.inputs.len());
    for pa in &ma.inputs {
        let idx = mb
            .inputs
            .iter()
            .position(|pb| {
                if ignore_case {
                    pa.name.eq_ignore_ascii_case(&pb.name)
                } else {
                    pa.name == pb.name
                }
            })
            .unwrap_or(0);
        b_in_idx.push(idx);
    }
    let mut out_pairs = Vec::with_capacity(ma.outputs.len());
    for (ai, pa) in ma.outputs.iter().enumerate() {
        let bi = mb
            .outputs
            .iter()
            .position(|pb| {
                if ignore_case {
                    pa.name.eq_ignore_ascii_case(&pb.name)
                } else {
                    pa.name == pb.name
                }
            })
            .unwrap_or(0);
        out_pairs.push((ai, bi, pa.name.clone()));
    }

    let mut raw: Vec<RawStep> = cex
        .steps
        .iter()
        .map(|s| RawStep {
            dt_ms: s.dt_ms,
            power_cycle: s.power_cycle,
            inputs: s.inputs.clone(),
        })
        .collect();

    let mut ws_a = EvalWorkspace::new(ma);
    let mut st_a = MachineState::cold_start(ma);
    let mut ws_b = EvalWorkspace::new(mb);
    let mut st_b = MachineState::cold_start(mb);
    let mut evals = 0usize;

    let check = |raw: &[RawStep],
                 ws_a: &mut EvalWorkspace,
                 st_a: &mut MachineState,
                 ws_b: &mut EvalWorkspace,
                 st_b: &mut MachineState,
                 evals: &mut usize|
     -> bool {
        if *evals >= opts.max_evals || raw.is_empty() || raw[0].power_cycle {
            return false;
        }
        *evals += 1;
        st_a.reset_cold_start(ma);
        st_b.reset_cold_start(mb);
        let mut inputs_b = vec![Val::Bool(false); mb.inputs.len()];

        for (k, step) in raw.iter().enumerate() {
            for (ai, &v) in step.inputs.iter().enumerate() {
                let bi = b_in_idx[ai];
                inputs_b[bi] = match (v, mb.inputs[bi].ty) {
                    (Val::Enum(_, idx), Type::Enum(eb)) => Val::Enum(eb, idx),
                    _ => v,
                };
            }
            let va = ws_a
                .step(ma, st_a, &step.inputs, step.dt_ms, step.power_cycle)
                .to_vec();
            let vb = ws_b
                .step(mb, st_b, &inputs_b, step.dt_ms, step.power_cycle)
                .to_vec();
            if !ws_a.assumes_hold(ma) {
                return false;
            }
            let rt_a: Vec<ObligationId> = va
                .into_iter()
                .filter(|id| {
                    matches!(
                        ma.obligations[id.0 as usize].kind,
                        ObligationKind::Overflow | ObligationKind::DivByZero
                    )
                })
                .collect();
            let rt_b: Vec<ObligationId> = vb
                .into_iter()
                .filter(|id| {
                    matches!(
                        mb.obligations[id.0 as usize].kind,
                        ObligationKind::Overflow | ObligationKind::DivByZero
                    )
                })
                .collect();

            let mut diffs = Vec::new();
            for &(ai, bi, ref name) in &out_pairs {
                let eq = match (st_a.outputs[ai], st_b.outputs[bi]) {
                    (Val::Enum(_, ia), Val::Enum(_, ib)) => ia == ib,
                    (x, y) => x == y,
                };
                if !eq {
                    diffs.push(name.clone());
                }
            }

            if k < cex.failing_scan {
                if !diffs.is_empty() || !rt_a.is_empty() || !rt_b.is_empty() {
                    return false;
                }
            } else {
                // Must reproduce the exact same failure reason at failing_scan
                return diffs == cex.mismatching_outputs
                    && rt_a == cex.faults_a
                    && rt_b == cex.faults_b;
            }
        }
        false
    };

    let nominal = opts.nominal_dt();

    // 1. Drop unneeded power_cycle flags
    for k in 1..raw.len() {
        if raw[k].power_cycle {
            raw[k].power_cycle = false;
            if !check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
                raw[k].power_cycle = true;
            }
        }
    }

    // 2. Snap dt_ms toward nominal
    for k in 0..raw.len() {
        let orig = raw[k].dt_ms;
        if orig != nominal {
            raw[k].dt_ms = nominal;
            if !check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
                raw[k].dt_ms = orig;
            }
        }
    }

    // 3. Default unused input ports across all scans
    for p in 0..ma.inputs.len() {
        let def = ma.inputs[p].default;
        if raw.iter().all(|s| s.inputs[p] == def) {
            continue;
        }
        let saved: Vec<Val> = raw.iter().map(|s| s.inputs[p]).collect();
        for s in raw.iter_mut() {
            s.inputs[p] = def;
        }
        if !check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
            for (s, v) in raw.iter_mut().zip(saved) {
                s.inputs[p] = v;
            }
        }
    }

    // 4. Per-scan input simplification + binary search ints toward 0
    for k in 0..raw.len() {
        for p in 0..ma.inputs.len() {
            if evals >= opts.max_evals {
                break;
            }
            let def = ma.inputs[p].default;
            let cur = raw[k].inputs[p];
            if cur == def {
                continue;
            }
            raw[k].inputs[p] = def;
            if check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
                continue;
            }
            raw[k].inputs[p] = cur;

            let ty = ma.inputs[p].ty;
            if ty.is_int() {
                let mut best = cur.as_i64();
                let mut lo: i64 = 0;
                if best != 0 && def.as_i64() != 0 {
                    raw[k].inputs[p] = Val::from_i64_wrapping(ty, 0);
                    if check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
                        continue;
                    }
                    raw[k].inputs[p] = cur;
                }
                while (best - lo).abs() > 1 && evals < opts.max_evals {
                    let mid = lo + (best - lo) / 2;
                    raw[k].inputs[p] = Val::from_i64_wrapping(ty, mid);
                    if check(&raw, &mut ws_a, &mut st_a, &mut ws_b, &mut st_b, &mut evals) {
                        best = mid;
                    } else {
                        lo = mid;
                    }
                }
                raw[k].inputs[p] = Val::from_i64_wrapping(ty, best);
            }
        }
    }

    // Rebuild EquivCounterexample concretely
    st_a.reset_cold_start(ma);
    st_b.reset_cold_start(mb);
    let mut inputs_b = vec![Val::Bool(false); mb.inputs.len()];
    let mut steps = Vec::with_capacity(raw.len());
    for (k, step) in raw.iter().enumerate() {
        for (ai, &v) in step.inputs.iter().enumerate() {
            let bi = b_in_idx[ai];
            inputs_b[bi] = match (v, mb.inputs[bi].ty) {
                (Val::Enum(_, idx), Type::Enum(eb)) => Val::Enum(eb, idx),
                _ => v,
            };
        }
        let _ = ws_a.step(ma, &mut st_a, &step.inputs, step.dt_ms, step.power_cycle);
        let _ = ws_b.step(mb, &mut st_b, &inputs_b, step.dt_ms, step.power_cycle);
        steps.push(EquivStep {
            scan_index: k,
            dt_ms: step.dt_ms,
            power_cycle: step.power_cycle,
            inputs: step.inputs.clone(),
            outputs_a: st_a.outputs.clone(),
            outputs_b: st_b.outputs.clone(),
        });
    }

    EquivCounterexample {
        failing_scan: cex.failing_scan,
        mismatching_outputs: cex.mismatching_outputs.clone(),
        faults_a: cex.faults_a.clone(),
        faults_b: cex.faults_b.clone(),
        steps,
    }
}
