//! Two-program behavioral equivalence miter (`estop equiv`) with mandatory dual-machine oracle.

use std::collections::HashMap;
use std::fmt::Write;

use serde::{Deserialize, Serialize};

use crate::eval::{EvalWorkspace, MachineState};
use crate::ir::{Expr, InputId, ObligationId, ObligationKind, ScanMachine, Type, Val};
use crate::smt::bmc::{BmcConfig, VerifyStatus};
use crate::smt::encode::{emit_step_inputs, emit_step_transition, emit_step0_state};
use crate::smt::solver::{CheckSat, SolverError, SolverSession, parse_smt_val};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivStep {
    pub scan_index: usize,
    pub dt_ms: i32,
    pub power_cycle: bool,
    pub inputs: Vec<Val>,
    pub outputs_a: Vec<Val>,
    pub outputs_b: Vec<Val>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivCounterexample {
    pub failing_scan: usize,
    pub mismatching_outputs: Vec<String>,
    pub faults_a: Vec<ObligationId>,
    pub faults_b: Vec<ObligationId>,
    pub steps: Vec<EquivStep>,
}

#[derive(Debug, Clone)]
pub struct EquivResult {
    pub status: VerifyStatus,
    pub counterexample: Option<EquivCounterexample>,
}

fn canonical_name(name: &str, ignore_case: bool) -> String {
    if ignore_case {
        name.to_ascii_lowercase()
    } else {
        name.to_string()
    }
}

fn types_compatible(a: Type, ma: &ScanMachine, b: Type, mb: &ScanMachine) -> bool {
    match (a, b) {
        (Type::Enum(ea), Type::Enum(eb)) => {
            let da = &ma.enums[ea.0 as usize];
            let db = &mb.enums[eb.0 as usize];
            da.variants == db.variants
        }
        _ => a == b,
    }
}

type OutputPairs = Vec<(usize, usize, String)>;

/// Align Machine B's input order to match Machine A's canonical input indices, and return the
/// paired output indices `Vec<(out_idx_a, out_idx_b, canonical_name)>`.
fn align_machines(
    ma: &ScanMachine,
    mb: &ScanMachine,
    ignore_case: bool,
) -> Result<(ScanMachine, OutputPairs), SolverError> {
    // 1. Align inputs
    if ma.inputs.len() != mb.inputs.len() {
        return Err(SolverError::Unsupported(format!(
            "input port count mismatch: program A has {}, program B has {}",
            ma.inputs.len(),
            mb.inputs.len()
        )));
    }
    let mut b_in_by_name: HashMap<String, usize> = HashMap::new();
    for (i, p) in mb.inputs.iter().enumerate() {
        b_in_by_name.insert(canonical_name(&p.name, ignore_case), i);
    }

    // b_to_a[old_b_idx] = a_idx
    let mut b_to_a = vec![0usize; mb.inputs.len()];
    let mut new_b_inputs = Vec::with_capacity(ma.inputs.len());
    for (ai, pa) in ma.inputs.iter().enumerate() {
        let key = canonical_name(&pa.name, ignore_case);
        let &bi = b_in_by_name.get(&key).ok_or_else(|| {
            SolverError::Unsupported(format!(
                "input port `{}` in program A is missing in program B",
                pa.name
            ))
        })?;
        let pb = &mb.inputs[bi];
        if !types_compatible(pa.ty, ma, pb.ty, mb) {
            return Err(SolverError::Unsupported(format!(
                "input port `{}` type mismatch: A has {}, B has {}",
                pa.name,
                pa.ty.display_name(&ma.enums),
                pb.ty.display_name(&mb.enums)
            )));
        }
        b_to_a[bi] = ai;
        new_b_inputs.push(pb.clone());
    }

    let mut mb_aligned = mb.clone();
    mb_aligned.inputs = new_b_inputs;
    for node in &mut mb_aligned.nodes {
        if let Expr::Input(id) = node {
            id.0 = b_to_a[id.0 as usize] as u32;
        }
    }

    // 2. Pair outputs
    if ma.outputs.len() != mb.outputs.len() {
        return Err(SolverError::Unsupported(format!(
            "output port count mismatch: program A has {}, program B has {}",
            ma.outputs.len(),
            mb.outputs.len()
        )));
    }
    let mut b_out_by_name: HashMap<String, usize> = HashMap::new();
    for (i, p) in mb.outputs.iter().enumerate() {
        b_out_by_name.insert(canonical_name(&p.name, ignore_case), i);
    }

    let mut out_pairs = Vec::with_capacity(ma.outputs.len());
    for (ai, pa) in ma.outputs.iter().enumerate() {
        let key = canonical_name(&pa.name, ignore_case);
        let &bi = b_out_by_name.get(&key).ok_or_else(|| {
            SolverError::Unsupported(format!(
                "output port `{}` in program A is missing in program B",
                pa.name
            ))
        })?;
        let pb = &mb.outputs[bi];
        if !types_compatible(pa.ty, ma, pb.ty, mb) {
            return Err(SolverError::Unsupported(format!(
                "output port `{}` type mismatch: A has {}, B has {}",
                pa.name,
                pa.ty.display_name(&ma.enums),
                pb.ty.display_name(&mb.enums)
            )));
        }
        out_pairs.push((ai, bi, pa.name.clone()));
    }

    Ok((mb_aligned, out_pairs))
}

fn runtime_fault_indices(m: &ScanMachine) -> Vec<usize> {
    m.obligations
        .iter()
        .enumerate()
        .filter(|(_, ob)| {
            matches!(
                ob.kind,
                ObligationKind::Overflow | ObligationKind::DivByZero
            )
        })
        .map(|(i, _)| i)
        .collect()
}

fn format_miter_violation(
    k: usize,
    out_pairs: &[(usize, usize, String)],
    faults_a: &[usize],
    faults_b: &[usize],
) -> String {
    let mut terms = Vec::new();
    let kp1 = k + 1;
    for &(ai, bi, _) in out_pairs {
        terms.push(format!("(not (= a_o_{kp1}_{ai} b_o_{kp1}_{bi}))"));
    }
    for &fi in faults_a {
        terms.push(format!("a_viol_{k}_{fi}"));
    }
    for &fi in faults_b {
        terms.push(format!("b_viol_{k}_{fi}"));
    }
    match terms.len() {
        0 => "false".to_string(),
        1 => terms.pop().unwrap(),
        _ => format!("(or {})", terms.join(" ")),
    }
}

/// Run two-program behavioral equivalence BMC (+ opt-in k-induction) with vacuity guard and
/// mandatory dual-machine concrete-evaluator oracle.
pub fn verify_equiv(
    ma: &ScanMachine,
    mb: &ScanMachine,
    cfg: &BmcConfig,
    ignore_case: bool,
) -> Result<EquivResult, SolverError> {
    if cfg.dt_min < 1 || cfg.dt_min > cfg.dt_max {
        return Err(SolverError::Unsupported(format!(
            "invalid dt range [{}..={}]",
            cfg.dt_min, cfg.dt_max
        )));
    }
    if cfg.kinduction
        && (ma.nodes.iter().any(|e| matches!(e, Expr::ScanIndex))
            || mb.nodes.iter().any(|e| matches!(e, Expr::ScanIndex)))
    {
        return Err(SolverError::Unsupported(
            "--kinduction cannot be used when an assumption references `scan_index`".into(),
        ));
    }

    let (mb_aligned, out_pairs) = align_machines(ma, mb, ignore_case)?;
    let faults_a = runtime_fault_indices(ma);
    let faults_b = runtime_fault_indices(&mb_aligned);

    let record = cfg.dump_smt.is_some();
    let mut sess = SolverSession::spawn(cfg.solver, cfg.timeout_ms, record)?;

    let mut header = String::new();
    emit_step0_state(&mut header, ma, "a_", true);
    emit_step0_state(&mut header, &mb_aligned, "b_", true);
    sess.send(&header)?;

    let allow_pwr = cfg.max_power_cycles > 0;

    for k in 0..=cfg.depth {
        let mut step_smt = String::new();
        emit_step_inputs(&mut step_smt, ma, k, cfg.dt_min, cfg.dt_max, allow_pwr);
        emit_step_transition(&mut step_smt, ma, "a_", k);
        emit_step_transition(&mut step_smt, &mb_aligned, "b_", k);
        for i in 0..ma.assumes.len() {
            writeln!(step_smt, "(assert a_assume_{k}_{i})").unwrap();
        }
        if allow_pwr && k >= 1 {
            emit_pwr_budget(&mut step_smt, k, cfg.max_power_cycles);
        }
        sess.send(&step_smt)?;

        let viol = format_miter_violation(k, &out_pairs, &faults_a, &faults_b);
        if viol == "false" {
            continue;
        }
        sess.send(&format!("(push 1)\n(assert {viol})\n"))?;

        match sess.check_sat()? {
            CheckSat::Sat => {
                let cex = extract_and_verify_equiv_cex(
                    &mut sess,
                    ma,
                    &mb_aligned,
                    &out_pairs,
                    &faults_a,
                    &faults_b,
                    k,
                )?;
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(EquivResult {
                    status: VerifyStatus::Counterexample,
                    counterexample: Some(cex),
                });
            }
            CheckSat::Unsat => {
                sess.send(&format!("(pop 1)\n(assert (not {viol}))\n"))?;
            }
            CheckSat::Unknown => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(EquivResult {
                    status: VerifyStatus::Timeout,
                    counterexample: None,
                });
            }
        }
    }

    // Full-horizon vacuity guard when [[assume]] clauses are present.
    if !ma.assumes.is_empty() {
        match sess.check_sat()? {
            CheckSat::Unsat => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(EquivResult {
                    status: VerifyStatus::Vacuous,
                    counterexample: None,
                });
            }
            CheckSat::Unknown => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(EquivResult {
                    status: VerifyStatus::Timeout,
                    counterexample: None,
                });
            }
            CheckSat::Sat => {}
        }
    }

    if let Some(p) = &cfg.dump_smt {
        sess.dump_transcript(p)?;
    }

    if cfg.kinduction {
        let mut candidates = vec![1usize];
        if cfg.depth > 1 {
            candidates.push(cfg.depth);
        }
        for ind_k in candidates {
            if ind_k > cfg.depth {
                continue;
            }
            if run_equiv_kinduction(
                ma,
                &mb_aligned,
                &out_pairs,
                &faults_a,
                &faults_b,
                cfg,
                ind_k,
            )? == CheckSat::Unsat
            {
                return Ok(EquivResult {
                    status: VerifyStatus::Proved { k: ind_k },
                    counterexample: None,
                });
            }
        }
    }

    Ok(EquivResult {
        status: VerifyStatus::Verified { depth: cfg.depth },
        counterexample: None,
    })
}

fn run_equiv_kinduction(
    ma: &ScanMachine,
    mb: &ScanMachine,
    out_pairs: &[(usize, usize, String)],
    faults_a: &[usize],
    faults_b: &[usize],
    cfg: &BmcConfig,
    k: usize,
) -> Result<CheckSat, SolverError> {
    let mut sess = SolverSession::spawn(cfg.solver, cfg.timeout_ms, false)?;
    let mut smt = String::new();
    emit_step0_state(&mut smt, ma, "a_", false);
    emit_step0_state(&mut smt, mb, "b_", false);

    let allow_pwr = cfg.max_power_cycles > 0;
    for t in 0..=k {
        emit_step_inputs(&mut smt, ma, t, cfg.dt_min, cfg.dt_max, allow_pwr);
        emit_step_transition(&mut smt, ma, "a_", t);
        emit_step_transition(&mut smt, mb, "b_", t);
        for i in 0..ma.assumes.len() {
            writeln!(smt, "(assert a_assume_{t}_{i})").unwrap();
        }
    }
    if allow_pwr && k >= 1 {
        emit_pwr_budget(&mut smt, k, cfg.max_power_cycles);
    }
    for t in 0..k {
        let viol = format_miter_violation(t, out_pairs, faults_a, faults_b);
        writeln!(smt, "(assert (not {viol}))").unwrap();
    }
    let viol_k = format_miter_violation(k, out_pairs, faults_a, faults_b);
    writeln!(smt, "(assert {viol_k})").unwrap();
    sess.send(&smt)?;
    sess.check_sat()
}

fn emit_pwr_budget(out: &mut String, max_k: usize, budget: usize) {
    if budget >= max_k {
        return;
    }
    if max_k == 1 {
        if budget == 0 {
            writeln!(out, "(assert (not pwr_1))").unwrap();
        }
        return;
    }
    let mut sum = String::from("(ite pwr_1 (_ bv1 32) (_ bv0 32))");
    for t in 2..=max_k {
        sum = format!("(bvadd {sum} (ite pwr_{t} (_ bv1 32) (_ bv0 32)))");
    }
    writeln!(out, "(assert (bvule {sum} (_ bv{budget} 32)))").unwrap();
}

/// Extract model and run the **mandatory dual-machine concrete-evaluator soundness oracle**.
fn extract_and_verify_equiv_cex(
    sess: &mut SolverSession,
    ma: &ScanMachine,
    mb: &ScanMachine,
    out_pairs: &[(usize, usize, String)],
    faults_a: &[usize],
    faults_b: &[usize],
    failing_k: usize,
) -> Result<EquivCounterexample, SolverError> {
    let mut syms = Vec::new();
    for t in 0..=failing_k {
        syms.push(format!("dt_{t}"));
        syms.push(format!("pwr_{t}"));
        for i in 0..ma.inputs.len() {
            syms.push(format!("x_{t}_{i}"));
        }
        for i in 0..ma.outputs.len() {
            syms.push(format!("a_o_{}_{i}", t + 1));
        }
        for i in 0..mb.outputs.len() {
            syms.push(format!("b_o_{}_{i}", t + 1));
        }
    }
    for &fi in faults_a {
        syms.push(format!("a_viol_{failing_k}_{fi}"));
    }
    for &fi in faults_b {
        syms.push(format!("b_viol_{failing_k}_{fi}"));
    }

    let raw = sess.get_values(&syms)?;
    let mut cursor = 0;
    let mut steps = Vec::with_capacity(failing_k + 1);

    for t in 0..=failing_k {
        let Val::I32(dt_ms) = parse_smt_val(&raw[cursor], Type::I32)? else {
            unreachable!()
        };
        cursor += 1;
        let Val::Bool(power_cycle) = parse_smt_val(&raw[cursor], Type::Bool)? else {
            unreachable!()
        };
        cursor += 1;

        let mut inputs = Vec::with_capacity(ma.inputs.len());
        for port in &ma.inputs {
            inputs.push(parse_smt_val(&raw[cursor], port.ty)?);
            cursor += 1;
        }
        let mut outputs_a = Vec::with_capacity(ma.outputs.len());
        for port in &ma.outputs {
            outputs_a.push(parse_smt_val(&raw[cursor], port.ty)?);
            cursor += 1;
        }
        let mut outputs_b = Vec::with_capacity(mb.outputs.len());
        for port in &mb.outputs {
            outputs_b.push(parse_smt_val(&raw[cursor], port.ty)?);
            cursor += 1;
        }
        steps.push(EquivStep {
            scan_index: t,
            dt_ms,
            power_cycle,
            inputs,
            outputs_a,
            outputs_b,
        });
    }

    let mut smt_faults_a = Vec::new();
    for &fi in faults_a {
        if parse_smt_val(&raw[cursor], Type::Bool)?.as_bool() {
            smt_faults_a.push(ObligationId(fi as u32));
        }
        cursor += 1;
    }
    let mut smt_faults_b = Vec::new();
    for &fi in faults_b {
        if parse_smt_val(&raw[cursor], Type::Bool)?.as_bool() {
            smt_faults_b.push(ObligationId(fi as u32));
        }
        cursor += 1;
    }

    // === MANDATORY DUAL-MACHINE CONCRETE-EVALUATOR ORACLE ===
    let mut st_a = MachineState::cold_start(ma);
    let mut ws_a = EvalWorkspace::new(ma);
    let mut st_b = MachineState::cold_start(mb);
    let mut ws_b = EvalWorkspace::new(mb);

    let mut mismatching_outputs = Vec::new();

    for (t, step) in steps.iter().enumerate() {
        // Translate any Enum InputIds if EnumId numbering differs between A and B
        let inputs_b: Vec<Val> = step
            .inputs
            .iter()
            .enumerate()
            .map(|(i, &v)| match (v, mb.inputs[i].ty) {
                (Val::Enum(_, idx), Type::Enum(eb)) => Val::Enum(eb, idx),
                _ => v,
            })
            .collect();

        let viol_a = ws_a
            .step(ma, &mut st_a, &step.inputs, step.dt_ms, step.power_cycle)
            .to_vec();
        let viol_b = ws_b
            .step(mb, &mut st_b, &inputs_b, step.dt_ms, step.power_cycle)
            .to_vec();

        if !ws_a.assumes_hold(ma) {
            return Err(SolverError::SoundnessMismatch(format!(
                "equiv assumption violated in concrete replay at scan {t}"
            )));
        }
        if st_a.outputs != step.outputs_a {
            return Err(SolverError::SoundnessMismatch(format!(
                "equiv machine A output mismatch at scan {t}: concrete={:?}, smt={:?}",
                st_a.outputs, step.outputs_a
            )));
        }
        if st_b.outputs != step.outputs_b {
            return Err(SolverError::SoundnessMismatch(format!(
                "equiv machine B output mismatch at scan {t}: concrete={:?}, smt={:?}",
                st_b.outputs, step.outputs_b
            )));
        }

        let rt_a: Vec<ObligationId> = viol_a
            .iter()
            .copied()
            .filter(|id| {
                matches!(
                    ma.obligations[id.0 as usize].kind,
                    ObligationKind::Overflow | ObligationKind::DivByZero
                )
            })
            .collect();
        let rt_b: Vec<ObligationId> = viol_b
            .iter()
            .copied()
            .filter(|id| {
                matches!(
                    mb.obligations[id.0 as usize].kind,
                    ObligationKind::Overflow | ObligationKind::DivByZero
                )
            })
            .collect();

        let mut diffs = Vec::new();
        for &(ai, bi, ref name) in out_pairs {
            let va = st_a.outputs[ai];
            let vb = st_b.outputs[bi];
            let equal = match (va, vb) {
                (Val::Enum(_, ia), Val::Enum(_, ib)) => ia == ib,
                _ => va == vb,
            };
            if !equal {
                diffs.push(name.clone());
            }
        }

        if t < failing_k && (!diffs.is_empty() || !rt_a.is_empty() || !rt_b.is_empty()) {
            return Err(SolverError::SoundnessMismatch(format!(
                "equiv minimal-depth violation at scan {t} < {failing_k}: diffs={diffs:?}, rt_a={rt_a:?}, rt_b={rt_b:?}"
            )));
        }
        if t == failing_k {
            if rt_a != smt_faults_a || rt_b != smt_faults_b {
                return Err(SolverError::SoundnessMismatch(format!(
                    "equiv runtime-fault mismatch at scan {t}: concrete=({rt_a:?},{rt_b:?}), smt=({smt_faults_a:?},{smt_faults_b:?})"
                )));
            }
            if diffs.is_empty() && rt_a.is_empty() && rt_b.is_empty() {
                return Err(SolverError::SoundnessMismatch(format!(
                    "equiv SAT at scan {t} but concrete replay found no diff or fault"
                )));
            }
            mismatching_outputs = diffs;
        }
    }

    // Ensure InputId import isn't unused
    let _ = InputId(0);

    Ok(EquivCounterexample {
        failing_scan: failing_k,
        mismatching_outputs,
        faults_a: smt_faults_a,
        faults_b: smt_faults_b,
        steps,
    })
}
