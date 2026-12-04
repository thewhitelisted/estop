//! Incremental BMC, opt-in k-induction, and mandatory concrete-evaluator soundness oracle.

use std::fmt::Write;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use crate::eval::{EvalWorkspace, MachineState};
use crate::ir::{Expr, ObligationId, ScanMachine, Type, Val};
use crate::smt::encode::{emit_step0_state, emit_step_inputs, emit_step_transition};
use crate::smt::solver::{CheckSat, SolverError, SolverKind, SolverSession, parse_smt_val};

#[derive(Debug, Clone)]
pub struct BmcConfig {
    pub depth: usize,
    pub dt_min: i32,
    pub dt_max: i32,
    pub max_power_cycles: usize,
    pub solver: SolverKind,
    pub timeout_ms: Option<u64>,
    pub kinduction: bool,
    pub dump_smt: Option<PathBuf>,
}

impl Default for BmcConfig {
    fn default() -> Self {
        Self {
            depth: 30,
            dt_min: 10,
            dt_max: 10,
            max_power_cycles: 0,
            solver: SolverKind::Z3,
            timeout_ms: Some(30_000),
            kinduction: false,
            dump_smt: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScanStep {
    pub scan_index: usize,
    pub dt_ms: i32,
    pub power_cycle: bool,
    pub inputs: Vec<Val>,
    pub outputs: Vec<Val>,
    pub state: Vec<Val>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Counterexample {
    pub failing_scan: usize,
    pub violated: Vec<ObligationId>,
    pub steps: Vec<ScanStep>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyStatus {
    Verified { depth: usize },
    Proved { k: usize },
    Counterexample,
    Vacuous,
    Timeout,
}

#[derive(Debug, Clone)]
pub struct BmcResult {
    pub status: VerifyStatus,
    pub counterexample: Option<Counterexample>,
}

/// Run incremental BMC (and opt-in k-induction) on `machine`, cross-checking every `SAT`
/// counterexample bit-for-bit against the concrete Rust evaluator.
pub fn verify_bmc(machine: &ScanMachine, cfg: &BmcConfig) -> Result<BmcResult, SolverError> {
    if cfg.dt_min < 1 || cfg.dt_min > cfg.dt_max {
        return Err(SolverError::Unsupported(format!(
            "invalid dt range [{}..={}] (must satisfy 1 <= dt_min <= dt_max)",
            cfg.dt_min, cfg.dt_max
        )));
    }
    if cfg.kinduction && machine.nodes.iter().any(|e| matches!(e, Expr::ScanIndex)) {
        return Err(SolverError::Unsupported(
            "--kinduction cannot be used when a property references `scan_index`".into(),
        ));
    }

    let record = cfg.dump_smt.is_some();
    let mut sess = SolverSession::spawn(cfg.solver, cfg.timeout_ms, record)?;

    let mut header = String::new();
    emit_step0_state(&mut header, machine, "", true);
    sess.send(&header)?;

    let allow_pwr = cfg.max_power_cycles > 0;

    for k in 0..=cfg.depth {
        let mut step_smt = String::new();
        emit_step_inputs(
            &mut step_smt,
            machine,
            k,
            cfg.dt_min,
            cfg.dt_max,
            allow_pwr,
        );
        emit_step_transition(&mut step_smt, machine, "", k);
        for i in 0..machine.assumes.len() {
            writeln!(step_smt, "(assert assume_{k}_{i})").unwrap();
        }
        if allow_pwr && k >= 1 {
            emit_power_cycle_budget(&mut step_smt, k, cfg.max_power_cycles);
        }
        sess.send(&step_smt)?;

        if machine.obligations.is_empty() {
            continue;
        }

        let any_viol = format_any_viol("", k, machine.obligations.len());
        sess.send(&format!("(push 1)\n(assert {any_viol})\n"))?;

        match sess.check_sat()? {
            CheckSat::Sat => {
                let cex = extract_and_verify_cex(&mut sess, machine, k)?;
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(BmcResult {
                    status: VerifyStatus::Counterexample,
                    counterexample: Some(cex),
                });
            }
            CheckSat::Unsat => {
                sess.send(&format!("(pop 1)\n(assert (not {any_viol}))\n"))?;
            }
            CheckSat::Unknown => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(BmcResult {
                    status: VerifyStatus::Timeout,
                    counterexample: None,
                });
            }
        }
    }

    // Full-horizon vacuity guard: if [[assume]] clauses exist, verify at least one valid trace exists.
    if !machine.assumes.is_empty() {
        match sess.check_sat()? {
            CheckSat::Unsat => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(BmcResult {
                    status: VerifyStatus::Vacuous,
                    counterexample: None,
                });
            }
            CheckSat::Unknown => {
                if let Some(p) = &cfg.dump_smt {
                    sess.dump_transcript(p)?;
                }
                return Ok(BmcResult {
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

    // Opt-in k-induction step case (base case 0..=depth is already proved UNSAT).
    if cfg.kinduction && !machine.obligations.is_empty() {
        // Try k = 1 first (fast path), then cfg.depth if depth > 1.
        let mut candidates = vec![1usize];
        if cfg.depth > 1 {
            candidates.push(cfg.depth);
        }
        for ind_k in candidates {
            if ind_k > cfg.depth {
                continue;
            }
            if run_kinduction_step(machine, cfg, ind_k)? == CheckSat::Unsat {
                return Ok(BmcResult {
                    status: VerifyStatus::Proved { k: ind_k },
                    counterexample: None,
                });
            }
        }
    }

    Ok(BmcResult {
        status: VerifyStatus::Verified { depth: cfg.depth },
        counterexample: None,
    })
}

fn run_kinduction_step(
    machine: &ScanMachine,
    cfg: &BmcConfig,
    k: usize,
) -> Result<CheckSat, SolverError> {
    let mut sess = SolverSession::spawn(cfg.solver, cfg.timeout_ms, false)?;
    let mut smt = String::new();
    // Unconstrained initial state with structural domain invariants.
    emit_step0_state(&mut smt, machine, "", false);

    let allow_pwr = cfg.max_power_cycles > 0;
    for t in 0..=k {
        emit_step_inputs(&mut smt, machine, t, cfg.dt_min, cfg.dt_max, allow_pwr);
        emit_step_transition(&mut smt, machine, "", t);
        for i in 0..machine.assumes.len() {
            writeln!(smt, "(assert assume_{t}_{i})").unwrap();
        }
    }
    if allow_pwr && k >= 1 {
        emit_power_cycle_budget(&mut smt, k, cfg.max_power_cycles);
    }
    // Assume no violations on steps 0..k-1
    for t in 0..k {
        let any_viol = format_any_viol("", t, machine.obligations.len());
        writeln!(smt, "(assert (not {any_viol}))").unwrap();
    }
    // Check if violation is reachable at step k
    let viol_k = format_any_viol("", k, machine.obligations.len());
    writeln!(smt, "(assert {viol_k})").unwrap();

    sess.send(&smt)?;
    sess.check_sat()
}

fn format_any_viol(prefix: &str, k: usize, count: usize) -> String {
    if count == 1 {
        format!("{prefix}viol_{k}_0")
    } else {
        let mut s = String::from("(or");
        for i in 0..count {
            write!(s, " {prefix}viol_{k}_{i}").unwrap();
        }
        s.push(')');
        s
    }
}

fn emit_power_cycle_budget(out: &mut String, max_k: usize, budget: usize) {
    // Sum of (ite pwr_t (_ bv1 16) (_ bv0 16)) for t = 1..=max_k <= budget
    if max_k == 1 {
        if budget == 0 {
            writeln!(out, "(assert (not pwr_1))").unwrap();
        }
        return;
    }
    let mut sum = String::from("(ite pwr_1 (_ bv1 16) (_ bv0 16))");
    for t in 2..=max_k {
        sum = format!("(bvadd {sum} (ite pwr_{t} (_ bv1 16) (_ bv0 16)))");
    }
    writeln!(out, "(assert (bvule {sum} (_ bv{budget} 16)))").unwrap();
}

/// Extract model from solver and run the **mandatory concrete-evaluator soundness oracle**.
fn extract_and_verify_cex(
    sess: &mut SolverSession,
    machine: &ScanMachine,
    failing_k: usize,
) -> Result<Counterexample, SolverError> {
    // Build symbol query list for scans 0..=failing_k
    let mut syms = Vec::new();
    for t in 0..=failing_k {
        syms.push(format!("dt_{t}"));
        syms.push(format!("pwr_{t}"));
        for i in 0..machine.inputs.len() {
            syms.push(format!("x_{t}_{i}"));
        }
        for i in 0..machine.outputs.len() {
            syms.push(format!("o_{}_{i}", t + 1));
        }
        for i in 0..machine.state.len() {
            syms.push(format!("s_{}_{i}", t + 1));
        }
    }
    for i in 0..machine.obligations.len() {
        syms.push(format!("viol_{failing_k}_{i}"));
    }

    let raw_vals = sess.get_values(&syms)?;
    let mut cursor = 0;
    let mut steps = Vec::with_capacity(failing_k + 1);

    for t in 0..=failing_k {
        let Val::I32(dt_ms) = parse_smt_val(&raw_vals[cursor], Type::I32)? else {
            unreachable!()
        };
        cursor += 1;
        let Val::Bool(power_cycle) = parse_smt_val(&raw_vals[cursor], Type::Bool)? else {
            unreachable!()
        };
        cursor += 1;

        let mut inputs = Vec::with_capacity(machine.inputs.len());
        for port in &machine.inputs {
            inputs.push(parse_smt_val(&raw_vals[cursor], port.ty)?);
            cursor += 1;
        }
        let mut outputs = Vec::with_capacity(machine.outputs.len());
        for port in &machine.outputs {
            outputs.push(parse_smt_val(&raw_vals[cursor], port.ty)?);
            cursor += 1;
        }
        let mut state = Vec::with_capacity(machine.state.len());
        for slot in &machine.state {
            state.push(parse_smt_val(&raw_vals[cursor], slot.ty)?);
            cursor += 1;
        }
        steps.push(ScanStep {
            scan_index: t,
            dt_ms,
            power_cycle,
            inputs,
            outputs,
            state,
        });
    }

    let mut smt_violated = Vec::new();
    for i in 0..machine.obligations.len() {
        if parse_smt_val(&raw_vals[cursor], Type::Bool)?.as_bool() {
            smt_violated.push(ObligationId(i as u32));
        }
        cursor += 1;
    }

    // === MANDATORY CONCRETE-EVALUATOR SOUNDNESS ORACLE ===
    let mut eval_state = MachineState::cold_start(machine);
    let mut ws = EvalWorkspace::new(machine);

    for (t, step) in steps.iter().enumerate() {
        let eval_viol = ws
            .step(
                machine,
                &mut eval_state,
                &step.inputs,
                step.dt_ms,
                step.power_cycle,
            )
            .to_vec();
        if !ws.assumes_hold(machine) {
            return Err(SolverError::SoundnessMismatch(format!(
                "assumption violated in concrete replay at scan {t}"
            )));
        }
        if eval_state.outputs != step.outputs {
            return Err(SolverError::SoundnessMismatch(format!(
                "output mismatch at scan {t}: concrete={:?}, smt={:?}",
                eval_state.outputs, step.outputs
            )));
        }
        if eval_state.state != step.state {
            return Err(SolverError::SoundnessMismatch(format!(
                "state mismatch at scan {t}: concrete={:?}, smt={:?}",
                eval_state.state, step.state
            )));
        }
        if t < failing_k && !eval_viol.is_empty() {
            return Err(SolverError::SoundnessMismatch(format!(
                "minimal-depth violation: concrete evaluator triggered {:?} at scan {t} < failing_scan {failing_k}",
                eval_viol
            )));
        }
        if t == failing_k && eval_viol != smt_violated.as_slice() {
            return Err(SolverError::SoundnessMismatch(format!(
                "obligation mismatch at scan {failing_k}: concrete={:?}, smt={:?}",
                eval_viol, smt_violated
            )));
        }
    }

    Ok(Counterexample {
        failing_scan: failing_k,
        violated: smt_violated,
        steps,
    })
}
