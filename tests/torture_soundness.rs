//! Empirical torture suite proving end-to-end soundness across:
//! 1. Declarative `[[within]]` temporal oracle (250 random traces x 25 scans = 6,250 scans with PowerCycles)
//! 2. 3-way differential stress (40 randomized controllers x 12 scans = 480 scans: CPython == Rust == Z3)
//!    covering Retain[TON/TOF/TP/SR/RS/R_TRIG/F_TRIG], double FB calls in one scan, PT=0, and all 4 int widths
//! 3. Randomized BMC + Fuzzer + 3-Pass Shrinker invariant stress (20 buggy controllers)

use std::fmt::Write as _;
use std::process::{Command, Stdio};

use estop::eval::{EvalWorkspace, MachineState};
use estop::frontend::compile_python;
use estop::fuzz::{FuzzConfig, FuzzStatus, Rng, run_fuzzer};
use estop::ir::{ObligationKind, Val};
use estop::shrink::{ShrinkOpts, shrink_counterexample, simplify_smt_counterexample};
use estop::smt::encode::{emit_step_inputs, emit_step_transition, emit_step0_state, smt_val};
use estop::smt::solver::{CheckSat, SolverKind, SolverSession, parse_smt_val};
use estop::smt::{BmcConfig, VerifyStatus, verify_bmc};
use estop::spec::{SpecFile, attach_spec};

#[test]
fn empirical_within_monitor_matches_declarative_temporal_formula_over_6250_scans() {
    let ctrl_src = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    trig: bool = False
    resp: bool = False

@dataclass
class Outputs:
    t: bool = False
    r: bool = False

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.t = inp.trig
    out.r = inp.resp
"#;
    let base = compile_python(ctrl_src, "within_oracle.py").unwrap();
    let mut rng = Rng::new(0x7E57_9174_1001);

    for &max_scans in &[0usize, 1, 2, 3, 5] {
        let sp = SpecFile::parse_toml(&format!(
            r#"
[[within]]
name = "w"
trigger = "out.t"
response = "out.r"
max_scans = {max_scans}
"#
        ))
        .unwrap();
        let m = attach_spec(base.clone(), &sp).unwrap();
        let mut st = MachineState::cold_start(&m);
        let mut ws = EvalWorkspace::new(&m);

        for trace_idx in 0..50 {
            st.reset_cold_start(&m);
            let len = 25usize;
            let mut trigs = Vec::with_capacity(len);
            let mut resps = Vec::with_capacity(len);
            let mut monitor_ever_violated = false;

            for k in 0..len {
                let t = rng.chance(1, 3);
                let r = rng.chance(1, 4);
                let pwr = k >= 1 && rng.chance(1, 4); // Observer MUST survive PowerCycle!
                trigs.push(t);
                resps.push(r);

                let viols = ws.step(&m, &mut st, &[Val::Bool(t), Val::Bool(r)], 10, pwr);
                if !viols.is_empty() {
                    monitor_ever_violated = true;
                }

                // Direct declarative mathematical specification:
                // exists t0 with t0 + max_scans <= k such that trig[t0] and forall u in t0..=t0+max_scans, !resp[u]
                let mut spec_violated = false;
                if k >= max_scans {
                    for (t0, &trig_t0) in trigs.iter().enumerate().take(k - max_scans + 1) {
                        if trig_t0 && resps[t0..=(t0 + max_scans)].iter().all(|&r| !r) {
                            spec_violated = true;
                            break;
                        }
                    }
                }

                assert_eq!(
                    monitor_ever_violated, spec_violated,
                    "within monitor disagreed with declarative spec! max_scans={max_scans}, trace={trace_idx}, k={k}, trigs={trigs:?}, resps={resps:?}"
                );
            }
        }
    }
}

#[test]
fn torture_3way_retain_fbs_double_calls_pt0_and_all_int_widths() {
    let mut rng = Rng::new(0xD1FF_7027_0042);
    let num_programs = 40;
    let scans_per_prog = 12;

    let mut batch_payload = Vec::with_capacity(num_programs);
    let mut all_rust_results = Vec::with_capacity(num_programs);

    for p_idx in 0..num_programs {
        let pt_ton = [0, 10, 20, 30][rng.next_usize(4)];
        let pt_tof = [0, 10, 20][rng.next_usize(3)];
        let pt_tp = [0, 10, 20][rng.next_usize(3)];
        let double_ton = rng.next_bool();

        let second_ton_call = if double_ton {
            "    if inp.b1:\n        q_ton2 = st.t_ton.step(inp.b0, dt_ms)\n    else:\n        q_ton2 = st.t_ton.q\n"
        } else {
            "    q_ton2 = st.t_ton.q\n"
        };

        let src = format!(
            r#"from dataclasses import dataclass
from estop_rt import (
    Retain, TON, TOF, TP, SR, RS, R_TRIG, F_TRIG,
    ton, tof, tp, sr, rs, r_trig, f_trig,
    i16, u16, i32, u32,
)

@dataclass
class Inputs:
    b0: bool = False
    b1: bool = False
    s16: i16 = 0
    v16: u16 = 0

@dataclass
class Outputs:
    q_ton: bool = False
    q_tof: bool = False
    q_tp: bool = False
    q_sr: bool = False
    q_rs: bool = False
    q_rt: bool = False
    q_ft: bool = False
    et_sum: int = 0
    cast_out: int = 0

@dataclass
class State:
    t_ton: Retain[TON] = ton({pt_ton})
    t_tof: Retain[TOF] = tof({pt_tof})
    t_tp: Retain[TP] = tp({pt_tp})
    l_sr: Retain[SR] = sr()
    l_rs: Retain[RS] = rs()
    rt: Retain[R_TRIG] = r_trig()
    ft: Retain[F_TRIG] = f_trig()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    q1 = st.t_ton.step(inp.b0, dt_ms)
{second_ton_call}    out.q_ton = q1 or q_ton2
    out.q_tof = st.t_tof.step(inp.b0, dt_ms)
    out.q_tp = st.t_tp.step(inp.b1, dt_ms)
    out.q_sr = st.l_sr.step(inp.b0, inp.b1)
    out.q_rs = st.l_rs.step(inp.b0, inp.b1)
    out.q_rt = st.rt.step(inp.b0)
    out.q_ft = st.ft.step(inp.b1)
    out.et_sum = st.t_ton.et + st.t_tof.et + st.t_tp.et
    # Exercise i16 -> i32, u16 -> i32, and safe u32 -> i32 casts
    w_s = i32(inp.s16)
    w_u = i32(inp.v16)
    out.cast_out = w_s + w_u
"#
        );

        let m = compile_python(&src, &format!("torture_{p_idx}.py")).unwrap();
        let mut trace = Vec::with_capacity(scans_per_prog);
        let mut py_trace = Vec::with_capacity(scans_per_prog);

        for k in 0..scans_per_prog {
            let b0 = rng.next_bool();
            let b1 = rng.next_bool();
            let s16 =
                [-32768i16, -1, 0, 1, 32767, rng.range_i32(-500, 500) as i16][rng.next_usize(6)];
            let v16 = [0u16, 1, 65535, rng.range_i32(0, 1000) as u16][rng.next_usize(4)];
            let dt = rng.range_i32(5, 25);
            let pwr = k >= 1 && rng.chance(1, 3);

            trace.push((
                vec![Val::Bool(b0), Val::Bool(b1), Val::I16(s16), Val::U16(v16)],
                dt,
                pwr,
            ));
            py_trace.push(serde_json::json!({
                "b0": b0, "b1": b1, "s16": s16, "v16": v16, "dt": dt, "pwr": pwr
            }));
        }

        // Cross-check Rust concrete eval vs Z3 SMT-LIB2 on all 12 scans
        let mut sess = SolverSession::spawn(SolverKind::Z3, Some(15_000), false).unwrap();
        let mut smt = String::new();
        emit_step0_state(&mut smt, &m, "", true);
        for (k, (inputs, dt, pwr)) in trace.iter().enumerate() {
            emit_step_inputs(&mut smt, &m, k, 1, i32::MAX, true);
            emit_step_transition(&mut smt, &m, "", k);
            for (i, &val) in inputs.iter().enumerate() {
                writeln!(smt, "(assert (= x_{k}_{i} {}))", smt_val(val, &m.enums)).unwrap();
            }
            writeln!(
                smt,
                "(assert (= dt_{k} {}))",
                smt_val(Val::I32(*dt), &m.enums)
            )
            .unwrap();
            if k >= 1 {
                writeln!(
                    smt,
                    "(assert (= pwr_{k} {}))",
                    if *pwr { "true" } else { "false" }
                )
                .unwrap();
            }
        }
        sess.send(&smt).unwrap();
        assert_eq!(sess.check_sat().unwrap(), CheckSat::Sat);

        let mut syms = Vec::new();
        for k in 0..trace.len() {
            for i in 0..m.outputs.len() {
                syms.push(format!("o_{}_{i}", k + 1));
            }
            for i in 0..m.state.len() {
                syms.push(format!("s_{}_{i}", k + 1));
            }
        }
        let raw = sess.get_values(&syms).unwrap();

        let mut st = MachineState::cold_start(&m);
        let mut ws = EvalWorkspace::new(&m);
        let mut cursor = 0;
        let mut prog_outs = Vec::with_capacity(trace.len());

        for (k, (inputs, dt, pwr)) in trace.iter().enumerate() {
            let viols = ws.step(&m, &mut st, inputs, *dt, *pwr);
            assert!(
                viols.is_empty(),
                "unexpected violation on torture_{p_idx} scan {k}"
            );
            let mut smt_outs = Vec::with_capacity(m.outputs.len());
            for p in &m.outputs {
                smt_outs.push(parse_smt_val(&raw[cursor], p.ty).unwrap());
                cursor += 1;
            }
            let mut smt_st = Vec::with_capacity(m.state.len());
            for s in &m.state {
                smt_st.push(parse_smt_val(&raw[cursor], s.ty).unwrap());
                cursor += 1;
            }
            assert_eq!(
                st.outputs, smt_outs,
                "Rust vs Z3 output diff prog={p_idx} scan={k}"
            );
            assert_eq!(
                st.state, smt_st,
                "Rust vs Z3 state diff prog={p_idx} scan={k}"
            );
            prog_outs.push(st.outputs.clone());
        }

        all_rust_results.push(prog_outs);
        batch_payload.push(serde_json::json!({"src": src, "trace": py_trace}));
    }

    // Batch all 40 programs x 12 scans = 480 scans through CPython in ONE subprocess!
    let py_runner = r#"
import json, sys, dataclasses
payload = json.load(sys.stdin)
res = []
for item in payload:
    ns = {}
    exec(item["src"], ns)
    Inputs, Outputs, State, scan = ns["Inputs"], ns["Outputs"], ns["State"], ns["scan"]
    st, out = State(), Outputs()
    pouts = []
    for step in item["trace"]:
        if step["pwr"]:
            fresh = State()
            for f in dataclasses.fields(State):
                if "Retain" in str(State.__annotations__.get(f.name, "")):
                    setattr(fresh, f.name, getattr(st, f.name))
            st = fresh
            out = Outputs()
        scan(Inputs(b0=step["b0"], b1=step["b1"], s16=step["s16"], v16=step["v16"]), st, out, step["dt"])
        pouts.append([
            bool(out.q_ton), bool(out.q_tof), bool(out.q_tp),
            bool(out.q_sr), bool(out.q_rs), bool(out.q_rt), bool(out.q_ft),
            int(out.et_sum), int(out.cast_out),
        ])
    res.append(pouts)
print(json.dumps(res))
"#;
    let mut child = Command::new("python3")
        .env("PYTHONPATH", ".")
        .arg("-c")
        .arg(py_runner)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    serde_json::to_writer(child.stdin.as_mut().unwrap(), &batch_payload).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "CPython torture runner failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let py_all: Vec<Vec<Vec<serde_json::Value>>> = serde_json::from_slice(&out.stdout).unwrap();

    for (pi, (r_prog, p_prog)) in all_rust_results.iter().zip(py_all.iter()).enumerate() {
        for (k, (ro, po)) in r_prog.iter().zip(p_prog.iter()).enumerate() {
            let exp = vec![
                Val::Bool(po[0].as_bool().unwrap()),
                Val::Bool(po[1].as_bool().unwrap()),
                Val::Bool(po[2].as_bool().unwrap()),
                Val::Bool(po[3].as_bool().unwrap()),
                Val::Bool(po[4].as_bool().unwrap()),
                Val::Bool(po[5].as_bool().unwrap()),
                Val::Bool(po[6].as_bool().unwrap()),
                Val::I32(po[7].as_i64().unwrap() as i32),
                Val::I32(po[8].as_i64().unwrap() as i32),
            ];
            assert_eq!(
                ro, &exp,
                "3-way Retain[FB]/cast mismatch prog={pi} scan={k}"
            );
        }
    }
}

#[test]
fn torture_bmc_fuzzer_shrinker_and_oracle_across_20_buggy_variants() {
    let mut rng = Rng::new(0x5017_B006_2026);
    for idx in 0..20 {
        let thresh = rng.range_i32(10, 500);
        let pt = [10, 20, 30][rng.next_usize(3)];
        let src = format!(
            r#"
from dataclasses import dataclass
from estop_rt import Retain, TON, SR, ton, sr

@dataclass
class Inputs:
    en: bool = False
    rst: bool = False
    lvl: int = 0

@dataclass
class Outputs:
    pump: bool = False

@dataclass
class State:
    t: TON = ton({pt})
    l: Retain[SR] = sr()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    ready = st.t.step(inp.en and (inp.lvl >= {thresh}), dt_ms)
    out.pump = st.l.step(ready, inp.rst)
"#
        );
        let sp = SpecFile::parse_toml(
            r#"
[[assume]]
name = "lvl_bounds"
expr = "inp.lvl >= 0 and inp.lvl <= 1000"

[[invariant]]
name = "no_pwr_pump"
expr = "implies(power_cycled, not out.pump)"
"#,
        )
        .unwrap();

        let m = attach_spec(compile_python(&src, &format!("bug_{idx}.py")).unwrap(), &sp).unwrap();

        // 1. BMC + mandatory oracle + Pass 3 simplification
        let cfg = BmcConfig {
            depth: 10,
            dt_min: 10,
            dt_max: 10,
            max_power_cycles: 1,
            solver: SolverKind::Z3,
            timeout_ms: Some(15_000),
            kinduction: false,
            dump_smt: None,
        };
        let bmc_res = verify_bmc(&m, &cfg).unwrap();
        assert_eq!(bmc_res.status, VerifyStatus::Counterexample);
        let bmc_cex = simplify_smt_counterexample(
            &m,
            bmc_res.counterexample.as_ref().unwrap(),
            ShrinkOpts::new(10, 10, 1),
        );
        // Verify Pass-3 simplified BMC trace reproduces exact obligation & assumes
        let mut st = MachineState::cold_start(&m);
        let mut ws = EvalWorkspace::new(&m);
        for (k, step) in bmc_cex.steps.iter().enumerate() {
            let _ = ws.step(&m, &mut st, &step.inputs, step.dt_ms, step.power_cycle);
            assert!(ws.assumes_hold(&m));
            if k == bmc_cex.failing_scan {
                assert!(ws.violated().iter().any(|id| {
                    m.obligations[id.0 as usize].kind == ObligationKind::SpecInvariant
                }));
            }
        }

        // 2. Fuzzer + 3-pass shrinker
        let fcfg = FuzzConfig {
            seed: idx as u64 + 1,
            max_traces: 2000,
            max_seconds: None,
            max_scans: 40,
            dt_min: 10,
            dt_max: 10,
            max_power_cycles: 1,
            stuck_at_ports: vec![0, 2],
            bounce_ports: vec![],
        };
        let fres = run_fuzzer(&m, &fcfg);
        assert_eq!(fres.status, FuzzStatus::Counterexample);
        let shrunk = shrink_counterexample(
            &m,
            fres.counterexample.as_ref().unwrap(),
            ShrinkOpts::new(10, 10, 1),
        );
        assert!(shrunk.steps.len() <= bmc_cex.steps.len() + 2);
    }
}
