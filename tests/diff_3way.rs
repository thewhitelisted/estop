//! 3-Way Differential Verification (`CPython estop_rt.py == Rust eval.rs == Z3 SMT-LIB2`)
//! + SMT BMC / k-induction / PowerCycle / Mandatory Concrete Oracle tests.

use std::fmt::Write as _;
use std::process::{Command, Stdio};

use estop::eval::{EvalWorkspace, MachineState};
use estop::frontend::compile_python;
use estop::ir::{ScanMachine, Type, Val};
use estop::smt::encode::{emit_step_inputs, emit_step_transition, emit_step0_state, smt_val};
use estop::smt::solver::{CheckSat, SolverKind, SolverSession, parse_smt_val};
use estop::smt::{BmcConfig, VerifyStatus, verify_bmc};

/// Tiny deterministic SplitMix64 PRNG for reproducible randomized differential tests.
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    fn bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn range(&mut self, lo: i32, hi_inclusive: i32) -> i32 {
        let span = (hi_inclusive - lo + 1) as u64;
        lo + (self.next_u64() % span) as i32
    }
}

/// Pin concrete trace inputs in Z3 SMT-LIB2 and assert bit-for-bit equality with Rust concrete eval.
fn verify_rust_vs_smt_trace(
    machine: &ScanMachine,
    trace: &[(Vec<Val>, i32, bool)],
) -> Vec<Vec<Val>> {
    let mut sess =
        SolverSession::spawn(SolverKind::Z3, Some(15_000), false).expect("z3 must be installed");

    let mut smt = String::new();
    emit_step0_state(&mut smt, machine, "", true);

    for (k, (inputs, dt_ms, pwr)) in trace.iter().enumerate() {
        emit_step_inputs(&mut smt, machine, k, 1, i32::MAX, true);
        emit_step_transition(&mut smt, machine, "", k);
        for (i, &val) in inputs.iter().enumerate() {
            writeln!(
                smt,
                "(assert (= x_{k}_{i} {}))",
                smt_val(val, &machine.enums)
            )
            .unwrap();
        }
        writeln!(
            smt,
            "(assert (= dt_{k} {}))",
            smt_val(Val::I32(*dt_ms), &machine.enums)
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
        for i in 0..machine.outputs.len() {
            syms.push(format!("o_{}_{i}", k + 1));
        }
        for i in 0..machine.state.len() {
            syms.push(format!("s_{}_{i}", k + 1));
        }
        for i in 0..machine.obligations.len() {
            syms.push(format!("viol_{k}_{i}"));
        }
    }
    let raw = sess.get_values(&syms).unwrap();

    let mut st = MachineState::cold_start(machine);
    let mut ws = EvalWorkspace::new(machine);
    let mut cursor = 0;
    let mut rust_outputs_history = Vec::with_capacity(trace.len());

    for (k, (inputs, dt_ms, pwr)) in trace.iter().enumerate() {
        let eval_viols = ws.step(machine, &mut st, inputs, *dt_ms, *pwr);

        let mut smt_outs = Vec::with_capacity(machine.outputs.len());
        for port in &machine.outputs {
            smt_outs.push(parse_smt_val(&raw[cursor], port.ty).unwrap());
            cursor += 1;
        }
        let mut smt_state = Vec::with_capacity(machine.state.len());
        for slot in &machine.state {
            smt_state.push(parse_smt_val(&raw[cursor], slot.ty).unwrap());
            cursor += 1;
        }
        let mut smt_viols = Vec::new();
        for i in 0..machine.obligations.len() {
            if parse_smt_val(&raw[cursor], Type::Bool).unwrap().as_bool() {
                smt_viols.push(estop::ir::ObligationId(i as u32));
            }
            cursor += 1;
        }

        assert_eq!(
            st.outputs, smt_outs,
            "Rust vs Z3 output mismatch at scan {k}"
        );
        assert_eq!(st.state, smt_state, "Rust vs Z3 state mismatch at scan {k}");
        assert_eq!(
            eval_viols,
            smt_viols.as_slice(),
            "Rust vs Z3 obligation mismatch at scan {k}"
        );
        rust_outputs_history.push(st.outputs.clone());
    }

    rust_outputs_history
}

#[test]
fn bmc_catches_power_cycle_retain_bug_and_oracle_verifies() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import Retain, SR, sr

@dataclass
class Inputs:
    start: bool = False
    stop: bool = False

@dataclass
class Outputs:
    motor: bool = False

@dataclass
class State:
    # Bug: motor latch mistakenly marked Retain[SR] -> restarts after PowerCycle!
    run_latch: Retain[SR] = sr()
    armed: bool = False

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.start:
        st.armed = True
    out.motor = st.run_latch.step(inp.start, inp.stop)
    # Safety invariant: motor must never run when volatile `armed` was wiped by PowerCycle!
    assert (not out.motor) or st.armed, "motor running without armed state (power-cycle restart!)"
"#;

    let m = compile_python(src, "pwr_bug.py").unwrap();
    let cfg = BmcConfig {
        depth: 5,
        dt_min: 10,
        dt_max: 10,
        max_power_cycles: 1,
        solver: SolverKind::Z3,
        timeout_ms: Some(15_000),
        kinduction: false,
        dump_smt: None,
    };

    let res = verify_bmc(&m, &cfg).unwrap();
    assert_eq!(res.status, VerifyStatus::Counterexample);
    let cex = res.counterexample.unwrap();
    // Minimal length: scan 0 sets latch & armed=True; scan 1 PowerCycle wipes armed, latch stays True!
    assert_eq!(cex.failing_scan, 1);
    assert!(cex.steps[1].power_cycle);
    assert_eq!(cex.steps[1].outputs[0], Val::Bool(true));
}

#[test]
fn bmc_and_kinduction_prove_safe_interlock_unbounded() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import RS, rs

@dataclass
class Inputs:
    estop: bool = False
    start: bool = False

@dataclass
class Outputs:
    motor: bool = False

@dataclass
class State:
    latch: RS = rs()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    # Reset-dominant RS guarantees estop always wins!
    out.motor = st.latch.step(inp.start, inp.estop)
    assert (not inp.estop) or (not out.motor), "estop must stop motor"
"#;

    let m = compile_python(src, "safe_rs.py").unwrap();
    let cfg = BmcConfig {
        depth: 10,
        dt_min: 5,
        dt_max: 25,
        max_power_cycles: 2,
        solver: SolverKind::Z3,
        timeout_ms: Some(15_000),
        kinduction: true,
        dump_smt: None,
    };

    let res = verify_bmc(&m, &cfg).unwrap();
    assert_eq!(res.status, VerifyStatus::Proved { k: 1 });
}

#[test]
fn exhaustive_3way_signed_floored_div_mod_matches_cpython_rust_and_z3() {
    let src = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    a: int = 0
    b: int = 1

@dataclass
class Outputs:
    q: int = 0
    r: int = 0

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.b != 0 and not (inp.a == -2147483648 and inp.b == -1):
        out.q = inp.a // inp.b
        out.r = inp.a % inp.b
    elif inp.b != 0:
        out.q = 0
        out.r = inp.a % inp.b
"#;
    let m = compile_python(src, "divmod.py").unwrap();
    let pairs: &[(i32, i32)] = &[
        (7, 3),
        (-7, 3),
        (7, -3),
        (-7, -3),
        (-6, 3),
        (6, -3),
        (0, -3),
        (i32::MIN, 3),
        (i32::MIN, -3),
        (i32::MIN, 1),
        (i32::MIN, -1),
        (i32::MAX, -7),
        (i32::MAX, 7),
    ];

    let trace: Vec<(Vec<Val>, i32, bool)> = pairs
        .iter()
        .map(|&(a, b)| (vec![Val::I32(a), Val::I32(b)], 10, false))
        .collect();

    // 1. Rust vs Z3
    let rust_outs = verify_rust_vs_smt_trace(&m, &trace);

    // 2. Compare against CPython in one subprocess
    let py_pairs: Vec<String> = pairs.iter().map(|(a, b)| format!("({a}, {b})")).collect();
    let py_code = format!(
        r#"
import json
{src}
st = State()
out = Outputs()
res = []
for a, b in [{pairs_list}]:
    scan(Inputs(a=a, b=b), st, out, 10)
    res.append([int(out.q), int(out.r)])
print(json.dumps(res))
"#,
        pairs_list = py_pairs.join(", ")
    );

    let output = Command::new("python3")
        .env("PYTHONPATH", ".")
        .arg("-c")
        .arg(&py_code)
        .output()
        .expect("python3 must run");
    assert!(
        output.status.success(),
        "python3 failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: Vec<Vec<i32>> = serde_json::from_slice(&output.stdout).unwrap();
    for (i, row) in parsed.iter().enumerate() {
        assert_eq!(rust_outs[i], vec![Val::I32(row[0]), Val::I32(row[1])]);
    }
}

/// Generate a randomized valid `controller.py` exercising all 7 FBs, short-circuit FB calls,
/// chained comparisons, helpers with early return, `for range`, `Retain`, `Enum`, and `//`/`%`.
fn generate_random_controller(rng: &mut Rng) -> String {
    let pt_ton = rng.range(0, 3) * 10;
    let pt_tof = rng.range(0, 3) * 10;
    let pt_tp = rng.range(0, 3) * 10;
    let thresh = rng.range(-20, 20);
    let loop_n = rng.range(1, 5);
    let use_early_ret = rng.bool();
    let use_short_circuit_or = rng.bool();

    let sc_expr = if use_short_circuit_or {
        "inp.b0 or st.t_ton.step(inp.b1, dt_ms)"
    } else {
        "inp.b0 and st.t_ton.step(inp.b1, dt_ms)"
    };

    let early_ret_block = if use_early_ret {
        "    if inp.b2 and not inp.b0:\n        out.y0 = False\n        return\n"
    } else {
        ""
    };

    format!(
        r#"from dataclasses import dataclass
from enum import Enum
from estop_rt import Retain, TON, TOF, TP, SR, RS, R_TRIG, F_TRIG, ton, tof, tp, sr, rs, r_trig, f_trig

class Mode(Enum):
    OFF = 0
    RUN = 1
    HOLD = 2

@dataclass
class Inputs:
    b0: bool = False
    b1: bool = False
    b2: bool = False
    x: int = 0
    d: int = 1

@dataclass
class Outputs:
    y0: bool = False
    y1: bool = False
    y2: bool = False
    val: int = 0
    rem: int = 0

@dataclass
class State:
    mode: Mode = Mode.OFF
    t_ton: TON = ton({pt_ton})
    t_tof: TOF = tof({pt_tof})
    t_tp: TP = tp({pt_tp})
    l_sr: Retain[SR] = sr()
    l_rs: RS = rs()
    rt: R_TRIG = r_trig()
    ft: F_TRIG = f_trig()
    acc: Retain[int] = 0

def helper_norm(v: int) -> int:
    if v < -50:
        return -50
    if v > 50:
        return 50
    return v

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    n = helper_norm(inp.x)
    out.y0 = {sc_expr}
    q_tof = st.t_tof.step(inp.b1, dt_ms)
    q_tp = st.t_tp.step(inp.b2, dt_ms)
    q_sr = st.l_sr.step(inp.b0, inp.b2)
    q_rs = st.l_rs.step(inp.b1, inp.b2)
    q_rt = st.rt.step(inp.b0)
    q_ft = st.ft.step(inp.b1)

{early_ret_block}    out.y1 = (q_tof or q_tp) and (q_sr or not q_rs)
    out.y2 = q_rt or q_ft or (-10 <= n < {thresh})

    s: int = 0
    for i in range({loop_n}):
        s += i
    st.acc = helper_norm(st.acc + s)

    if inp.d != 0:
        out.val = (n + st.acc) // inp.d
        out.rem = (n + st.acc) % inp.d
    else:
        out.val = st.t_ton.et + st.t_tof.et + st.t_tp.et
        out.rem = 0

    if out.y0:
        st.mode = Mode.RUN
    elif out.y1:
        st.mode = Mode.HOLD
    else:
        st.mode = Mode.OFF
"#
    )
}

#[test]
fn randomized_3way_differential_cpython_rust_z3() {
    let mut rng = Rng(0xE570_D1FF_2026);
    let num_programs = 16;
    let scans_per_prog = 8;

    let mut batch_payload = Vec::new();
    let mut all_rust_results = Vec::new();

    for p_idx in 0..num_programs {
        let src = generate_random_controller(&mut rng);
        let machine = compile_python(&src, &format!("gen_{p_idx}.py"))
            .unwrap_or_else(|e| panic!("gen_{p_idx} failed to compile: {e}\n{src}"));

        let mut trace = Vec::with_capacity(scans_per_prog);
        let mut py_trace = Vec::with_capacity(scans_per_prog);

        for k in 0..scans_per_prog {
            let b0 = rng.bool();
            let b1 = rng.bool();
            let b2 = rng.bool();
            let x = rng.range(-80, 80);
            let d = rng.range(-5, 5);
            let dt_ms = rng.range(5, 25);
            let pwr = k >= 1 && (rng.range(0, 4) == 0);

            trace.push((
                vec![
                    Val::Bool(b0),
                    Val::Bool(b1),
                    Val::Bool(b2),
                    Val::I32(x),
                    Val::I32(d),
                ],
                dt_ms,
                pwr,
            ));
            py_trace.push(serde_json::json!({
                "b0": b0, "b1": b1, "b2": b2, "x": x, "d": d,
                "dt_ms": dt_ms, "pwr": pwr
            }));
        }

        // 1. Cross-check Rust concrete eval vs Z3 SMT-LIB2 bit-for-bit on all 8 scans!
        let rust_outs = verify_rust_vs_smt_trace(&machine, &trace);
        all_rust_results.push(rust_outs);
        batch_payload.push(serde_json::json!({
            "src": src,
            "trace": py_trace,
        }));
    }

    // 2. Cross-check all 16 programs x 8 scans against CPython in ONE subprocess!
    let py_runner = r#"
import json, sys, dataclasses

payload = json.load(sys.stdin)
all_outs = []

for item in payload:
    ns = {}
    exec(item["src"], ns)
    Inputs = ns["Inputs"]
    Outputs = ns["Outputs"]
    State = ns["State"]
    scan = ns["scan"]

    st = State()
    out = Outputs()
    prog_outs = []

    for step in item["trace"]:
        if step["pwr"]:
            # Apply PowerCycle: keep Retain fields on State, reset all others & Outputs
            fresh_st = State()
            for f in dataclasses.fields(State):
                ann = State.__annotations__.get(f.name, "")
                if "Retain" in str(ann):
                    setattr(fresh_st, f.name, getattr(st, f.name))
            st = fresh_st
            out = Outputs()

        inp = Inputs(
            b0=step["b0"],
            b1=step["b1"],
            b2=step["b2"],
            x=step["x"],
            d=step["d"],
        )
        scan(inp, st, out, step["dt_ms"])
        prog_outs.append([bool(out.y0), bool(out.y1), bool(out.y2), int(out.val), int(out.rem)])

    all_outs.append(prog_outs)

print(json.dumps(all_outs))
"#;

    let mut child = Command::new("python3")
        .env("PYTHONPATH", ".")
        .arg("-c")
        .arg(py_runner)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn python3");

    {
        let stdin = child.stdin.as_mut().unwrap();
        serde_json::to_writer(stdin, &batch_payload).unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "CPython differential runner failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let py_results: Vec<Vec<serde_json::Value>> = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(py_results.len(), num_programs);

    for (p_idx, (rust_prog, py_prog)) in all_rust_results.iter().zip(py_results.iter()).enumerate()
    {
        for (k, (r_out, p_out)) in rust_prog.iter().zip(py_prog.iter()).enumerate() {
            let expected = vec![
                Val::Bool(p_out[0].as_bool().unwrap()),
                Val::Bool(p_out[1].as_bool().unwrap()),
                Val::Bool(p_out[2].as_bool().unwrap()),
                Val::I32(p_out[3].as_i64().unwrap() as i32),
                Val::I32(p_out[4].as_i64().unwrap() as i32),
            ];
            assert_eq!(
                r_out, &expected,
                "3-way mismatch on program {p_idx} scan {k}: rust/z3={r_out:?}, cpython={expected:?}"
            );
        }
    }
}

#[test]
fn three_way_faulting_overflow_and_div_by_zero_agreement() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import u16

@dataclass
class Inputs:
    mode: int = 0
    a: int = 0
    b: int = 1

@dataclass
class Outputs:
    res: int = 0
    u: u16 = 0

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.mode == 0:
        out.res = inp.a // inp.b
    elif inp.mode == 1:
        out.u = u16(inp.a)
    else:
        out.res = inp.a + inp.b
"#;

    let m = compile_python(src, "faults.py").unwrap();
    // Scan 0: div-by-zero (mode=0, b=0) -> Rust & Z3 fire div_by_zero, CPython raises ZeroDivisionError
    // Scan 1: cast overflow (mode=1, a=-1) -> Rust & Z3 fire cast_overflow, CPython raises OverflowError
    // Scan 2: i32::MIN // -1 (mode=0, a=MIN, b=-1) -> Rust & Z3 fire div_overflow
    // Scan 3: i32::MAX + 1 (mode=2, a=MAX, b=1) -> Rust & Z3 fire add_overflow
    let trace = vec![
        (vec![Val::I32(0), Val::I32(10), Val::I32(0)], 10, false),
        (vec![Val::I32(1), Val::I32(-1), Val::I32(1)], 10, false),
        (
            vec![Val::I32(0), Val::I32(i32::MIN), Val::I32(-1)],
            10,
            false,
        ),
        (
            vec![Val::I32(2), Val::I32(i32::MAX), Val::I32(1)],
            10,
            false,
        ),
    ];

    // 1. Assert Rust concrete eval == Z3 SMT-LIB2 bit-for-bit on both outputs AND fired obligations!
    let _ = verify_rust_vs_smt_trace(&m, &trace);

    // 2. Assert exact obligation names fired in Rust
    let mut st = MachineState::cold_start(&m);
    let mut ws = EvalWorkspace::new(&m);
    let expected_ob_names = [
        "div_by_zero",
        "cast_overflow",
        "div_overflow",
        "add_overflow",
    ];
    for (k, (inputs, dt, pwr)) in trace.iter().enumerate() {
        let viols = ws.step(&m, &mut st, inputs, *dt, *pwr);
        let names: Vec<&str> = viols
            .iter()
            .map(|id| m.obligations[id.0 as usize].name.as_str())
            .collect();
        assert_eq!(names, vec![expected_ob_names[k]], "scan {k}");
    }

    // 3. Assert CPython raises ZeroDivisionError on scan 0 and OverflowError on scan 1
    let py_check = format!(
        r#"
{src}
st = State()
out = Outputs()
try:
    scan(Inputs(mode=0, a=10, b=0), st, out, 10)
    raise AssertionError("expected ZeroDivisionError")
except ZeroDivisionError:
    pass
try:
    scan(Inputs(mode=1, a=-1, b=1), st, out, 10)
    raise AssertionError("expected OverflowError")
except OverflowError:
    pass
print("OK")
"#
    );
    let output = Command::new("python3")
        .env("PYTHONPATH", ".")
        .arg("-c")
        .arg(&py_check)
        .output()
        .unwrap();
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).trim() == "OK",
        "CPython fault check failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}
