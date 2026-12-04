//! Phase 4 integration tests: `spec.toml` engine, observer-isolated `prev`/`rose`/`fell`/`within`,
//! causal `[[assume]]` validation, full-horizon vacuity guard, and `estop equiv` miter + dual oracle.

use estop::frontend::compile_python;
use estop::smt::{BmcConfig, SolverKind, VerifyStatus, verify_bmc, verify_equiv};
use estop::spec::{SpecFile, attach_assumes_only, attach_spec};

fn default_cfg(depth: usize, max_power_cycles: usize) -> BmcConfig {
    BmcConfig {
        depth,
        dt_min: 10,
        dt_max: 10,
        max_power_cycles,
        solver: SolverKind::Z3,
        timeout_ms: Some(15_000),
        kinduction: false,
        dump_smt: None,
    }
}

#[test]
fn prev_observer_survives_power_cycle_and_reads_post_scan_outputs() {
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
    latch: Retain[SR] = sr()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.motor = st.latch.step(inp.start, inp.stop)
"#;

    // Spec: motor must NEVER be on immediately on a power_cycled scan if it was on before!
    // Also uses `implies`, `power_cycled`, `prev(out.motor)` (observer-isolated across PowerCycle!).
    let spec_toml = r#"
[faults]
max_power_cycles = 1

[[invariant]]
name = "no_auto_restart_after_power_cycle"
expr = "implies(power_cycled and prev(out.motor), not out.motor)"
"#;

    let m = compile_python(src, "pwr.py").unwrap();
    let sp = SpecFile::parse_toml(spec_toml).unwrap();
    let m_spec = attach_spec(m, &sp).unwrap();

    let res = verify_bmc(&m_spec, &default_cfg(5, 1)).unwrap();
    assert_eq!(res.status, VerifyStatus::Counterexample);
    let cex = res.counterexample.unwrap();
    // Scan 0: start=True -> out.motor=True (obs.prev_0 becomes True).
    // Scan 1: PowerCycle wipes OutputPrev to False, but obs.prev_0 stays True!
    //         Retain[SR] keeps motor=True -> `power_cycled and prev(out.motor)` is True, `not out.motor` is False!
    assert_eq!(cex.failing_scan, 1);
    assert!(cex.steps[1].power_cycle);
}

#[test]
fn within_monitor_exact_deadlines_and_overlapping_triggers_across_power_cycle() {
    // Controller ignores `estop` for 2 scans after `delay_bug` is set, then shuts down.
    let src = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    estop: bool = False

@dataclass
class Outputs:
    motor: bool = True

@dataclass
class State:
    cnt: int = 0

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.estop:
        st.cnt += 1
        if st.cnt >= 3:
            out.motor = False
        else:
            out.motor = True
    else:
        st.cnt = 0
        out.motor = True
"#;

    // Case 1: max_scans = 0 (same-scan response required) -> fails at scan 0!
    let sp0 = SpecFile::parse_toml(
        r#"
[[within]]
name = "estop_same_scan"
trigger = "inp.estop"
response = "not out.motor"
max_scans = 0
"#,
    )
    .unwrap();
    let m0 = attach_spec(compile_python(src, "w0.py").unwrap(), &sp0).unwrap();
    let res0 = verify_bmc(&m0, &default_cfg(5, 0)).unwrap();
    assert_eq!(res0.status, VerifyStatus::Counterexample);
    assert_eq!(res0.counterexample.unwrap().failing_scan, 0);

    // Case 2: max_scans = 1 (response by t0+1) -> fails at scan 1 (NOT scan 2)!
    let sp1 = SpecFile::parse_toml(
        r#"
[[within]]
name = "estop_within_1"
trigger = "inp.estop"
response = "not out.motor"
max_scans = 1
"#,
    )
    .unwrap();
    let m1 = attach_spec(compile_python(src, "w1.py").unwrap(), &sp1).unwrap();
    let res1 = verify_bmc(&m1, &default_cfg(5, 0)).unwrap();
    assert_eq!(res1.status, VerifyStatus::Counterexample);
    assert_eq!(res1.counterexample.unwrap().failing_scan, 1);

    // Case 3: max_scans = 2 with PowerCycle allowed!
    // Without PowerCycle (assuming estop stays held), cnt reaches 3 on scan 2 -> motor=False -> SAFE.
    // WITH PowerCycle at scan 1 or 2, volatile `st.cnt` resets to 0, while observer `within`
    // monitor survives PowerCycle -> fails at scan 2!
    let sp2 = SpecFile::parse_toml(
        r#"
[[assume]]
name = "estop_latched_physically"
expr = "implies(prev(inp.estop), inp.estop)"

[[within]]
name = "estop_within_2"
trigger = "inp.estop"
response = "not out.motor"
max_scans = 2
"#,
    )
    .unwrap();
    let m2_no_pwr = attach_spec(compile_python(src, "w2.py").unwrap(), &sp2).unwrap();
    let res_ok = verify_bmc(&m2_no_pwr, &default_cfg(6, 0)).unwrap();
    assert_eq!(res_ok.status, VerifyStatus::Verified { depth: 6 });

    let m2_pwr = attach_spec(compile_python(src, "w2.py").unwrap(), &sp2).unwrap();
    let res_fail = verify_bmc(&m2_pwr, &default_cfg(6, 1)).unwrap();
    assert_eq!(res_fail.status, VerifyStatus::Counterexample);
    assert_eq!(res_fail.counterexample.unwrap().failing_scan, 2);
}

#[test]
fn vacuity_guard_catches_unsatisfiable_assumes() {
    let src = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    a: bool = False

@dataclass
class Outputs:
    y: bool = False

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.y = inp.a
"#;

    let sp = SpecFile::parse_toml(
        r#"
[[assume]]
name = "a_true"
expr = "inp.a"

[[assume]]
name = "a_false"
expr = "not inp.a"

[[invariant]]
name = "trivially_impossible"
expr = "False"
"#,
    )
    .unwrap();

    let m = attach_spec(compile_python(src, "vac.py").unwrap(), &sp).unwrap();
    let res = verify_bmc(&m, &default_cfg(5, 0)).unwrap();
    assert_eq!(res.status, VerifyStatus::Vacuous);
}

#[test]
fn causal_assume_rejects_current_scan_out_and_st_and_nested_prev() {
    let src = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    x: bool = False

@dataclass
class Outputs:
    y: bool = False

@dataclass
class State:
    s: bool = False

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.y = inp.x
    st.s = inp.x
"#;

    let bad_out = SpecFile::parse_toml(
        r#"
[[assume]]
name = "circular_out"
expr = "not out.y"
"#,
    )
    .unwrap();
    let err = attach_spec(compile_python(src, "c.py").unwrap(), &bad_out).unwrap_err();
    assert!(err.message.contains("circular assumption"));

    let bad_st = SpecFile::parse_toml(
        r#"
[[assume]]
name = "circular_st"
expr = "not st.s"
"#,
    )
    .unwrap();
    let err = attach_spec(compile_python(src, "c.py").unwrap(), &bad_st).unwrap_err();
    assert!(err.message.contains("circular assumption"));

    let bad_nested = SpecFile::parse_toml(
        r#"
[[invariant]]
name = "nested"
expr = "prev(prev(inp.x))"
"#,
    )
    .unwrap();
    let err = attach_spec(compile_python(src, "c.py").unwrap(), &bad_nested).unwrap_err();
    assert!(err.message.contains("nested `prev(prev(...))`"));

    // Prior-scan feedback `prev(out.y)` IS allowed inside `[[assume]]`!
    let good_fb = SpecFile::parse_toml(
        r#"
[[assume]]
name = "actuator_feedback"
expr = "implies(scan_index > 0, inp.x == prev(out.y))"
"#,
    )
    .unwrap();
    assert!(attach_spec(compile_python(src, "c.py").unwrap(), &good_fb).is_ok());
}

#[test]
fn equiv_miter_proves_refactored_equivalent_and_catches_subtle_multi_scan_mismatch() {
    let prog_a = r#"
from dataclasses import dataclass
from estop_rt import RS, rs

@dataclass
class Inputs:
    estop: bool = False
    start: bool = False
    sensor: int = 0

@dataclass
class Outputs:
    motor: bool = False
    alarm: bool = False

@dataclass
class State:
    latch: RS = rs()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.motor = st.latch.step(inp.start, inp.estop)
    out.alarm = inp.estop or (inp.sensor > 100)
"#;

    // Semantically identical refactor: decoupled State (raw bool instead of RS, pure helper, reversed input order!)
    let prog_b_equiv = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    sensor: int = 0
    start: bool = False
    estop: bool = False

@dataclass
class Outputs:
    alarm: bool = False
    motor: bool = False

@dataclass
class State:
    running: bool = False

def is_over(v: int) -> bool:
    return v > 100

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.estop:
        st.running = False
    elif inp.start:
        st.running = True
    out.motor = st.running
    out.alarm = is_over(inp.sensor) or inp.estop
"#;

    // Subtle bug: uses SR (set-dominant) instead of RS (reset-dominant) -> only diverges when estop AND start are both True!
    let prog_b_buggy = r#"
from dataclasses import dataclass
from estop_rt import SR, sr

@dataclass
class Inputs:
    estop: bool = False
    start: bool = False
    sensor: int = 0

@dataclass
class Outputs:
    motor: bool = False
    alarm: bool = False

@dataclass
class State:
    latch: SR = sr()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.motor = st.latch.step(inp.start, inp.estop)
    out.alarm = inp.estop or (inp.sensor > 100)
"#;

    let ma = compile_python(prog_a, "a.py").unwrap();
    let mb_ok = compile_python(prog_b_equiv, "b_ok.py").unwrap();
    let mb_bad = compile_python(prog_b_buggy, "b_bad.py").unwrap();

    // Equivalent refactor: proved unbounded via k-induction!
    let mut cfg_k = default_cfg(10, 1);
    cfg_k.kinduction = true;
    let res_ok = verify_equiv(&ma, &mb_ok, &cfg_k, false).unwrap();
    assert_eq!(res_ok.status, VerifyStatus::Proved { k: 1 });

    // Buggy SR vs RS: caught at scan 0 and verified by dual concrete oracle!
    let res_bad = verify_equiv(&ma, &mb_bad, &default_cfg(5, 0), false).unwrap();
    assert_eq!(res_bad.status, VerifyStatus::Counterexample);
    let cex = res_bad.counterexample.unwrap();
    assert_eq!(cex.failing_scan, 0);
    assert_eq!(cex.mismatching_outputs, vec!["motor".to_string()]);

    // With [[assume]] forbidding simultaneous start & estop, SR and RS ARE equivalent!
    let sp = SpecFile::parse_toml(
        r#"
[[assume]]
name = "no_simultaneous"
expr = "not (inp.estop and inp.start)"
"#,
    )
    .unwrap();
    let ma_assumed = attach_assumes_only(ma, &sp).unwrap();
    let res_assumed = verify_equiv(&ma_assumed, &mb_bad, &default_cfg(5, 0), false).unwrap();
    assert_eq!(res_assumed.status, VerifyStatus::Verified { depth: 5 });

    // Also verify `equiv --spec` with `prev(...)` inside `[[assume]]` (observer slots on A).
    let sp_prev = SpecFile::parse_toml(
        r#"
[[assume]]
name = "no_simultaneous_or_glitches"
expr = "not (inp.estop and inp.start) and implies(prev(inp.estop), inp.estop)"
"#,
    )
    .unwrap();
    let ma_prev = attach_assumes_only(compile_python(prog_a, "a.py").unwrap(), &sp_prev).unwrap();
    let res_prev = verify_equiv(&ma_prev, &mb_bad, &default_cfg(5, 1), false).unwrap();
    assert_eq!(res_prev.status, VerifyStatus::Verified { depth: 5 });
}

#[test]
fn prev_compare_literal_lhs_with_u16_and_large_power_cycle_budget() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import u16

@dataclass
class Inputs:
    val: u16 = 0

@dataclass
class Outputs:
    ok: bool = True

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.ok = True
"#;
    // On scan 0, `prev(0 == inp.val)` must evaluate to True (0 as u16 == u16(0)), not False!
    let sp = SpecFile::parse_toml(
        r#"
[[invariant]]
name = "scan0_prev_eq_u16"
expr = "implies(scan_index == 0, prev(0 == inp.val))"
"#,
    )
    .unwrap();
    let m = attach_spec(compile_python(src, "u16_prev.py").unwrap(), &sp).unwrap();
    // Also test power_cycles budget > 65535 (must not emit invalid 16-bit BV literal)
    let res = verify_bmc(&m, &default_cfg(3, 100_000)).unwrap();
    assert_eq!(res.status, VerifyStatus::Verified { depth: 3 });
}

#[test]
fn power_cycle_budget_exact_for_1_2_and_3() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import Retain

@dataclass
class Inputs:
    pass

@dataclass
class Outputs:
    cycles: int = 0

@dataclass
class State:
    armed: bool = False
    booted: Retain[bool] = False
    cycles: Retain[int] = 0

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if st.booted and not st.armed:
        st.cycles = st.cycles + 1
    st.booted = True
    st.armed = True
    out.cycles = st.cycles
"#;
    for budget in [1usize, 2, 3] {
        // Upper bound `out.cycles <= budget` MUST verify over depth 6
        let sp_ok = SpecFile::parse_toml(&format!(
            "[[invariant]]\nname = \"at_most_{budget}\"\nexpr = \"out.cycles <= {budget}\"\n"
        ))
        .unwrap();
        let m_ok = attach_spec(compile_python(src, "pwr_cnt.py").unwrap(), &sp_ok).unwrap();
        let res_ok = verify_bmc(&m_ok, &default_cfg(6, budget)).unwrap();
        assert_eq!(res_ok.status, VerifyStatus::Verified { depth: 6 });

        // Tighter bound `out.cycles <= budget - 1` MUST find a counterexample with `budget` power cycles
        let less = budget - 1;
        let sp_fail = SpecFile::parse_toml(&format!(
            "[[invariant]]\nname = \"at_most_{less}\"\nexpr = \"out.cycles <= {less}\"\n"
        ))
        .unwrap();
        let m_fail = attach_spec(compile_python(src, "pwr_cnt.py").unwrap(), &sp_fail).unwrap();
        let res_fail = verify_bmc(&m_fail, &default_cfg(6, budget)).unwrap();
        assert_eq!(res_fail.status, VerifyStatus::Counterexample);
        let cex = res_fail.counterexample.unwrap();
        let pwr_count = cex.steps.iter().filter(|s| s.power_cycle).count();
        assert_eq!(pwr_count, budget);
    }
}
