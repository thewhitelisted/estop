//! Phase 5 tests: seed determinism, physical fault fuzzing (multi-scan TON + PowerCycle),
//! 3-pass DDmin shrinker, Pass 3 SMT simplification (verify + equiv), and ASCII waveform UX.

use estop::frontend::compile_python;
use estop::fuzz::{FuzzConfig, FuzzStatus, run_fuzzer};
use estop::report::{render_equiv_waveform, render_waveform};
use estop::shrink::{
    ShrinkOpts, shrink_counterexample, simplify_equiv_counterexample, simplify_smt_counterexample,
};
use estop::smt::{BmcConfig, SolverKind, VerifyStatus, verify_bmc, verify_equiv};
use estop::spec::{SpecFile, attach_spec};

#[test]
fn fuzzer_is_seed_deterministic_and_cracks_multi_scan_ton_and_power_cycle() {
    // Requires holding `start=True` for 15+ consecutive scans (150ms TON at 10ms)
    // AND triggering a PowerCycle afterward so Retain[SR] auto-restarts!
    let src = r#"
from dataclasses import dataclass
from enum import Enum
from estop_rt import Retain, TON, SR, ton, sr

class Phase(Enum):
    IDLE = 0
    PURGE = 1
    RUN = 2

@dataclass
class Inputs:
    start: bool = False
    estop: bool = False
    pressure: int = 0

@dataclass
class Outputs:
    valve: bool = False

@dataclass
class State:
    phase: Phase = Phase.IDLE
    purge_ton: TON = ton(150)
    run_latch: Retain[SR] = sr()

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.estop:
        st.phase = Phase.IDLE
        out.valve = False
        return
    if st.purge_ton.step(inp.start, dt_ms):
        st.phase = Phase.RUN
        st.run_latch.step(True, False)
    elif inp.start:
        st.phase = Phase.PURGE
    out.valve = st.run_latch.q
"#;

    let sp = SpecFile::parse_toml(
        r#"
[[assume]]
name = "valid_pressure"
expr = "inp.pressure >= 0 and inp.pressure <= 1000"

[[invariant]]
name = "no_power_cycle_restart"
expr = "implies(power_cycled, not out.valve)"
"#,
    )
    .unwrap();

    let m = attach_spec(compile_python(src, "reactor_mini.py").unwrap(), &sp).unwrap();
    let cfg = FuzzConfig {
        seed: 42,
        max_traces: 1000,
        max_seconds: None,
        max_scans: 80,
        dt_min: 10,
        dt_max: 10,
        max_power_cycles: 1,
        stuck_at_ports: vec![0],
        bounce_ports: vec![],
    };

    let r1 = run_fuzzer(&m, &cfg);
    let r2 = run_fuzzer(&m, &cfg);

    assert_eq!(r1.status, FuzzStatus::Counterexample);
    assert_eq!(r1.traces_run, r2.traces_run);
    assert_eq!(r1.coverage_hits, r2.coverage_hits);
    assert_eq!(
        r1.counterexample, r2.counterexample,
        "same seed must be byte-for-byte identical"
    );

    // Shrink the noisy fuzz trace with 3-pass DDmin!
    let raw_cex = r1.counterexample.unwrap();
    let shrunk = shrink_counterexample(&m, &raw_cex, ShrinkOpts::new(10, 10, 1));
    assert!(
        shrunk.steps.len() <= raw_cex.steps.len(),
        "shrinker must not grow trace"
    );
    // Minimum theoretical length to trip 150ms TON at 10ms (16 scans: 0..=15) + 1 PowerCycle scan = 17 scans!
    assert!(
        shrunk.steps.len() <= 20,
        "expected tight shrunk trace (<=20 scans), got {}",
        shrunk.steps.len()
    );
    assert!(shrunk.steps.last().unwrap().power_cycle);

    // Check ASCII waveform rendering: Enum names, [R] retain tag, PWR marker, 16-scan wrapping, NO_COLOR, hidden internals
    let wf_compact = render_waveform(&m, &shrunk, false, false);
    assert!(
        !wf_compact.contains("\x1b["),
        "no ANSI escapes when use_color=false"
    );
    assert!(
        wf_compact.contains("PURGE"),
        "Enum variant name must be rendered"
    );
    assert!(
        wf_compact.contains("RUN"),
        "Enum variant name must be rendered"
    );
    assert!(
        wf_compact.contains("[R]"),
        "retained state slot must show [R]"
    );
    assert!(
        wf_compact.contains("PWR"),
        "PowerCycle marker must be shown"
    );
    assert!(
        !wf_compact.contains("was_in"),
        "internal timer bookkeeping `.was_in` must be hidden by default"
    );
    assert!(
        !wf_compact.contains("obs."),
        "internal observer slots must be hidden by default"
    );
    // Since shrunk.steps.len() >= 17 (> 16), it must wrap into a second horizontal chunk with S16!
    assert!(
        wf_compact.contains("S16"),
        "wide trace must wrap cleanly into 16-scan chunks"
    );

    let wf_all = render_waveform(&m, &shrunk, true, false);
    assert!(
        wf_all.contains("was_in"),
        "--all-signals must reveal internal bookkeeping slots"
    );
}

#[test]
fn pass3_simplifies_ugly_smt_integers_for_both_verify_and_equiv() {
    let src_a = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    pressure: int = 0
    unused_sensor: int = 0

@dataclass
class Outputs:
    alarm: bool = False

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.alarm = inp.pressure > 500
    assert not out.alarm, "pressure exceeded 500"
"#;

    let ma = compile_python(src_a, "a.py").unwrap();
    let cfg = BmcConfig {
        depth: 3,
        dt_min: 10,
        dt_max: 10,
        max_power_cycles: 0,
        solver: SolverKind::Z3,
        timeout_ms: Some(10_000),
        kinduction: false,
        dump_smt: None,
    };

    // 1. Verify Pass 3: binary-searches solver's arbitrary large i32 down to exact boundary `501` and zeros `unused_sensor`!
    let res = verify_bmc(&ma, &cfg).unwrap();
    assert_eq!(res.status, VerifyStatus::Counterexample);
    let simplified = simplify_smt_counterexample(
        &ma,
        res.counterexample.as_ref().unwrap(),
        ShrinkOpts::new(10, 10, 0),
    );
    assert_eq!(simplified.steps[0].inputs[0], estop::ir::Val::I32(501));
    assert_eq!(simplified.steps[0].inputs[1], estop::ir::Val::I32(0));

    // 2. Equiv Pass 3: `> 500` vs `>= 500` diverges ONLY at `500`, and `unused_sensor` shrinks to `0`!
    let src_b = r#"
from dataclasses import dataclass

@dataclass
class Inputs:
    pressure: int = 0
    unused_sensor: int = 0

@dataclass
class Outputs:
    alarm: bool = False

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.alarm = inp.pressure >= 500
"#;
    let mb = compile_python(src_b, "b.py").unwrap();
    let eq_res = verify_equiv(&ma, &mb, &cfg, false).unwrap();
    assert_eq!(eq_res.status, VerifyStatus::Counterexample);
    let eq_simp = simplify_equiv_counterexample(
        &ma,
        &mb,
        eq_res.counterexample.as_ref().unwrap(),
        ShrinkOpts::new(10, 10, 0),
        false,
    );
    assert_eq!(eq_simp.steps[0].inputs[0], estop::ir::Val::I32(500));
    assert_eq!(eq_simp.steps[0].inputs[1], estop::ir::Val::I32(0));

    let eq_wf = render_equiv_waveform(&ma, &mb, &eq_simp, false, false);
    assert!(eq_wf.contains("[DIFF]"));
    assert!(eq_wf.contains("A.out.alarm"));
    assert!(eq_wf.contains("B.out.alarm"));
}
