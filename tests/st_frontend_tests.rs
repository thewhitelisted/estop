//! Phase 7 tests: IEC 61131-3 Structured Text (`.st`) frontend, diagnostics,
//! Python-to-ST FB parity, and `demo/legacy_migration/` equivalence checks.

use std::fs;
use std::path::Path;

use estop::frontend::compile_controller;
use estop::frontend::st::compile_st;
use estop::smt::{BmcConfig, SolverKind, VerifyStatus, verify_equiv};

fn equiv_cfg(depth: usize, max_power_cycles: usize) -> BmcConfig {
    BmcConfig {
        depth,
        dt_min: 5,
        dt_max: 20,
        max_power_cycles,
        solver: SolverKind::Z3,
        timeout_ms: Some(15_000),
        kinduction: false,
        dump_smt: None,
    }
}

#[test]
fn st_case_insensitivity_nested_comments_time_literals_and_fb_outputs() {
    let src = r#"
(* Outer comment (* nested comment *) still comment *)
// Single-line comment
program DemoSt
var_input
    InSig : BOOL := FALSE;
    Val : DINT := 0;
end_var
var_output
    OutQ : BOOL := FALSE;
    OutEt : DINT := 0;
    Scaled : DINT := 0;
end_var
var
    T1 : TON;
end_var
    t1(in := insig, pt := T#2s, q => outq, et => outet);
    if VAL > 10 then
        SCALED := val * 2;
    elsif val < -10 then
        scaled := -val;
    else
        scaled := val + 1;
    end_if;
end_program
"#;

    let m = compile_st(src, "demo.st").expect("valid ST should compile");
    assert_eq!(m.inputs.len(), 2);
    assert_eq!(m.outputs.len(), 3);
    assert!(m.obligations.iter().any(|o| o.name == "mul_overflow"));
    assert!(m.obligations.iter().any(|o| o.name == "neg_overflow"));
    assert!(m.obligations.iter().any(|o| o.name == "add_overflow"));
}

#[test]
fn st_rejects_division_mod_dynamic_pt_conflicting_pt_and_non_deterministic_constructs() {
    let div_src = r#"
PROGRAM BadDiv
VAR_INPUT A : DINT; B : DINT; END_VAR
VAR_OUTPUT Q : DINT; END_VAR
Q := A / B;
END_PROGRAM
"#;
    let err = compile_st(div_src, "div.st").unwrap_err();
    assert!(err.message.contains("truncated vs Python floored"));

    let mod_src = r#"
PROGRAM BadMod
VAR_INPUT A : DINT; B : DINT; END_VAR
VAR_OUTPUT R : DINT; END_VAR
R := A MOD B;
END_PROGRAM
"#;
    let err = compile_st(mod_src, "mod.st").unwrap_err();
    assert!(err.message.contains("truncated vs Python floored"));

    let dyn_pt = r#"
PROGRAM BadDynPt
VAR_INPUT En : BOOL; Dur : DINT; END_VAR
VAR_OUTPUT Q : BOOL; END_VAR
VAR T1 : TON; END_VAR
T1(IN := En, PT := Dur);
Q := T1.Q;
END_PROGRAM
"#;
    let err = compile_st(dyn_pt, "dyn.st").unwrap_err();
    assert!(err.message.contains("compile-time constant"));

    let conflict_pt = r#"
PROGRAM BadConflictPt
VAR_INPUT En : BOOL; END_VAR
VAR_OUTPUT Q : BOOL; END_VAR
VAR T1 : TON; END_VAR
IF En THEN
    T1(IN := TRUE, PT := T#10ms);
ELSE
    T1(IN := FALSE, PT := T#20ms);
END_IF;
Q := T1.Q;
END_PROGRAM
"#;
    let err = compile_st(conflict_pt, "conflict.st").unwrap_err();
    assert!(err.message.contains("conflicting `PT`"));

    let while_src = r#"
PROGRAM BadWhile
VAR_INPUT En : BOOL; END_VAR
VAR_OUTPUT Q : BOOL; END_VAR
WHILE En DO
    Q := TRUE;
END_WHILE;
END_PROGRAM
"#;
    let err = compile_st(while_src, "while.st").unwrap_err();
    assert!(err.message.contains("WHILE"));

    let real_src = r#"
PROGRAM BadReal
VAR_INPUT X : REAL; END_VAR
VAR_OUTPUT Y : BOOL; END_VAR
Y := FALSE;
END_PROGRAM
"#;
    let err = compile_st(real_src, "real.st").unwrap_err();
    assert!(err.message.contains("REAL"));

    let trailing_src = r#"
PROGRAM BadTrailing
VAR_INPUT X : BOOL; END_VAR
VAR_OUTPUT Y : BOOL; END_VAR
Y := X;
END_PROGRAM
GARBAGE := 1;
"#;
    let err = compile_st(trailing_src, "trailing.st").unwrap_err();
    assert!(err.message.contains("trailing token"));
}

#[test]
fn legacy_migration_demo_catches_buggy_and_proves_fixed_equivalent() {
    let st_path = Path::new("demo/legacy_migration/legacy_interlock.st");
    let buggy_path = Path::new("demo/legacy_migration/migrated_buggy.py");
    let fixed_path = Path::new("demo/legacy_migration/migrated_fixed.py");

    let ma = compile_controller(&fs::read_to_string(st_path).unwrap(), st_path).unwrap();
    let mb_buggy =
        compile_controller(&fs::read_to_string(buggy_path).unwrap(), buggy_path).unwrap();
    let mb_fixed =
        compile_controller(&fs::read_to_string(fixed_path).unwrap(), fixed_path).unwrap();

    // 1. Buggy migration (dropped Retain[RS]): caught at Scan 1 on PowerCycle + verified by dual oracle!
    let res_bug = verify_equiv(&ma, &mb_buggy, &equiv_cfg(10, 1), true).unwrap();
    assert_eq!(res_bug.status, VerifyStatus::Counterexample);
    let cex = res_bug.counterexample.unwrap();
    assert_eq!(cex.failing_scan, 1);
    assert!(cex.steps[1].power_cycle);
    assert_eq!(cex.mismatching_outputs, vec!["Alarm".to_string()]);

    // 2. Fixed migration: proved bit-for-bit equivalent over 20 scans with PowerCycle + dt jitter!
    let res_ok = verify_equiv(&ma, &mb_fixed, &equiv_cfg(20, 1), true).unwrap();
    assert_eq!(res_ok.status, VerifyStatus::Verified { depth: 20 });
}
