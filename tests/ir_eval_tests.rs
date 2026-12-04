use estop::eval::{EvalWorkspace, MachineState};
use estop::ir::{
    BinOp, DomainBound, EnumDecl, ObligationKind, ScanMachineBuilder, Type, Val, eval_binary_total,
};

#[test]
fn python_floored_div_and_mod_all_sign_combos() {
    let cases: &[(i32, i32, i32, i32)] = &[
        (7, 3, 2, 1),
        (-7, 3, -3, 2),
        (7, -3, -3, -2),
        (-7, -3, 2, -1),
        (-6, 3, -2, 0),
        (6, -3, -2, 0),
        (0, -3, 0, 0),
        (i32::MIN, 3, -715_827_883, 1),
        (i32::MIN, -3, 715_827_882, -2),
        (i32::MIN, 1, i32::MIN, 0),
        // Totalized edge cases
        (i32::MIN, -1, i32::MIN, 0),
        (5, 0, 0, 0),
    ];

    for &(a, b, exp_q, exp_r) in cases {
        let q = eval_binary_total(BinOp::FloorDiv, Val::I32(a), Val::I32(b));
        let r = eval_binary_total(BinOp::FloorMod, Val::I32(a), Val::I32(b));
        assert_eq!(q, Val::I32(exp_q), "FloorDiv({a}, {b})");
        assert_eq!(r, Val::I32(exp_r), "FloorMod({a}, {b})");
    }
}

#[test]
fn checked_arithmetic_and_guard_suppression() {
    let mut b = ScanMachineBuilder::new();
    let en = b.add_input("en", Type::Bool, Val::Bool(false));
    let x = b.add_input("x", Type::I32, Val::I32(0));
    let y = b.add_input("y", Type::I32, Val::I32(0));
    let out_q = b.add_output("q", Type::I32, Val::I32(0));
    let out_r = b.add_output("r", Type::I32, Val::I32(0));
    let out_m = b.add_output("m", Type::I32, Val::I32(0));

    let g = b.input(en);
    let xn = b.input(x);
    let yn = b.input(y);

    let q = b.checked_floor_div(g, xn, yn, None);
    let r = b.checked_floor_mod(g, xn, yn, None);
    let m = b.checked_mul(g, xn, yn, None);

    let prev_q = b.output_prev(out_q);
    let prev_r = b.output_prev(out_r);
    let prev_m = b.output_prev(out_m);
    let nq = b.ite(g, q, prev_q);
    let nr = b.ite(g, r, prev_r);
    let nm = b.ite(g, m, prev_m);

    let machine = b.build(vec![], vec![nq, nr, nm]);
    let mut st = MachineState::cold_start(&machine);
    let mut ws = EvalWorkspace::new(&machine);

    // Guard false + div by zero => totalized, ZERO violations, outputs hold defaults.
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::Bool(false), Val::I32(10), Val::I32(0)],
        10,
        false,
    );
    assert!(v.is_empty());
    assert_eq!(st.outputs, vec![Val::I32(0), Val::I32(0), Val::I32(0)]);

    // Guard true + div by zero => DivByZero obligations fire for div and mod.
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::Bool(true), Val::I32(10), Val::I32(0)],
        10,
        false,
    );
    assert_eq!(v.len(), 2);
    assert!(
        v.iter()
            .all(|id| machine.obligations[id.0 as usize].kind == ObligationKind::DivByZero)
    );

    // Guard true + (MIN, -1): FloorDiv overflows, Mul overflows, FloorMod does NOT overflow!
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::Bool(true), Val::I32(i32::MIN), Val::I32(-1)],
        10,
        false,
    );
    let names: Vec<&str> = v
        .iter()
        .map(|id| machine.obligations[id.0 as usize].name.as_str())
        .collect();
    assert_eq!(names, vec!["div_overflow", "mul_overflow"]);
    assert_eq!(st.outputs[1], Val::I32(0)); // MIN % -1 == 0

    // Valid negative division (-7, 3) => q=-3, r=2, m=-21, zero violations.
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::Bool(true), Val::I32(-7), Val::I32(3)],
        10,
        false,
    );
    assert!(v.is_empty());
    assert_eq!(st.outputs, vec![Val::I32(-3), Val::I32(2), Val::I32(-21)]);
}

#[test]
fn checked_add_sub_neg_and_narrowing_cast() {
    let mut b = ScanMachineBuilder::new();
    let x = b.add_input("x", Type::I16, Val::I16(0));
    let y = b.add_input("y", Type::I16, Val::I16(0));
    let _out_add = b.add_output("add", Type::I16, Val::I16(0));
    let _out_sub = b.add_output("sub", Type::I16, Val::I16(0));
    let _out_neg = b.add_output("neg", Type::I16, Val::I16(0));
    let _out_u16 = b.add_output("as_u16", Type::U16, Val::U16(0));

    let t = b.bool_const(true);
    let xn = b.input(x);
    let yn = b.input(y);

    let add = b.checked_add(t, xn, yn, None);
    let sub = b.checked_sub(t, xn, yn, None);
    let neg = b.checked_neg(t, xn, None);
    let u = b.checked_cast(t, xn, Type::U16, None);

    let machine = b.build(vec![], vec![add, sub, neg, u]);
    let mut st = MachineState::cold_start(&machine);
    let mut ws = EvalWorkspace::new(&machine);

    // x = 32767, y = 1 => add overflows; sub, neg, cast ok
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::I16(i16::MAX), Val::I16(1)],
        10,
        false,
    );
    let names: Vec<&str> = v
        .iter()
        .map(|id| machine.obligations[id.0 as usize].name.as_str())
        .collect();
    assert_eq!(names, vec!["add_overflow"]);

    // x = -32768, y = 1 => sub overflows, neg overflows, cast to u16 overflows
    let v = ws.step(
        &machine,
        &mut st,
        &[Val::I16(i16::MIN), Val::I16(1)],
        10,
        false,
    );
    let names: Vec<&str> = v
        .iter()
        .map(|id| machine.obligations[id.0 as usize].name.as_str())
        .collect();
    assert_eq!(names, vec!["sub_overflow", "neg_overflow", "cast_overflow"]);

    // x = 100, y = 50 => all ok
    let v = ws.step(&machine, &mut st, &[Val::I16(100), Val::I16(50)], 10, false);
    assert!(v.is_empty());
    assert_eq!(
        st.outputs,
        vec![Val::I16(150), Val::I16(50), Val::I16(-100), Val::U16(100)]
    );
}

#[test]
fn power_cycle_preserves_retain_and_observer_and_resets_volatile_and_outputs() {
    let mut b = ScanMachineBuilder::new();
    let phase_enum = b.add_enum(EnumDecl::new(
        "Phase",
        vec!["IDLE".into(), "RUN".into(), "FAULT".into()],
    ));
    assert_eq!(b.enums[phase_enum.0 as usize].bit_width, 2);

    let inc = b.add_input("inc", Type::Bool, Val::Bool(false));
    let out_seen_pwr = b.add_output("seen_pwr", Type::Bool, Val::Bool(false));
    let out_sticky = b.add_output("sticky", Type::I32, Val::I32(0));

    let s_vol = b.add_state("vol", Type::I32, Val::I32(0), false, false, vec![]);
    let s_ret = b.add_state("ret", Type::I32, Val::I32(0), true, false, vec![]);
    let s_obs = b.add_state(
        "obs",
        Type::I32,
        Val::I32(0),
        false,
        true,
        vec![DomainBound::IntRange { min: 0, max: 100 }],
    );

    let g = b.input(inc);
    let one = b.i32_const(1);
    let vol_cur = b.state(s_vol);
    let ret_cur = b.state(s_ret);
    let obs_cur = b.state(s_obs);
    let sticky_cur = b.output_prev(out_sticky);

    let vol_inc = b.binary(BinOp::Add, vol_cur, one);
    let ret_inc = b.binary(BinOp::Add, ret_cur, one);
    let obs_inc = b.binary(BinOp::Add, obs_cur, one);
    let sticky_inc = b.binary(BinOp::Add, sticky_cur, one);

    let vol_next = b.ite(g, vol_inc, vol_cur);
    let ret_next = b.ite(g, ret_inc, ret_cur);
    let obs_next = b.ite(g, obs_inc, obs_cur);
    let sticky_next = b.ite(g, sticky_inc, sticky_cur);
    let pwr = b.power_cycled();

    // Ensure out_seen_pwr & out_sticky match expected order
    assert_eq!(out_seen_pwr.0, 0);
    assert_eq!(out_sticky.0, 1);

    let machine = b.build(vec![vol_next, ret_next, obs_next], vec![pwr, sticky_next]);
    let mut st = MachineState::cold_start(&machine);
    let mut ws = EvalWorkspace::new(&machine);

    // Scan 0: increment everything
    ws.step(&machine, &mut st, &[Val::Bool(true)], 10, false);
    assert_eq!(st.state, vec![Val::I32(1), Val::I32(1), Val::I32(1)]);
    assert_eq!(st.outputs, vec![Val::Bool(false), Val::I32(1)]);

    // Scan 1: PowerCycle with inc=false => vol & sticky reset to 0, ret & obs stay 1, seen_pwr=true
    ws.step(&machine, &mut st, &[Val::Bool(false)], 10, true);
    assert_eq!(st.state, vec![Val::I32(0), Val::I32(1), Val::I32(1)]);
    assert_eq!(st.outputs, vec![Val::Bool(true), Val::I32(0)]);

    // Scan 2: normal scan, seen_pwr returns to false
    ws.step(&machine, &mut st, &[Val::Bool(true)], 10, false);
    assert_eq!(st.state, vec![Val::I32(1), Val::I32(2), Val::I32(2)]);
    assert_eq!(st.outputs, vec![Val::Bool(false), Val::I32(1)]);
}

#[test]
fn hash_consing_and_constant_folding() {
    let mut b = ScanMachineBuilder::new();
    let x = b.add_input("x", Type::I32, Val::I32(0));
    let xn1 = b.input(x);
    let xn2 = b.input(x);
    assert_eq!(xn1, xn2);

    let c1 = b.i32_const(5);
    let c2 = b.i32_const(7);
    let sum = b.binary(BinOp::Add, c1, c2);
    assert_eq!(b.const_val(sum), Some(Val::I32(12)));

    let t = b.bool_const(true);
    let f = b.bool_const(false);
    assert_eq!(b.ite(t, xn1, c1), xn1);
    assert_eq!(b.ite(f, xn1, c1), c1);
    assert_eq!(b.and(t, f), f);
}
