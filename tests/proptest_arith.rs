//! Property-based refinement tests verifying `ScanMachine` checked bitvector arithmetic
//! and casts against exact `i128` mathematical semantics across all 4 integer widths.

use proptest::prelude::*;

use estop::eval::{EvalWorkspace, MachineState};
use estop::ir::{ScanMachineBuilder, Type, Val};

fn exact_python_floor_div_mod(a: i128, b: i128) -> (i128, i128) {
    let q = a / b;
    let r = a % b;
    if r != 0 && ((a < 0) != (b < 0)) {
        (q - 1, r + b)
    } else {
        (q, r)
    }
}

fn edge_or_any_i32() -> impl Strategy<Value = i32> {
    prop_oneof![
        1 => Just(i32::MIN),
        1 => Just(i32::MIN + 1),
        1 => Just(i32::MAX),
        1 => Just(i32::MAX - 1),
        1 => Just(-1),
        1 => Just(0),
        1 => Just(1),
        1 => Just(2),
        1 => Just(-2),
        1 => Just(3),
        1 => Just(-3),
        6 => any::<i32>(),
    ]
}

fn edge_or_any_u32() -> impl Strategy<Value = u32> {
    prop_oneof![
        1 => Just(0u32),
        1 => Just(1u32),
        1 => Just(2u32),
        1 => Just(u32::MAX),
        1 => Just(u32::MAX - 1),
        1 => Just(i32::MAX as u32),
        1 => Just((i32::MAX as u32) + 1),
        6 => any::<u32>(),
    ]
}

fn edge_or_any_i16() -> impl Strategy<Value = i16> {
    prop_oneof![
        1 => Just(i16::MIN),
        1 => Just(i16::MIN + 1),
        1 => Just(i16::MAX),
        1 => Just(-1),
        1 => Just(0),
        1 => Just(1),
        6 => any::<i16>(),
    ]
}

fn edge_or_any_u16() -> impl Strategy<Value = u16> {
    prop_oneof![
        1 => Just(0u16),
        1 => Just(1u16),
        1 => Just(u16::MAX),
        1 => Just(i16::MAX as u16),
        6 => any::<u16>(),
    ]
}

fn check_int_ops(ty: Type, a: Val, b: Val) {
    let (min_v, max_v) = ty.int_bounds().unwrap();
    let min_128 = min_v as i128;
    let max_128 = max_v as i128;
    let a128 = a.as_i64() as i128;
    let b128 = b.as_i64() as i128;

    let mut mb = ScanMachineBuilder::new();
    let ia = mb.add_input("a", ty, ty.default_val());
    let ib = mb.add_input("b", ty, ty.default_val());
    let _o_add = mb.add_output("add", ty, ty.default_val());
    let _o_sub = mb.add_output("sub", ty, ty.default_val());
    let _o_mul = mb.add_output("mul", ty, ty.default_val());
    let _o_div = mb.add_output("div", ty, ty.default_val());
    let _o_mod = mb.add_output("mod", ty, ty.default_val());
    let _o_neg = if ty.is_signed() {
        Some(mb.add_output("neg", ty, ty.default_val()))
    } else {
        None
    };

    let t = mb.bool_const(true);
    let an = mb.input(ia);
    let bn = mb.input(ib);

    let add = mb.checked_add(t, an, bn, None);
    let sub = mb.checked_sub(t, an, bn, None);
    let mul = mb.checked_mul(t, an, bn, None);
    let div = mb.checked_floor_div(t, an, bn, None);
    let rem = mb.checked_floor_mod(t, an, bn, None);
    let mut outs = vec![add, sub, mul, div, rem];
    if ty.is_signed() {
        outs.push(mb.checked_neg(t, an, None));
    }

    let machine = mb.build(vec![], outs);
    let mut st = MachineState::cold_start(&machine);
    let mut ws = EvalWorkspace::new(&machine);
    let viols = ws.step(&machine, &mut st, &[a, b], 10, false);

    let fired = |name: &str| {
        viols
            .iter()
            .any(|id| machine.obligations[id.0 as usize].name == name)
    };

    // Add
    let exp_add = a128 + b128;
    if exp_add < min_128 || exp_add > max_128 {
        assert!(
            fired("add_overflow"),
            "missed add_overflow for {a:?} + {b:?}"
        );
    } else {
        assert!(
            !fired("add_overflow"),
            "false add_overflow for {a:?} + {b:?}"
        );
        assert_eq!(st.outputs[0].as_i64() as i128, exp_add);
    }

    // Sub
    let exp_sub = a128 - b128;
    if exp_sub < min_128 || exp_sub > max_128 {
        assert!(
            fired("sub_overflow"),
            "missed sub_overflow for {a:?} - {b:?}"
        );
    } else {
        assert!(
            !fired("sub_overflow"),
            "false sub_overflow for {a:?} - {b:?}"
        );
        assert_eq!(st.outputs[1].as_i64() as i128, exp_sub);
    }

    // Mul
    let exp_mul = a128 * b128;
    if exp_mul < min_128 || exp_mul > max_128 {
        assert!(
            fired("mul_overflow"),
            "missed mul_overflow for {a:?} * {b:?}"
        );
    } else {
        assert!(
            !fired("mul_overflow"),
            "false mul_overflow for {a:?} * {b:?}"
        );
        assert_eq!(st.outputs[2].as_i64() as i128, exp_mul);
    }

    // FloorDiv & FloorMod
    if b128 == 0 {
        assert!(fired("div_by_zero"));
        assert!(fired("mod_by_zero"));
    } else {
        assert!(!fired("div_by_zero"));
        assert!(!fired("mod_by_zero"));
        let (exp_q, exp_r) = exact_python_floor_div_mod(a128, b128);
        // FloorMod never overflows (even MIN % -1 == 0)
        assert_eq!(st.outputs[4].as_i64() as i128, exp_r);
        if exp_q < min_128 || exp_q > max_128 {
            assert!(
                fired("div_overflow"),
                "missed div_overflow for {a:?} // {b:?}"
            );
        } else {
            assert!(
                !fired("div_overflow"),
                "false div_overflow for {a:?} // {b:?}"
            );
            assert_eq!(st.outputs[3].as_i64() as i128, exp_q);
            // Exact division identity: q * b + r == a
            assert_eq!(exp_q * b128 + exp_r, a128);
        }
    }

    // Signed Neg
    if ty.is_signed() {
        let exp_neg = -a128;
        if exp_neg < min_128 || exp_neg > max_128 {
            assert!(fired("neg_overflow"));
        } else {
            assert!(!fired("neg_overflow"));
            assert_eq!(st.outputs[5].as_i64() as i128, exp_neg);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn prop_i32_arithmetic_refines_math_int(a in edge_or_any_i32(), b in edge_or_any_i32()) {
        check_int_ops(Type::I32, Val::I32(a), Val::I32(b));
    }

    #[test]
    fn prop_u32_arithmetic_refines_math_int(a in edge_or_any_u32(), b in edge_or_any_u32()) {
        check_int_ops(Type::U32, Val::U32(a), Val::U32(b));
    }

    #[test]
    fn prop_i16_arithmetic_refines_math_int(a in edge_or_any_i16(), b in edge_or_any_i16()) {
        check_int_ops(Type::I16, Val::I16(a), Val::I16(b));
    }

    #[test]
    fn prop_u16_arithmetic_refines_math_int(a in edge_or_any_u16(), b in edge_or_any_u16()) {
        check_int_ops(Type::U16, Val::U16(a), Val::U16(b));
    }

    #[test]
    fn prop_checked_casts_all_pairs(v in edge_or_any_i32()) {
        let targets = [Type::I16, Type::U16, Type::I32, Type::U32];
        for dst in targets {
            let mut mb = ScanMachineBuilder::new();
            let ix = mb.add_input("x", Type::I32, Val::I32(0));
            let _ox = mb.add_output("y", dst, dst.default_val());
            let t = mb.bool_const(true);
            let xn = mb.input(ix);
            let cast_n = mb.checked_cast(t, xn, dst, None);
            let m = mb.build(vec![], vec![cast_n]);

            let mut st = MachineState::cold_start(&m);
            let mut ws = EvalWorkspace::new(&m);
            let viols = ws.step(&m, &mut st, &[Val::I32(v)], 10, false);

            let (dmin, dmax) = dst.int_bounds().unwrap();
            let v64 = v as i64;
            if v64 < dmin || v64 > dmax {
                assert_eq!(viols.len(), 1, "cast {v} -> {dst:?} must overflow");
            } else {
                assert!(viols.is_empty(), "cast {v} -> {dst:?} must not overflow");
                assert_eq!(st.outputs[0].as_i64(), v64);
            }
        }
    }
}
