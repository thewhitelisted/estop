//! Flat `QF_BV` SMT-LIB2 encoder for `ScanMachine`.

use std::fmt::Write;

use crate::ir::{BinOp, DomainBound, EnumDecl, Expr, ScanMachine, Type, UnaryOp, Val};

/// Format an SMT-LIB2 sort for `ty`.
pub fn smt_sort(ty: Type, enums: &[EnumDecl]) -> String {
    match ty {
        Type::Bool => "Bool".to_string(),
        Type::I16 | Type::U16 => "(_ BitVec 16)".to_string(),
        Type::I32 | Type::U32 => "(_ BitVec 32)".to_string(),
        Type::Enum(id) => format!("(_ BitVec {})", enums[id.0 as usize].bit_width),
    }
}

/// Format an SMT-LIB2 constant literal for `val`.
pub fn smt_val(val: Val, enums: &[EnumDecl]) -> String {
    match val {
        Val::Bool(b) => if b { "true" } else { "false" }.to_string(),
        Val::I16(v) => format!("#x{:04x}", v as u16),
        Val::U16(v) => format!("#x{:04x}", v),
        Val::I32(v) => format!("#x{:08x}", v as u32),
        Val::U32(v) => format!("#x{:08x}", v),
        Val::Enum(id, idx) => {
            let w = enums[id.0 as usize].bit_width as usize;
            format!("#b{:0width$b}", idx, width = w)
        }
    }
}

/// Emit `(_ bvN W)` for a non-negative integer constant `n` of width `w`.
fn bv_const(n: u64, w: u8) -> String {
    format!("(_ bv{n} {w})")
}

/// Emit a signed `i64` constant as an SMT-LIB2 bitvector literal of width `w`.
fn bv_signed(v: i64, w: u8) -> String {
    match w {
        16 => format!("#x{:04x}", v as u16),
        32 => format!("#x{:08x}", v as u32),
        _ => {
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            format!("#b{:0width$b}", (v as u64) & mask, width = w as usize)
        }
    }
}

/// Emit initial-state declarations at step `0`.
/// If `constrained_init` is true (BMC), pins `s_0_*` and `o_0_*` to cold-start defaults.
/// If `constrained_init` is false (k-induction step case), declares them symbolically
/// and asserts structural domain invariants (`Enum < variant_count`, `DomainBound`s).
pub fn emit_step0_state(
    out: &mut String,
    machine: &ScanMachine,
    prefix: &str,
    constrained_init: bool,
) {
    for (i, slot) in machine.state.iter().enumerate() {
        let sort = smt_sort(slot.ty, &machine.enums);
        if constrained_init {
            let init_lit = smt_val(slot.init, &machine.enums);
            writeln!(out, "(define-const {prefix}s_0_{i} {sort} {init_lit})").unwrap();
        } else {
            writeln!(out, "(declare-const {prefix}s_0_{i} {sort})").unwrap();
            emit_enum_domain_assert(out, &format!("{prefix}s_0_{i}"), slot.ty, &machine.enums);
            for bound in &slot.bounds {
                match *bound {
                    DomainBound::IntRange { min, max } => {
                        let w = slot.ty.bit_width(&machine.enums);
                        let (ge, le) = if slot.ty.is_signed() {
                            ("bvsge", "bvsle")
                        } else {
                            ("bvuge", "bvule")
                        };
                        writeln!(
                            out,
                            "(assert (and ({ge} {prefix}s_0_{i} {}) ({le} {prefix}s_0_{i} {})))",
                            bv_signed(min, w),
                            bv_signed(max, w)
                        )
                        .unwrap();
                    }
                    DomainBound::ImpliesZero { cond_state } => {
                        let w = slot.ty.bit_width(&machine.enums);
                        writeln!(
                            out,
                            "(assert (=> (not {prefix}s_0_{}) (= {prefix}s_0_{i} {})))",
                            cond_state.0,
                            bv_const(0, w)
                        )
                        .unwrap();
                    }
                    DomainBound::ImpliesLt { cond_state, bound } => {
                        let w = slot.ty.bit_width(&machine.enums);
                        let lt = if slot.ty.is_signed() {
                            "bvslt"
                        } else {
                            "bvult"
                        };
                        writeln!(
                            out,
                            "(assert (=> {prefix}s_0_{} ({lt} {prefix}s_0_{i} {})))",
                            cond_state.0,
                            bv_signed(bound, w)
                        )
                        .unwrap();
                    }
                }
            }
        }
    }

    for (i, port) in machine.outputs.iter().enumerate() {
        let sort = smt_sort(port.ty, &machine.enums);
        if constrained_init {
            let def_lit = smt_val(port.default, &machine.enums);
            writeln!(out, "(define-const {prefix}o_0_{i} {sort} {def_lit})").unwrap();
        } else {
            writeln!(out, "(declare-const {prefix}o_0_{i} {sort})").unwrap();
            emit_enum_domain_assert(out, &format!("{prefix}o_0_{i}"), port.ty, &machine.enums);
        }
    }
}

/// Assert `0 <= var < variant_count` for `Enum` types when `variant_count < 2^W`.
pub fn emit_enum_domain_assert(out: &mut String, var: &str, ty: Type, enums: &[EnumDecl]) {
    if let Type::Enum(eid) = ty {
        let decl = &enums[eid.0 as usize];
        let count = decl.variant_count() as u64;
        let max_pow2 = 1u64 << decl.bit_width;
        if count < max_pow2 {
            writeln!(
                out,
                "(assert (bvult {var} {}))",
                bv_const(count, decl.bit_width)
            )
            .unwrap();
        }
    }
}

/// Declare shared step-`k` symbolic inputs (`x_k_i`), `dt_k`, and `pwr_k`.
pub fn emit_step_inputs(
    out: &mut String,
    machine: &ScanMachine,
    k: usize,
    dt_min: i32,
    dt_max: i32,
    allow_power_cycle: bool,
) {
    for (i, port) in machine.inputs.iter().enumerate() {
        let sort = smt_sort(port.ty, &machine.enums);
        writeln!(out, "(declare-const x_{k}_{i} {sort})").unwrap();
        emit_enum_domain_assert(out, &format!("x_{k}_{i}"), port.ty, &machine.enums);
    }

    if dt_min == dt_max {
        writeln!(
            out,
            "(define-const dt_{k} (_ BitVec 32) {})",
            bv_signed(dt_min as i64, 32)
        )
        .unwrap();
    } else {
        writeln!(out, "(declare-const dt_{k} (_ BitVec 32))").unwrap();
        writeln!(
            out,
            "(assert (and (bvsge dt_{k} {}) (bvsle dt_{k} {})))",
            bv_signed(dt_min as i64, 32),
            bv_signed(dt_max as i64, 32)
        )
        .unwrap();
    }

    if k == 0 || !allow_power_cycle {
        writeln!(out, "(define-const pwr_{k} Bool false)").unwrap();
    } else {
        writeln!(out, "(declare-const pwr_{k} Bool)").unwrap();
    }
}

/// Emit the single-scan transition for `machine` at step `k` (flat `(define-const ...)` SSA).
pub fn emit_step_transition(out: &mut String, machine: &ScanMachine, prefix: &str, k: usize) {
    // 1. Pre-scan state & outputs (apply PowerCycle reset when k >= 1)
    for (i, slot) in machine.state.iter().enumerate() {
        let sort = smt_sort(slot.ty, &machine.enums);
        if k == 0 || slot.retain || slot.observer {
            writeln!(
                out,
                "(define-const {prefix}s_pre_{k}_{i} {sort} {prefix}s_{k}_{i})"
            )
            .unwrap();
        } else {
            let init_lit = smt_val(slot.init, &machine.enums);
            writeln!(
                out,
                "(define-const {prefix}s_pre_{k}_{i} {sort} (ite pwr_{k} {init_lit} {prefix}s_{k}_{i}))"
            )
            .unwrap();
        }
    }

    for (i, port) in machine.outputs.iter().enumerate() {
        let sort = smt_sort(port.ty, &machine.enums);
        if k == 0 {
            writeln!(
                out,
                "(define-const {prefix}o_pre_{k}_{i} {sort} {prefix}o_{k}_{i})"
            )
            .unwrap();
        } else {
            let def_lit = smt_val(port.default, &machine.enums);
            writeln!(
                out,
                "(define-const {prefix}o_pre_{k}_{i} {sort} (ite pwr_{k} {def_lit} {prefix}o_{k}_{i}))"
            )
            .unwrap();
        }
    }

    // 2. Flat topological DAG nodes
    for (idx, expr) in machine.nodes.iter().enumerate() {
        let ty = machine.node_types[idx];
        let sort = smt_sort(ty, &machine.enums);
        let rhs = encode_expr(expr, machine, prefix, k);
        writeln!(out, "(define-const {prefix}n_{k}_{idx} {sort} {rhs})").unwrap();
    }

    // 3. Post-scan next state & outputs
    let k_next = k + 1;
    for (i, &nid) in machine.next_state.iter().enumerate() {
        let sort = smt_sort(machine.state[i].ty, &machine.enums);
        writeln!(
            out,
            "(define-const {prefix}s_{k_next}_{i} {sort} {prefix}n_{k}_{})",
            nid.0
        )
        .unwrap();
    }
    for (i, &nid) in machine.next_outputs.iter().enumerate() {
        let sort = smt_sort(machine.outputs[i].ty, &machine.enums);
        writeln!(
            out,
            "(define-const {prefix}o_{k_next}_{i} {sort} {prefix}n_{k}_{})",
            nid.0
        )
        .unwrap();
    }

    // 4. Assumption & obligation violation flags at step k
    for (i, a) in machine.assumes.iter().enumerate() {
        writeln!(
            out,
            "(define-const {prefix}assume_{k}_{i} Bool {prefix}n_{k}_{})",
            a.cond.0
        )
        .unwrap();
    }
    for (i, ob) in machine.obligations.iter().enumerate() {
        writeln!(
            out,
            "(define-const {prefix}viol_{k}_{i} Bool (and {prefix}n_{k}_{} (not {prefix}n_{k}_{})))",
            ob.guard.0, ob.cond.0
        )
        .unwrap();
    }
}

fn encode_expr(expr: &Expr, machine: &ScanMachine, prefix: &str, k: usize) -> String {
    match *expr {
        Expr::Const(v) => smt_val(v, &machine.enums),
        Expr::Input(id) => format!("x_{k}_{}", id.0),
        Expr::State(id) => format!("{prefix}s_pre_{k}_{}", id.0),
        Expr::OutputPrev(id) => format!("{prefix}o_pre_{k}_{}", id.0),
        Expr::Dt => format!("dt_{k}"),
        Expr::ScanIndex => bv_signed(k as i64, 32),
        Expr::PowerCycled => format!("pwr_{k}"),
        Expr::Unary { op, arg } => {
            let a = format!("{prefix}n_{k}_{}", arg.0);
            match op {
                UnaryOp::Not => format!("(not {a})"),
                UnaryOp::Neg => format!("(bvneg {a})"),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let a = format!("{prefix}n_{k}_{}", lhs.0);
            let b = format!("{prefix}n_{k}_{}", rhs.0);
            let lhs_ty = machine.node_type(lhs);
            let w = lhs_ty.bit_width(&machine.enums);
            let signed = lhs_ty.is_signed();

            match op {
                BinOp::And => format!("(and {a} {b})"),
                BinOp::Or => format!("(or {a} {b})"),
                BinOp::Eq => format!("(= {a} {b})"),
                BinOp::Ne => format!("(not (= {a} {b}))"),
                BinOp::Lt => format!("({} {a} {b})", if signed { "bvslt" } else { "bvult" }),
                BinOp::Le => format!("({} {a} {b})", if signed { "bvsle" } else { "bvule" }),
                BinOp::Gt => format!("({} {a} {b})", if signed { "bvsgt" } else { "bvugt" }),
                BinOp::Ge => format!("({} {a} {b})", if signed { "bvsge" } else { "bvuge" }),
                BinOp::Add => format!("(bvadd {a} {b})"),
                BinOp::Sub => format!("(bvsub {a} {b})"),
                BinOp::Mul => format!("(bvmul {a} {b})"),
                BinOp::MulNoOverflow => {
                    let hi = (2 * w) - 1;
                    let lo_hi = w - 1;
                    if signed {
                        format!(
                            "(let ((p (bvmul ((_ sign_extend {w}) {a}) ((_ sign_extend {w}) {b})))) (= p ((_ sign_extend {w}) ((_ extract {lo_hi} 0) p))))"
                        )
                    } else {
                        format!(
                            "(let ((p (bvmul ((_ zero_extend {w}) {a}) ((_ zero_extend {w}) {b})))) (= ((_ extract {hi} {w}) p) (_ bv0 {w})))"
                        )
                    }
                }
                BinOp::FloorDiv => {
                    if signed {
                        // Overflow-free signed floored division:
                        // q = bvsdiv(a, b), r = bvsrem(a, b)
                        // ite(r != 0 && ((a < 0) xor (b < 0)), q - 1, q)
                        format!(
                            "(ite (= {b} (_ bv0 {w})) (_ bv0 {w}) (let ((q (bvsdiv {a} {b})) (r (bvsrem {a} {b}))) (ite (and (not (= r (_ bv0 {w}))) (xor (bvslt {a} (_ bv0 {w})) (bvslt {b} (_ bv0 {w})))) (bvsub q (_ bv1 {w})) q)))"
                        )
                    } else {
                        format!("(ite (= {b} (_ bv0 {w})) (_ bv0 {w}) (bvudiv {a} {b}))")
                    }
                }
                BinOp::FloorMod => {
                    if signed {
                        format!("(ite (= {b} (_ bv0 {w})) (_ bv0 {w}) (bvsmod {a} {b}))")
                    } else {
                        format!("(ite (= {b} (_ bv0 {w})) (_ bv0 {w}) (bvurem {a} {b}))")
                    }
                }
            }
        }
        Expr::Cast { arg, target } => {
            let a = format!("{prefix}n_{k}_{}", arg.0);
            let src_ty = machine.node_type(arg);
            let sw = src_ty.bit_width(&machine.enums);
            let tw = target.bit_width(&machine.enums);
            if sw == tw {
                a
            } else if sw > tw {
                format!("((_ extract {} 0) {a})", tw - 1)
            } else {
                let ext = tw - sw;
                if src_ty.is_signed() {
                    format!("((_ sign_extend {ext}) {a})")
                } else {
                    format!("((_ zero_extend {ext}) {a})")
                }
            }
        }
        Expr::Ite {
            cond,
            then_val,
            else_val,
        } => {
            format!(
                "(ite {prefix}n_{k}_{} {prefix}n_{k}_{} {prefix}n_{k}_{})",
                cond.0, then_val.0, else_val.0
            )
        }
    }
}

/// Emit O(1)-per-step incremental power-cycle budget constraint for scan `k >= 1`:
/// enforces `sum_{t=1..=k} ite(pwr_t, 1, 0) <= budget` without overflow.
///
/// - For `budget == 1`: pure Boolean sequential counter (`pwr_seen_k`), zero bitvector adders.
/// - For `budget >= 2`: minimal-width running counter `pwr_cnt_k` wide enough for `budget + 1`
///   so `bvadd` never wraps.
pub fn emit_power_cycle_budget_step(out: &mut String, k: usize, budget: usize) {
    if k == 0 || budget >= u32::MAX as usize {
        return;
    }
    if budget == 0 {
        writeln!(out, "(assert (not pwr_{k}))").unwrap();
        return;
    }
    if budget == 1 {
        if k == 1 {
            writeln!(out, "(define-fun pwr_seen_1 () Bool pwr_1)").unwrap();
        } else {
            let prev = k - 1;
            writeln!(out, "(assert (not (and pwr_seen_{prev} pwr_{k})))").unwrap();
            writeln!(
                out,
                "(define-fun pwr_seen_{k} () Bool (or pwr_seen_{prev} pwr_{k}))"
            )
            .unwrap();
        }
        return;
    }
    // General budget >= 2: since pwr_cnt_{k-1} <= budget, pwr_cnt_{k-1} + 1 <= budget + 1 < 2^w.
    let w = (((budget as u64) + 1).ilog2() + 1).clamp(2, 32);
    if k == 1 {
        writeln!(
            out,
            "(define-fun pwr_cnt_1 () (_ BitVec {w}) (ite pwr_1 (_ bv1 {w}) (_ bv0 {w})))"
        )
        .unwrap();
    } else {
        let prev = k - 1;
        writeln!(
            out,
            "(define-fun pwr_cnt_{k} () (_ BitVec {w}) (bvadd pwr_cnt_{prev} (ite pwr_{k} (_ bv1 {w}) (_ bv0 {w}))))"
        )
        .unwrap();
        writeln!(out, "(assert (bvule pwr_cnt_{k} (_ bv{budget} {w})))").unwrap();
    }
}
