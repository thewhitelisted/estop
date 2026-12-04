//! External `spec.toml` parser, causal validator, and observer-isolated monitor compiler.

use std::collections::HashMap;
use std::fmt;

use rustpython_parser::Parse;
use rustpython_parser::ast::{self, BoolOp, CmpOp, Constant, Expr, Operator};
use serde::Deserialize;

use crate::ir::{
    BinOp, DomainBound, EnumId, InputId, NodeId, ObligationKind, OutputId, ScanMachine,
    ScanMachineBuilder, StateId, Type, UnaryOp, Val, eval_binary_total, eval_cast_total,
    eval_unary_total,
};

#[derive(Debug, Clone)]
pub struct SpecError {
    pub message: String,
}

impl SpecError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self {
            message: msg.into(),
        }
    }
}

impl fmt::Display for SpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "spec error: {}", self.message)
    }
}

impl std::error::Error for SpecError {}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FaultsConfig {
    pub dt_ms: Option<i32>,
    pub dt_range: Option<[i32; 2]>,
    pub max_power_cycles: Option<usize>,
    #[serde(default)]
    pub stuck_at: Vec<String>,
    #[serde(default)]
    pub bounce: Vec<String>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumeDecl {
    pub name: String,
    pub expr: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InvariantDecl {
    pub name: String,
    pub expr: String,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WithinDecl {
    pub name: String,
    pub trigger: String,
    pub response: String,
    pub max_scans: i64,
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecFile {
    #[serde(default)]
    pub faults: FaultsConfig,
    #[serde(default)]
    pub assume: Vec<AssumeDecl>,
    #[serde(default)]
    pub invariant: Vec<InvariantDecl>,
    #[serde(default)]
    pub within: Vec<WithinDecl>,
}

impl SpecFile {
    pub fn parse_toml(src: &str) -> Result<Self, SpecError> {
        let spec: SpecFile = toml::from_str(src).map_err(|e| SpecError::new(e.to_string()))?;
        if spec.faults.dt_ms.is_some() && spec.faults.dt_range.is_some() {
            return Err(SpecError::new(
                "[faults] cannot specify both `dt_ms` and `dt_range`",
            ));
        }
        if let Some(dt) = spec.faults.dt_ms
            && dt < 1
        {
            return Err(SpecError::new(format!(
                "[faults].dt_ms must be >= 1, got {dt}"
            )));
        }
        if let Some([lo, hi]) = spec.faults.dt_range
            && (lo < 1 || lo > hi)
        {
            return Err(SpecError::new(format!(
                "[faults].dt_range must satisfy 1 <= min <= max, got [{lo}, {hi}]"
            )));
        }
        for w in &spec.within {
            if w.max_scans < 0 || w.max_scans > (i32::MAX as i64 - 1) {
                return Err(SpecError::new(format!(
                    "[[within]] `{}`: max_scans must be in [0, {}], got {}",
                    w.name,
                    i32::MAX - 1,
                    w.max_scans
                )));
            }
        }
        Ok(spec)
    }

    /// Maximum `max_scans` across all `[[within]]` clauses, if any.
    pub fn max_within_scans(&self) -> Option<usize> {
        self.within.iter().map(|w| w.max_scans as usize).max()
    }
}

/// Attach `[[assume]]`, `[[invariant]]`, and `[[within]]` clauses from `spec` onto `machine`,
/// allocating observer-isolated shadow slots for `prev(...)` and `[[within]]`.
pub fn attach_spec(machine: ScanMachine, spec: &SpecFile) -> Result<ScanMachine, SpecError> {
    attach_internal(machine, spec, true)
}

/// Attach ONLY `[[assume]]` clauses from `spec` onto `machine` (for `estop equiv --spec`).
pub fn attach_assumes_only(
    machine: ScanMachine,
    spec: &SpecFile,
) -> Result<ScanMachine, SpecError> {
    attach_internal(machine, spec, false)
}

fn attach_internal(
    machine: ScanMachine,
    spec: &SpecFile,
    include_properties: bool,
) -> Result<ScanMachine, SpecError> {
    // Validate fault target names against machine inputs
    for name in spec.faults.stuck_at.iter().chain(spec.faults.bounce.iter()) {
        if !machine.inputs.iter().any(|p| &p.name == name) {
            return Err(SpecError::new(format!(
                "[faults] references unknown input port `{name}`"
            )));
        }
    }

    let (builder, next_state, next_outputs) = ScanMachineBuilder::from_machine(machine);
    let mut compiler = SpecCompiler::new(builder, next_state, next_outputs);

    // 1. Causal `[[assume]]` clauses (pre-scan observables only!)
    for a in &spec.assume {
        let cond = compiler.compile_bool(&a.expr, true, &format!("[[assume]] `{}`", a.name))?;
        compiler.b.add_assume(a.name.clone(), cond);
    }

    if include_properties {
        let true_n = compiler.b.bool_const(true);

        // 2. Post-scan `[[invariant]]` clauses
        for inv in &spec.invariant {
            let cond = compiler.compile_bool(
                &inv.expr,
                false,
                &format!("[[invariant]] `{}`", inv.name),
            )?;
            compiler.b.add_obligation(
                ObligationKind::SpecInvariant,
                inv.name.clone(),
                true_n,
                cond,
                None,
                format!("spec invariant `{}` violated", inv.name),
            );
        }

        // 3. Exact Lean-matched `[[within]]` 1-counter monitors (observer = true)
        for w in &spec.within {
            let ctx = format!("[[within]] `{}`", w.name);
            let trig = compiler.compile_bool(&w.trigger, false, &format!("{ctx}.trigger"))?;
            let resp = compiler.compile_bool(&w.response, false, &format!("{ctx}.response"))?;
            let max_s = w.max_scans as i32;

            // Allocate observer-isolated `pending` and `age` slots
            let pending_sid = compiler.b.add_state(
                format!("obs.within.{}.pending", w.name),
                Type::Bool,
                Val::Bool(false),
                false,
                true,
                vec![],
            );
            let age_sid = compiler.b.add_state(
                format!("obs.within.{}.age", w.name),
                Type::I32,
                Val::I32(0),
                false,
                true,
                vec![
                    DomainBound::IntRange {
                        min: 0,
                        max: max_s as i64,
                    },
                    DomainBound::ImpliesLt {
                        cond_state: pending_sid,
                        bound: max_s as i64,
                    },
                    DomainBound::ImpliesZero {
                        cond_state: pending_sid,
                    },
                ],
            );

            let cur_pending = compiler.b.state(pending_sid);
            let cur_age = compiler.b.state(age_sid);
            let zero = compiler.b.i32_const(0);
            let one = compiler.b.i32_const(1);
            let max_node = compiler.b.i32_const(max_s);

            // next_pending = !resp && (cur_pending || trig)
            let not_resp = compiler.b.not(resp);
            let pend_or_trig = compiler.b.or(cur_pending, trig);
            let next_pending = compiler.b.and(not_resp, pend_or_trig);

            // next_age = ite(resp, 0, ite(cur_pending, cur_age + 1, 0))
            let age_plus_1 = compiler.b.binary(BinOp::Add, cur_age, one);
            let age_if_not_resp = compiler.b.ite(cur_pending, age_plus_1, zero);
            let next_age = compiler.b.ite(resp, zero, age_if_not_resp);

            compiler.next_state.push(next_pending);
            compiler.next_state.push(next_age);

            // Violated uniformly iff next_pending && next_age >= max_scans
            let ge_max = compiler.b.binary(BinOp::Ge, next_age, max_node);
            let violated = compiler.b.and(next_pending, ge_max);
            let ok = compiler.b.not(violated);

            compiler.b.add_obligation(
                ObligationKind::WithinTimeout,
                w.name.clone(),
                true_n,
                ok,
                None,
                format!(
                    "within deadline `{}` violated (response not seen within {} scan(s))",
                    w.name, w.max_scans
                ),
            );
        }
    }

    Ok(compiler.b.build(compiler.next_state, compiler.next_outputs))
}

#[derive(Debug, Clone, Copy)]
enum SpecVal {
    UntypedInt(i128),
    Node(NodeId),
}

struct SpecCompiler {
    b: ScanMachineBuilder,
    next_state: Vec<NodeId>,
    next_outputs: Vec<NodeId>,
    input_by_name: HashMap<String, InputId>,
    output_by_name: HashMap<String, OutputId>,
    state_by_name: HashMap<String, StateId>,
    enum_by_name: HashMap<String, EnumId>,
    enum_variants: HashMap<(EnumId, String), u32>,
    /// Deduplicate observer shadow slots for `prev(...)` by `(next_val, init_val)`.
    prev_slots: HashMap<(NodeId, Val), StateId>,
}

impl SpecCompiler {
    fn new(b: ScanMachineBuilder, next_state: Vec<NodeId>, next_outputs: Vec<NodeId>) -> Self {
        let input_by_name = b
            .inputs
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone(), InputId(i as u32)))
            .collect();
        let output_by_name = b
            .outputs
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone(), OutputId(i as u32)))
            .collect();
        let state_by_name = b
            .state
            .iter()
            .enumerate()
            .map(|(i, s)| (s.name.clone(), StateId(i as u32)))
            .collect();
        let mut enum_by_name = HashMap::new();
        let mut enum_variants = HashMap::new();
        for (i, e) in b.enums.iter().enumerate() {
            let eid = EnumId(i as u32);
            enum_by_name.insert(e.name.clone(), eid);
            for (vi, vname) in e.variants.iter().enumerate() {
                enum_variants.insert((eid, vname.clone()), vi as u32);
            }
        }
        Self {
            b,
            next_state,
            next_outputs,
            input_by_name,
            output_by_name,
            state_by_name,
            enum_by_name,
            enum_variants,
            prev_slots: HashMap::new(),
        }
    }

    fn compile_bool(&mut self, src: &str, is_assume: bool, ctx: &str) -> Result<NodeId, SpecError> {
        let expr = ast::Expr::parse(src, ctx)
            .map_err(|e| SpecError::new(format!("{ctx}: syntax error in `{src}`: {}", e.error)))?;
        let sv = self.lower_expr(&expr, is_assume, false, None, ctx)?;
        let node = self.materialize(sv, Some(Type::Bool), ctx)?;
        if self.b.node_type(node) != Type::Bool {
            return Err(SpecError::new(format!(
                "{ctx}: expression `{src}` must evaluate to `bool`, got {:?}",
                self.b.node_type(node)
            )));
        }
        Ok(node)
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        is_assume: bool,
        in_prev: bool,
        hint: Option<Type>,
        ctx: &str,
    ) -> Result<SpecVal, SpecError> {
        match expr {
            Expr::Constant(c) => match &c.value {
                Constant::Bool(b) => Ok(SpecVal::Node(self.b.bool_const(*b))),
                Constant::Int(bi) => {
                    let v = bi.to_string().parse::<i128>().map_err(|_| {
                        SpecError::new(format!("{ctx}: integer literal out of range"))
                    })?;
                    Ok(SpecVal::UntypedInt(v))
                }
                _ => Err(SpecError::new(format!(
                    "{ctx}: unsupported literal in spec expression"
                ))),
            },
            Expr::Name(n) => match n.id.as_str() {
                "dt_ms" => Ok(SpecVal::Node(self.b.dt())),
                "scan_index" => {
                    if in_prev {
                        return Err(SpecError::new(format!(
                            "{ctx}: `scan_index` cannot be wrapped inside `prev(...)`"
                        )));
                    }
                    Ok(SpecVal::Node(self.b.scan_index()))
                }
                "power_cycled" => {
                    if in_prev {
                        return Err(SpecError::new(format!(
                            "{ctx}: `power_cycled` cannot be wrapped inside `prev(...)`"
                        )));
                    }
                    Ok(SpecVal::Node(self.b.power_cycled()))
                }
                other => Err(SpecError::new(format!(
                    "{ctx}: unknown identifier `{other}` (prefix ports with `inp.`, `out.`, or `st.`)"
                ))),
            },
            Expr::Attribute(attr) => self.lower_attr(attr, is_assume, in_prev, ctx),
            Expr::UnaryOp(u) => match u.op {
                ast::UnaryOp::Not => {
                    let v = self.lower_bool(&u.operand, is_assume, in_prev, ctx)?;
                    Ok(SpecVal::Node(self.b.not(v)))
                }
                ast::UnaryOp::USub => {
                    let inner = self.lower_expr(&u.operand, is_assume, in_prev, hint, ctx)?;
                    match inner {
                        SpecVal::UntypedInt(v) => Ok(SpecVal::UntypedInt(-v)),
                        SpecVal::Node(n) => {
                            if !self.b.node_type(n).is_signed() {
                                return Err(SpecError::new(format!(
                                    "{ctx}: unary `-` requires signed integer"
                                )));
                            }
                            Ok(SpecVal::Node(self.b.unary(UnaryOp::Neg, n)))
                        }
                    }
                }
                ast::UnaryOp::UAdd => self.lower_expr(&u.operand, is_assume, in_prev, hint, ctx),
                ast::UnaryOp::Invert => Err(SpecError::new(format!(
                    "{ctx}: bitwise `~` is not supported"
                ))),
            },
            Expr::BoolOp(bo) => {
                let mut acc = match bo.op {
                    BoolOp::And => self.b.bool_const(true),
                    BoolOp::Or => self.b.bool_const(false),
                };
                for e in &bo.values {
                    let v = self.lower_bool(e, is_assume, in_prev, ctx)?;
                    acc = match bo.op {
                        BoolOp::And => self.b.and(acc, v),
                        BoolOp::Or => self.b.or(acc, v),
                    };
                }
                Ok(SpecVal::Node(acc))
            }
            Expr::BinOp(bin) => {
                let bop = match bin.op {
                    Operator::Add => BinOp::Add,
                    Operator::Sub => BinOp::Sub,
                    Operator::Mult => BinOp::Mul,
                    Operator::FloorDiv => BinOp::FloorDiv,
                    Operator::Mod => BinOp::FloorMod,
                    _ => {
                        return Err(SpecError::new(format!(
                            "{ctx}: unsupported binary operator in spec expression"
                        )));
                    }
                };
                let lv = self.lower_expr(&bin.left, is_assume, in_prev, hint, ctx)?;
                let rv = self.lower_expr(&bin.right, is_assume, in_prev, hint, ctx)?;
                let (l, r) = self.unify_pair(lv, rv, hint, ctx)?;
                if !self.b.node_type(l).is_int() {
                    return Err(SpecError::new(format!(
                        "{ctx}: arithmetic operator requires integer operands"
                    )));
                }
                Ok(SpecVal::Node(self.b.binary(bop, l, r)))
            }
            Expr::Compare(cmp) => {
                let mut left_sv = self.lower_expr(&cmp.left, is_assume, in_prev, None, ctx)?;
                let mut acc = self.b.bool_const(true);
                for (op, right_expr) in cmp.ops.iter().zip(cmp.comparators.iter()) {
                    let right_sv = self.lower_expr(right_expr, is_assume, in_prev, None, ctx)?;
                    let (l, r) = self.unify_pair(left_sv, right_sv, None, ctx)?;
                    let ty = self.b.node_type(l);
                    let bop = match op {
                        CmpOp::Eq => BinOp::Eq,
                        CmpOp::NotEq => BinOp::Ne,
                        CmpOp::Lt | CmpOp::LtE | CmpOp::Gt | CmpOp::GtE => {
                            if !ty.is_int() {
                                return Err(SpecError::new(format!(
                                    "{ctx}: ordering comparison requires integer operands, got {ty:?}"
                                )));
                            }
                            match op {
                                CmpOp::Lt => BinOp::Lt,
                                CmpOp::LtE => BinOp::Le,
                                CmpOp::Gt => BinOp::Gt,
                                CmpOp::GtE => BinOp::Ge,
                                _ => unreachable!(),
                            }
                        }
                        CmpOp::Is | CmpOp::IsNot => {
                            return Err(SpecError::new(format!(
                                "{ctx}: `is`/`is not` is not supported (use `==`/`!=`)"
                            )));
                        }
                        _ => {
                            return Err(SpecError::new(format!(
                                "{ctx}: unsupported comparison operator"
                            )));
                        }
                    };
                    let c = self.b.binary(bop, l, r);
                    acc = self.b.and(acc, c);
                    left_sv = SpecVal::Node(r);
                }
                Ok(SpecVal::Node(acc))
            }
            Expr::IfExp(ifexp) => {
                let cond = self.lower_bool(&ifexp.test, is_assume, in_prev, ctx)?;
                let t = self.lower_expr(&ifexp.body, is_assume, in_prev, hint, ctx)?;
                let e = self.lower_expr(&ifexp.orelse, is_assume, in_prev, hint, ctx)?;
                let (tn, en) = self.unify_pair(t, e, hint, ctx)?;
                Ok(SpecVal::Node(self.b.ite(cond, tn, en)))
            }
            Expr::Call(call) => self.lower_call(call, is_assume, in_prev, ctx),
            _ => Err(SpecError::new(format!(
                "{ctx}: unsupported expression in spec"
            ))),
        }
    }

    fn lower_bool(
        &mut self,
        expr: &Expr,
        is_assume: bool,
        in_prev: bool,
        ctx: &str,
    ) -> Result<NodeId, SpecError> {
        let sv = self.lower_expr(expr, is_assume, in_prev, Some(Type::Bool), ctx)?;
        let n = self.materialize(sv, Some(Type::Bool), ctx)?;
        if self.b.node_type(n) != Type::Bool {
            return Err(SpecError::new(format!(
                "{ctx}: expected `bool`, got {:?} (implicit truthiness is forbidden)",
                self.b.node_type(n)
            )));
        }
        Ok(n)
    }

    fn lower_attr(
        &mut self,
        attr: &ast::ExprAttribute,
        is_assume: bool,
        in_prev: bool,
        ctx: &str,
    ) -> Result<SpecVal, SpecError> {
        // 1. Enum.VARIANT, inp.<port>, out.<port>, st.<field>
        if let Expr::Name(base) = attr.value.as_ref() {
            let bname = base.id.as_str();
            let fname = attr.attr.as_str();

            if let Some(&eid) = self.enum_by_name.get(bname) {
                let &idx = self
                    .enum_variants
                    .get(&(eid, fname.to_string()))
                    .ok_or_else(|| {
                        SpecError::new(format!("{ctx}: unknown Enum variant `{bname}.{fname}`"))
                    })?;
                return Ok(SpecVal::Node(self.b.konst(Val::Enum(eid, idx))));
            }

            match bname {
                "inp" => {
                    let &iid = self.input_by_name.get(fname).ok_or_else(|| {
                        SpecError::new(format!("{ctx}: unknown input port `inp.{fname}`"))
                    })?;
                    return Ok(SpecVal::Node(self.b.input(iid)));
                }
                "out" => {
                    if is_assume && !in_prev {
                        return Err(SpecError::new(format!(
                            "{ctx}: circular assumption rejected — `[[assume]]` cannot reference current-scan `out.{fname}` (use `prev(out.{fname})` for prior-scan feedback)"
                        )));
                    }
                    let &oid = self.output_by_name.get(fname).ok_or_else(|| {
                        SpecError::new(format!("{ctx}: unknown output port `out.{fname}`"))
                    })?;
                    // Post-scan value of output!
                    return Ok(SpecVal::Node(self.next_outputs[oid.0 as usize]));
                }
                "st" => {
                    if is_assume && !in_prev {
                        return Err(SpecError::new(format!(
                            "{ctx}: circular assumption rejected — `[[assume]]` cannot reference current-scan `st.{fname}` (use `prev(st.{fname})`)"
                        )));
                    }
                    let key = format!("st.{fname}");
                    let &sid = self.state_by_name.get(&key).ok_or_else(|| {
                        SpecError::new(format!("{ctx}: unknown state field `{key}`"))
                    })?;
                    // Post-scan value of state!
                    return Ok(SpecVal::Node(self.next_state[sid.0 as usize]));
                }
                _ => {}
            }
        }

        // 2. st.<fb>.q or st.<fb>.et
        if let Expr::Attribute(inner) = attr.value.as_ref()
            && let Expr::Name(base) = inner.value.as_ref()
            && base.id.as_str() == "st"
        {
            let key = format!("st.{}.{}", inner.attr, attr.attr);
            if is_assume && !in_prev {
                return Err(SpecError::new(format!(
                    "{ctx}: circular assumption rejected — `[[assume]]` cannot reference current-scan `{key}`"
                )));
            }
            let &sid = self
                .state_by_name
                .get(&key)
                .ok_or_else(|| SpecError::new(format!("{ctx}: unknown FB state field `{key}`")))?;
            return Ok(SpecVal::Node(self.next_state[sid.0 as usize]));
        }

        Err(SpecError::new(format!(
            "{ctx}: unsupported attribute access in spec"
        )))
    }

    fn lower_call(
        &mut self,
        call: &ast::ExprCall,
        is_assume: bool,
        in_prev: bool,
        ctx: &str,
    ) -> Result<SpecVal, SpecError> {
        if !call.keywords.is_empty() {
            return Err(SpecError::new(format!(
                "{ctx}: keyword arguments are not supported in spec helpers"
            )));
        }
        let Expr::Name(n) = call.func.as_ref() else {
            return Err(SpecError::new(format!(
                "{ctx}: unsupported call in spec expression"
            )));
        };
        match n.id.as_str() {
            "implies" => {
                if call.args.len() != 2 {
                    return Err(SpecError::new(format!(
                        "{ctx}: `implies(a, b)` expects 2 arguments"
                    )));
                }
                let a = self.lower_bool(&call.args[0], is_assume, in_prev, ctx)?;
                let b = self.lower_bool(&call.args[1], is_assume, in_prev, ctx)?;
                let not_a = self.b.not(a);
                Ok(SpecVal::Node(self.b.or(not_a, b)))
            }
            "prev" => {
                if in_prev {
                    return Err(SpecError::new(format!(
                        "{ctx}: nested `prev(prev(...))` is not supported in v1"
                    )));
                }
                if call.args.len() != 1 {
                    return Err(SpecError::new(format!(
                        "{ctx}: `prev(expr)` expects 1 argument"
                    )));
                }
                let prev_node = self.alloc_prev(&call.args[0], is_assume, ctx)?;
                Ok(SpecVal::Node(prev_node))
            }
            "rose" => {
                if in_prev {
                    return Err(SpecError::new(format!(
                        "{ctx}: `rose(...)` cannot be nested inside `prev(...)`"
                    )));
                }
                if call.args.len() != 1 {
                    return Err(SpecError::new(format!(
                        "{ctx}: `rose(x)` expects 1 argument"
                    )));
                }
                let cur = self.lower_bool(&call.args[0], is_assume, false, ctx)?;
                let prev = self.alloc_prev(&call.args[0], is_assume, ctx)?;
                if self.b.node_type(prev) != Type::Bool {
                    return Err(SpecError::new(format!(
                        "{ctx}: `rose(x)` requires a `bool` argument"
                    )));
                }
                let not_prev = self.b.not(prev);
                Ok(SpecVal::Node(self.b.and(cur, not_prev)))
            }
            "fell" => {
                if in_prev {
                    return Err(SpecError::new(format!(
                        "{ctx}: `fell(...)` cannot be nested inside `prev(...)`"
                    )));
                }
                if call.args.len() != 1 {
                    return Err(SpecError::new(format!(
                        "{ctx}: `fell(x)` expects 1 argument"
                    )));
                }
                let cur = self.lower_bool(&call.args[0], is_assume, false, ctx)?;
                let prev = self.alloc_prev(&call.args[0], is_assume, ctx)?;
                if self.b.node_type(prev) != Type::Bool {
                    return Err(SpecError::new(format!(
                        "{ctx}: `fell(x)` requires a `bool` argument"
                    )));
                }
                let not_cur = self.b.not(cur);
                Ok(SpecVal::Node(self.b.and(not_cur, prev)))
            }
            "i16" | "u16" | "i32" | "u32" => {
                if call.args.len() != 1 {
                    return Err(SpecError::new(format!(
                        "{ctx}: cast `{}(x)` expects 1 argument",
                        n.id
                    )));
                }
                let target = match n.id.as_str() {
                    "i16" => Type::I16,
                    "u16" => Type::U16,
                    "i32" => Type::I32,
                    "u32" => Type::U32,
                    _ => unreachable!(),
                };
                let sv = self.lower_expr(&call.args[0], is_assume, in_prev, Some(target), ctx)?;
                match sv {
                    SpecVal::UntypedInt(v) => {
                        Ok(SpecVal::Node(self.materialize_int(v, target, ctx)?))
                    }
                    SpecVal::Node(arg) => {
                        if !self.b.node_type(arg).is_int() {
                            return Err(SpecError::new(format!(
                                "{ctx}: cannot cast {:?} to {target:?}",
                                self.b.node_type(arg)
                            )));
                        }
                        Ok(SpecVal::Node(self.b.cast(arg, target)))
                    }
                }
            }
            other => Err(SpecError::new(format!(
                "{ctx}: unknown spec helper `{other}` (supported: implies, prev, rose, fell, i16, u16, i32, u32)"
            ))),
        }
    }

    /// Allocate (or reuse) a dedicated `observer = true` shadow slot for `prev(expr)`.
    /// Never aliases `OutputPrev` so `PowerCycle` never resets observer history.
    fn alloc_prev(
        &mut self,
        inner: &Expr,
        is_assume: bool,
        ctx: &str,
    ) -> Result<NodeId, SpecError> {
        let sv = self.lower_expr(inner, is_assume, true, None, ctx)?;
        let next_val = self.materialize(sv, None, ctx)?;
        let ty = self.b.node_type(next_val);
        let init_val = self.eval_expr_default(inner, ty, ctx)?;

        if let Some(&existing_sid) = self.prev_slots.get(&(next_val, init_val)) {
            return Ok(self.b.state(existing_sid));
        }

        let idx = self.prev_slots.len();
        let sid = self.b.add_state(
            format!("obs.prev_{idx}"),
            ty,
            init_val,
            false,
            true, // observer = true -> survives PowerCycle!
            vec![],
        );
        self.next_state.push(next_val);
        self.prev_slots.insert((next_val, init_val), sid);
        Ok(self.b.state(sid))
    }

    /// Evaluate a `prev(...)` inner expression on cold-start default values (used for scan 0).
    fn eval_expr_default(&self, expr: &Expr, expected: Type, ctx: &str) -> Result<Val, SpecError> {
        match expr {
            Expr::Constant(c) => match &c.value {
                Constant::Bool(b) => Ok(Val::Bool(*b)),
                Constant::Int(bi) => {
                    let v = bi
                        .to_string()
                        .parse::<i128>()
                        .map_err(|_| SpecError::new(format!("{ctx}: literal out of range")))?;
                    Ok(Val::from_i64_wrapping(expected, v as i64))
                }
                _ => Ok(expected.default_val()),
            },
            Expr::Name(n) if n.id.as_str() == "dt_ms" => Ok(Val::I32(10)),
            Expr::Attribute(attr) => {
                if let Expr::Name(base) = attr.value.as_ref() {
                    let bname = base.id.as_str();
                    let fname = attr.attr.as_str();
                    if let Some(&eid) = self.enum_by_name.get(bname)
                        && let Some(&idx) = self.enum_variants.get(&(eid, fname.to_string()))
                    {
                        return Ok(Val::Enum(eid, idx));
                    }
                    match bname {
                        "inp" => {
                            let iid = self.input_by_name[fname];
                            return Ok(self.b.inputs[iid.0 as usize].default);
                        }
                        "out" => {
                            let oid = self.output_by_name[fname];
                            return Ok(self.b.outputs[oid.0 as usize].default);
                        }
                        "st" => {
                            let sid = self.state_by_name[&format!("st.{fname}")];
                            return Ok(self.b.state[sid.0 as usize].init);
                        }
                        _ => {}
                    }
                }
                if let Expr::Attribute(inner) = attr.value.as_ref()
                    && let Expr::Name(base) = inner.value.as_ref()
                    && base.id.as_str() == "st"
                {
                    let sid = self.state_by_name[&format!("st.{}.{}", inner.attr, attr.attr)];
                    return Ok(self.b.state[sid.0 as usize].init);
                }
                Ok(expected.default_val())
            }
            Expr::UnaryOp(u) => {
                let v = self.eval_expr_default(&u.operand, expected, ctx)?;
                match u.op {
                    ast::UnaryOp::Not => Ok(eval_unary_total(UnaryOp::Not, v)),
                    ast::UnaryOp::USub => Ok(eval_unary_total(UnaryOp::Neg, v)),
                    _ => Ok(v),
                }
            }
            Expr::BoolOp(bo) => {
                let mut acc = matches!(bo.op, BoolOp::And);
                for e in &bo.values {
                    let v = self.eval_expr_default(e, Type::Bool, ctx)?.as_bool();
                    acc = match bo.op {
                        BoolOp::And => acc && v,
                        BoolOp::Or => acc || v,
                    };
                }
                Ok(Val::Bool(acc))
            }
            Expr::BinOp(bin) => {
                let l = self.eval_expr_default(&bin.left, expected, ctx)?;
                let r = self.eval_expr_default(&bin.right, expected, ctx)?;
                let bop = match bin.op {
                    Operator::Add => BinOp::Add,
                    Operator::Sub => BinOp::Sub,
                    Operator::Mult => BinOp::Mul,
                    Operator::FloorDiv => BinOp::FloorDiv,
                    Operator::Mod => BinOp::FloorMod,
                    _ => return Ok(expected.default_val()),
                };
                Ok(eval_binary_total(bop, l, r))
            }
            Expr::Compare(cmp) => {
                let mut l = self.eval_expr_default(&cmp.left, Type::I32, ctx)?;
                let mut acc = true;
                for (op, re) in cmp.ops.iter().zip(cmp.comparators.iter()) {
                    let r = self.eval_expr_default(re, l.ty(), ctx)?;
                    if l.ty() != r.ty() && l.ty().is_int() && r.ty().is_int() {
                        l = Val::from_i64_wrapping(r.ty(), l.as_i64());
                    }
                    let bop = match op {
                        CmpOp::Eq => BinOp::Eq,
                        CmpOp::NotEq => BinOp::Ne,
                        CmpOp::Lt => BinOp::Lt,
                        CmpOp::LtE => BinOp::Le,
                        CmpOp::Gt => BinOp::Gt,
                        CmpOp::GtE => BinOp::Ge,
                        _ => return Ok(Val::Bool(false)),
                    };
                    acc = acc && eval_binary_total(bop, l, r).as_bool();
                    l = r;
                }
                Ok(Val::Bool(acc))
            }
            Expr::IfExp(ifexp) => {
                let c = self
                    .eval_expr_default(&ifexp.test, Type::Bool, ctx)?
                    .as_bool();
                if c {
                    self.eval_expr_default(&ifexp.body, expected, ctx)
                } else {
                    self.eval_expr_default(&ifexp.orelse, expected, ctx)
                }
            }
            Expr::Call(call) => {
                if let Expr::Name(n) = call.func.as_ref() {
                    if n.id.as_str() == "implies" && call.args.len() == 2 {
                        let a = self
                            .eval_expr_default(&call.args[0], Type::Bool, ctx)?
                            .as_bool();
                        let b = self
                            .eval_expr_default(&call.args[1], Type::Bool, ctx)?
                            .as_bool();
                        return Ok(Val::Bool(!a || b));
                    }
                    let cast_ty = match n.id.as_str() {
                        "i16" => Some(Type::I16),
                        "u16" => Some(Type::U16),
                        "i32" => Some(Type::I32),
                        "u32" => Some(Type::U32),
                        _ => None,
                    };
                    if let Some(t) = cast_ty {
                        let v = self.eval_expr_default(&call.args[0], t, ctx)?;
                        return Ok(eval_cast_total(v, t));
                    }
                }
                Ok(expected.default_val())
            }
            _ => Ok(expected.default_val()),
        }
    }

    fn materialize(
        &mut self,
        sv: SpecVal,
        hint: Option<Type>,
        ctx: &str,
    ) -> Result<NodeId, SpecError> {
        match sv {
            SpecVal::Node(n) => Ok(n),
            SpecVal::UntypedInt(v) => {
                let ty = hint.filter(|t| t.is_int()).unwrap_or(Type::I32);
                self.materialize_int(v, ty, ctx)
            }
        }
    }

    fn materialize_int(&mut self, v: i128, ty: Type, ctx: &str) -> Result<NodeId, SpecError> {
        let (min, max) = ty
            .int_bounds()
            .ok_or_else(|| SpecError::new(format!("{ctx}: expected integer type, got {ty:?}")))?;
        if v < min as i128 || v > max as i128 {
            return Err(SpecError::new(format!(
                "{ctx}: integer literal {v} out of range [{min}, {max}] for {ty:?}"
            )));
        }
        Ok(self.b.konst(Val::from_i64_wrapping(ty, v as i64)))
    }

    fn unify_pair(
        &mut self,
        lhs: SpecVal,
        rhs: SpecVal,
        hint: Option<Type>,
        ctx: &str,
    ) -> Result<(NodeId, NodeId), SpecError> {
        match (lhs, rhs) {
            (SpecVal::Node(l), SpecVal::Node(r)) => {
                let lt = self.b.node_type(l);
                let rt = self.b.node_type(r);
                if lt != rt {
                    return Err(SpecError::new(format!(
                        "{ctx}: mixed operand types {lt:?} and {rt:?}"
                    )));
                }
                Ok((l, r))
            }
            (SpecVal::Node(l), SpecVal::UntypedInt(rv)) => {
                let lt = self.b.node_type(l);
                if !lt.is_int() {
                    return Err(SpecError::new(format!(
                        "{ctx}: cannot combine {lt:?} with integer literal"
                    )));
                }
                let r = self.materialize_int(rv, lt, ctx)?;
                Ok((l, r))
            }
            (SpecVal::UntypedInt(lv), SpecVal::Node(r)) => {
                let rt = self.b.node_type(r);
                if !rt.is_int() {
                    return Err(SpecError::new(format!(
                        "{ctx}: cannot combine integer literal with {rt:?}"
                    )));
                }
                let l = self.materialize_int(lv, rt, ctx)?;
                Ok((l, r))
            }
            (SpecVal::UntypedInt(lv), SpecVal::UntypedInt(rv)) => {
                let ty = hint.filter(|t| t.is_int()).unwrap_or(Type::I32);
                let l = self.materialize_int(lv, ty, ctx)?;
                let r = self.materialize_int(rv, ty, ctx)?;
                Ok((l, r))
            }
        }
    }
}
