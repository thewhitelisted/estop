//! Statement, expression, helper, and function-block lowering to `ScanMachine`.

use std::collections::{HashMap, HashSet};

use rustpython_parser::ast::{self, BoolOp, CmpOp, Constant, Expr, Operator, Stmt};

use crate::frontend::decls::{
    ConstVal, FbLayout, ParsedProgram, StateField, coerce_const_to_type, eval_const_expr,
};
use crate::frontend::{FrontendError, LineIndex};
use crate::ir::{
    BinOp, NodeId, ObligationKind, ScanMachine, ScanMachineBuilder, Span, StateId, Type, Val,
};

const MAX_UNROLL_ITERS: usize = 64;

#[derive(Debug, Clone, Copy)]
enum LoweredVal {
    UntypedInt(i128, Span),
    Node(NodeId),
}

struct Lowerer<'a> {
    prog: &'a ParsedProgram,
    lines: &'a LineIndex,
    b: ScanMachineBuilder,
    /// Current SSA values of `State` slots.
    cur_state: Vec<NodeId>,
    /// Current SSA values of `Outputs` ports.
    cur_outputs: Vec<NodeId>,
    /// Current local variables in active function scope.
    locals: HashMap<String, NodeId>,
    /// Locals assigned on only some branches (for crisp definite-assignment diagnostics).
    maybe_unassigned: HashSet<String>,
    /// Currently active `for` loop index variables (immutable).
    loop_vars: HashSet<String>,
    /// Whether we are currently inside a pure helper (no access to `inp`/`st`/`out`/`dt_ms`).
    in_helper: bool,
    /// Active helper call stack for cycle detection.
    call_stack: Vec<String>,
    /// Per-function early-return guard (`true` once a return has executed on this path).
    returned: NodeId,
    /// Accumulated return value for pure helpers.
    return_val: Option<NodeId>,
    /// Expected return type for current helper (`None` for `scan`).
    expected_ret_ty: Option<Type>,
}

pub(crate) fn lower_program(
    prog: &ParsedProgram,
    mut builder: ScanMachineBuilder,
    lines: &LineIndex,
) -> Result<ScanMachine, FrontendError> {
    let cur_state: Vec<NodeId> = (0..builder.state.len())
        .map(|i| builder.state(StateId(i as u32)))
        .collect();
    let cur_outputs: Vec<NodeId> = (0..builder.outputs.len())
        .map(|i| builder.output_prev(crate::ir::OutputId(i as u32)))
        .collect();
    let false_node = builder.bool_const(false);
    let true_node = builder.bool_const(true);

    let mut lowerer = Lowerer {
        prog,
        lines,
        b: builder,
        cur_state,
        cur_outputs,
        locals: HashMap::new(),
        maybe_unassigned: HashSet::new(),
        loop_vars: HashSet::new(),
        in_helper: false,
        call_stack: Vec::new(),
        returned: false_node,
        return_val: None,
        expected_ret_ty: None,
    };

    lowerer.lower_block(&prog.scan.body, true_node)?;

    Ok(lowerer.b.build(lowerer.cur_state, lowerer.cur_outputs))
}

impl<'a> Lowerer<'a> {
    fn effective_guard(&mut self, block_guard: NodeId) -> NodeId {
        let not_ret = self.b.not(self.returned);
        self.b.and(block_guard, not_ret)
    }

    /// Lower a block of statements; returns `true` iff every path through the block definitely returned.
    fn lower_block(&mut self, stmts: &[Stmt], block_guard: NodeId) -> Result<bool, FrontendError> {
        let mut def_returned = false;
        for stmt in stmts {
            if def_returned {
                // Unreachable code after unconditional return; still validate syntax/determinism
                // by lowering under `false` guard.
                let f = self.b.bool_const(false);
                self.lower_stmt(stmt, f)?;
                continue;
            }
            let eff_guard = self.effective_guard(block_guard);
            if self.lower_stmt(stmt, eff_guard)? {
                def_returned = true;
            }
        }
        Ok(def_returned)
    }

    fn lower_stmt(&mut self, stmt: &Stmt, guard: NodeId) -> Result<bool, FrontendError> {
        match stmt {
            Stmt::Pass(_) => Ok(false),
            Stmt::Expr(expr_stmt) => {
                // Allow docstring literals or standalone FB `.step(...)` calls.
                if matches!(
                    expr_stmt.value.as_ref(),
                    Expr::Constant(c) if matches!(c.value, Constant::Str(_))
                ) {
                    return Ok(false);
                }
                let _ = self.lower_expr(&expr_stmt.value, guard, None)?;
                Ok(false)
            }
            Stmt::Assign(assign) => {
                if assign.targets.len() != 1 {
                    return Err(FrontendError::new(
                        "rejected for determinism: chained assignments (`a = b = ...`) are not supported",
                        Some(self.lines.span(assign)),
                    ));
                }
                self.lower_assign_target(&assign.targets[0], &assign.value, guard, None)?;
                Ok(false)
            }
            Stmt::AnnAssign(ann) => {
                let target_ty = self.parse_type_expr(&ann.annotation)?;
                let Some(val_expr) = ann.value.as_deref() else {
                    return Err(FrontendError::new(
                        "annotated variable declaration must have an initializer",
                        Some(self.lines.span(ann)),
                    ));
                };
                self.lower_assign_target(&ann.target, val_expr, guard, Some(target_ty))?;
                Ok(false)
            }
            Stmt::AugAssign(aug) => {
                self.lower_aug_assign(aug, guard)?;
                Ok(false)
            }
            Stmt::If(if_stmt) => self.lower_if(if_stmt, guard),
            Stmt::For(for_stmt) => self.lower_for(for_stmt, guard),
            Stmt::Return(ret) => {
                if self.in_helper {
                    let expected = self.expected_ret_ty.unwrap();
                    let Some(val_expr) = ret.value.as_deref() else {
                        return Err(FrontendError::new(
                            "helper function `return` must return a value",
                            Some(self.lines.span(ret)),
                        ));
                    };
                    let val = self.lower_expr_typed(val_expr, guard, expected)?;
                    self.return_val = Some(match self.return_val {
                        None => val,
                        Some(prev) => self.b.ite(guard, val, prev),
                    });
                } else if ret.value.is_some() {
                    return Err(FrontendError::new(
                        "`scan()` must return `None` (use bare `return`)",
                        Some(self.lines.span(ret)),
                    ));
                }
                self.returned = self.b.or(self.returned, guard);
                Ok(true)
            }
            Stmt::Assert(assert_stmt) => {
                let cond = self.lower_bool_expr(&assert_stmt.test, guard)?;
                let msg = match assert_stmt.msg.as_deref() {
                    Some(Expr::Constant(c)) => match &c.value {
                        Constant::Str(s) => s.clone(),
                        _ => "inline assertion failed".to_string(),
                    },
                    _ => "inline assertion failed".to_string(),
                };
                let span = self.lines.span(assert_stmt);
                let name = format!("assert_L{}", span.line);
                self.b.add_obligation(
                    ObligationKind::InlineAssert,
                    name,
                    guard,
                    cond,
                    Some(span),
                    msg,
                );
                Ok(false)
            }
            Stmt::While(w) => Err(FrontendError::new(
                "rejected for determinism: `while` loops are forbidden (use bounded `for i in range(N)`)",
                Some(self.lines.span(w)),
            )),
            Stmt::Break(b) => Err(FrontendError::new(
                "rejected for determinism: `break` is not supported in v1",
                Some(self.lines.span(b)),
            )),
            Stmt::Continue(c) => Err(FrontendError::new(
                "rejected for determinism: `continue` is not supported in v1",
                Some(self.lines.span(c)),
            )),
            Stmt::Try(t) => Err(FrontendError::new(
                "rejected for determinism: `try`/`except` is forbidden",
                Some(self.lines.span(t)),
            )),
            Stmt::Raise(r) => Err(FrontendError::new(
                "rejected for determinism: `raise` is forbidden",
                Some(self.lines.span(r)),
            )),
            _ => Err(FrontendError::new(
                "rejected for determinism: unsupported statement",
                Some(self.lines.span(stmt)),
            )),
        }
    }

    fn lower_assign_target(
        &mut self,
        target: &Expr,
        val_expr: &Expr,
        guard: NodeId,
        annotated_ty: Option<Type>,
    ) -> Result<(), FrontendError> {
        let span = self.lines.span(target);
        match target {
            Expr::Name(n) => {
                let name = n.id.as_str();
                if !self.in_helper {
                    if name == self.prog.scan.dt_param {
                        return Err(FrontendError::new(
                            format!("cannot reassign scan parameter `{name}`"),
                            Some(span),
                        ));
                    }
                    if name == self.prog.scan.inp_param
                        || name == self.prog.scan.st_param
                        || name == self.prog.scan.out_param
                    {
                        return Err(FrontendError::new(
                            format!("cannot rebind scan parameter `{name}`"),
                            Some(span),
                        ));
                    }
                }
                if self.loop_vars.contains(name) {
                    return Err(FrontendError::new(
                        format!("cannot mutate `for` loop index variable `{name}`"),
                        Some(span),
                    ));
                }
                let expected =
                    annotated_ty.or_else(|| self.locals.get(name).map(|&id| self.b.node_type(id)));
                let val = match expected {
                    Some(ty) => self.lower_expr_typed(val_expr, guard, ty)?,
                    None => self.lower_expr_materialized(val_expr, guard, None)?,
                };
                if let Some(&prev) = self.locals.get(name) {
                    if self.b.node_type(prev) != self.b.node_type(val) {
                        return Err(FrontendError::new(
                            format!(
                                "cannot change type of local `{name}` from {:?} to {:?}",
                                self.b.node_type(prev),
                                self.b.node_type(val)
                            ),
                            Some(span),
                        ));
                    }
                    let merged = self.b.ite(guard, val, prev);
                    self.locals.insert(name.to_string(), merged);
                } else {
                    self.locals.insert(name.to_string(), val);
                }
                self.maybe_unassigned.remove(name);
                Ok(())
            }
            Expr::Attribute(attr) => {
                if self.in_helper {
                    return Err(FrontendError::new(
                        "pure helper functions cannot mutate attributes or state",
                        Some(span),
                    ));
                }
                let Expr::Name(base) = attr.value.as_ref() else {
                    return Err(FrontendError::new(
                        "rejected for determinism: nested attribute assignment is not supported",
                        Some(span),
                    ));
                };
                let base_name = base.id.as_str();
                let field = attr.attr.as_str();
                if base_name == self.prog.scan.inp_param {
                    Err(FrontendError::new(
                        format!("cannot write to read-only input `{base_name}.{field}`"),
                        Some(span),
                    ))
                } else if base_name == self.prog.scan.out_param {
                    let &oid = self.prog.output_fields.get(field).ok_or_else(|| {
                        FrontendError::new(
                            format!("unknown output field `Outputs.{field}`"),
                            Some(span),
                        )
                    })?;
                    let ty = self.b.outputs[oid.0 as usize].ty;
                    if let Some(ann_ty) = annotated_ty
                        && ann_ty != ty
                    {
                        return Err(FrontendError::new(
                            format!(
                                "annotation type {ann_ty:?} does not match `Outputs.{field}` ({ty:?})"
                            ),
                            Some(span),
                        ));
                    }
                    let val = self.lower_expr_typed(val_expr, guard, ty)?;
                    let prev = self.cur_outputs[oid.0 as usize];
                    self.cur_outputs[oid.0 as usize] = self.b.ite(guard, val, prev);
                    Ok(())
                } else if base_name == self.prog.scan.st_param {
                    let sf = self.prog.state_fields.get(field).ok_or_else(|| {
                        FrontendError::new(
                            format!("unknown state field `State.{field}`"),
                            Some(span),
                        )
                    })?;
                    let StateField::Scalar(sid) = sf else {
                        return Err(FrontendError::new(
                            format!(
                                "cannot assign directly to function block `State.{field}` (use `.step(...)`)"
                            ),
                            Some(span),
                        ));
                    };
                    let ty = self.b.state[sid.0 as usize].ty;
                    if let Some(ann_ty) = annotated_ty
                        && ann_ty != ty
                    {
                        return Err(FrontendError::new(
                            format!(
                                "annotation type {ann_ty:?} does not match `State.{field}` ({ty:?})"
                            ),
                            Some(span),
                        ));
                    }
                    let val = self.lower_expr_typed(val_expr, guard, ty)?;
                    let prev = self.cur_state[sid.0 as usize];
                    self.cur_state[sid.0 as usize] = self.b.ite(guard, val, prev);
                    Ok(())
                } else {
                    Err(FrontendError::new(
                        format!("cannot assign to attribute on `{base_name}`"),
                        Some(span),
                    ))
                }
            }
            _ => Err(FrontendError::new(
                "rejected for determinism: unsupported assignment target",
                Some(span),
            )),
        }
    }

    fn lower_aug_assign(
        &mut self,
        aug: &ast::StmtAugAssign,
        guard: NodeId,
    ) -> Result<(), FrontendError> {
        let span = self.lines.span(aug);
        match aug.op {
            Operator::Add | Operator::Sub | Operator::Mult => {}
            _ => {
                return Err(FrontendError::new(
                    "rejected for determinism: only `+=`, `-=`, `*=` augmented assignments are supported",
                    Some(span),
                ));
            }
        }

        // Explicitly reject forbidden targets before reading them so diagnostics are crystal clear.
        match aug.target.as_ref() {
            Expr::Name(n) => {
                let name = n.id.as_str();
                if !self.in_helper && name == self.prog.scan.dt_param {
                    return Err(FrontendError::new(
                        format!("cannot mutate scan parameter `{name}` with augmented assignment"),
                        Some(span),
                    ));
                }
                if self.loop_vars.contains(name) {
                    return Err(FrontendError::new(
                        format!(
                            "cannot mutate `for` loop index variable `{name}` with augmented assignment"
                        ),
                        Some(span),
                    ));
                }
            }
            Expr::Attribute(attr) => {
                if let Expr::Name(base) = attr.value.as_ref()
                    && !self.in_helper
                    && base.id.as_str() == self.prog.scan.inp_param
                {
                    return Err(FrontendError::new(
                        format!("cannot mutate read-only input `{}.{}`", base.id, attr.attr),
                        Some(span),
                    ));
                }
            }
            _ => {
                return Err(FrontendError::new(
                    "unsupported augmented assignment target",
                    Some(span),
                ));
            }
        }

        let cur = self.lower_expr_materialized(&aug.target, guard, None)?;
        let ty = self.b.node_type(cur);
        if !ty.is_int() {
            return Err(FrontendError::new(
                format!("augmented assignment requires integer target, got {ty:?}"),
                Some(span),
            ));
        }
        let rhs = self.lower_expr_typed(&aug.value, guard, ty)?;
        let res = match aug.op {
            Operator::Add => self.b.checked_add(guard, cur, rhs, Some(span)),
            Operator::Sub => self.b.checked_sub(guard, cur, rhs, Some(span)),
            Operator::Mult => self.b.checked_mul(guard, cur, rhs, Some(span)),
            _ => unreachable!(),
        };

        // Write back
        match aug.target.as_ref() {
            Expr::Name(n) => {
                let prev = self.locals[n.id.as_str()];
                let merged = self.b.ite(guard, res, prev);
                self.locals.insert(n.id.to_string(), merged);
            }
            Expr::Attribute(attr) => {
                let Expr::Name(base) = attr.value.as_ref() else {
                    unreachable!()
                };
                let field = attr.attr.as_str();
                if base.id.as_str() == self.prog.scan.out_param {
                    let oid = self.prog.output_fields[field];
                    let prev = self.cur_outputs[oid.0 as usize];
                    self.cur_outputs[oid.0 as usize] = self.b.ite(guard, res, prev);
                } else if base.id.as_str() == self.prog.scan.st_param {
                    let StateField::Scalar(sid) = self.prog.state_fields[field] else {
                        unreachable!()
                    };
                    let prev = self.cur_state[sid.0 as usize];
                    self.cur_state[sid.0 as usize] = self.b.ite(guard, res, prev);
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn lower_if(&mut self, if_stmt: &ast::StmtIf, guard: NodeId) -> Result<bool, FrontendError> {
        let cond = self.lower_bool_expr(&if_stmt.test, guard)?;
        let then_guard = self.b.and(guard, cond);
        let not_cond = self.b.not(cond);
        let else_guard = self.b.and(guard, not_cond);

        let before_state = self.cur_state.clone();
        let before_outputs = self.cur_outputs.clone();
        let before_locals = self.locals.clone();
        let before_maybe = self.maybe_unassigned.clone();
        let before_returned = self.returned;
        let before_ret_val = self.return_val;

        // Lower `then` branch
        let then_def_ret = self.lower_block(&if_stmt.body, then_guard)?;
        let then_state = self.cur_state.clone();
        let then_outputs = self.cur_outputs.clone();
        let then_locals = self.locals.clone();
        let then_maybe = self.maybe_unassigned.clone();
        let then_returned = self.returned;
        let then_ret_val = self.return_val;

        // Restore pre-`if` state and lower `else` branch
        self.cur_state = before_state;
        self.cur_outputs = before_outputs;
        self.locals = before_locals.clone();
        self.maybe_unassigned = before_maybe;
        self.returned = before_returned;
        self.return_val = before_ret_val;

        let else_def_ret = self.lower_block(&if_stmt.orelse, else_guard)?;
        let else_state = self.cur_state.clone();
        let else_outputs = self.cur_outputs.clone();
        let else_locals = self.locals.clone();
        let else_maybe = self.maybe_unassigned.clone();
        let else_returned = self.returned;
        let else_ret_val = self.return_val;

        // Merge state & outputs
        for i in 0..self.cur_state.len() {
            self.cur_state[i] = self.b.ite(cond, then_state[i], else_state[i]);
        }
        for i in 0..self.cur_outputs.len() {
            self.cur_outputs[i] = self.b.ite(cond, then_outputs[i], else_outputs[i]);
        }
        self.returned = self.b.ite(cond, then_returned, else_returned);
        self.return_val = match (then_ret_val, else_ret_val) {
            (Some(t), Some(e)) => Some(self.b.ite(cond, t, e)),
            (Some(t), None) => Some(t),
            (None, Some(e)) => Some(e),
            (None, None) => None,
        };

        // Merge locals with strict definite assignment
        let mut merged_locals = HashMap::new();
        let mut merged_maybe: HashSet<String> = then_maybe.union(&else_maybe).cloned().collect();

        if then_def_ret && !else_def_ret {
            merged_locals = else_locals;
        } else if !then_def_ret && else_def_ret {
            merged_locals = then_locals;
        } else if !then_def_ret && !else_def_ret {
            let all_keys: HashSet<&String> = then_locals.keys().chain(else_locals.keys()).collect();
            for k in all_keys {
                match (then_locals.get(k), else_locals.get(k)) {
                    (Some(&tv), Some(&ev)) => {
                        if self.b.node_type(tv) != self.b.node_type(ev) {
                            return Err(FrontendError::new(
                                format!(
                                    "local `{k}` assigned incompatible types across branches: {:?} vs {:?}",
                                    self.b.node_type(tv),
                                    self.b.node_type(ev)
                                ),
                                Some(self.lines.span(if_stmt)),
                            ));
                        }
                        merged_locals.insert(k.clone(), self.b.ite(cond, tv, ev));
                        merged_maybe.remove(k);
                    }
                    (Some(_), None) | (None, Some(_)) => {
                        // Assigned in only one branch => not definitely assigned!
                        merged_maybe.insert(k.clone());
                    }
                    (None, None) => unreachable!(),
                }
            }
        }

        self.locals = merged_locals;
        self.maybe_unassigned = merged_maybe;
        Ok(then_def_ret && else_def_ret)
    }

    fn lower_for(&mut self, for_stmt: &ast::StmtFor, guard: NodeId) -> Result<bool, FrontendError> {
        let span = self.lines.span(for_stmt);
        if !for_stmt.orelse.is_empty() {
            return Err(FrontendError::new(
                "rejected for determinism: `for/else` is not supported",
                Some(span),
            ));
        }
        let Expr::Name(target_name) = for_stmt.target.as_ref() else {
            return Err(FrontendError::new(
                "rejected for determinism: `for` target must be a simple identifier",
                Some(self.lines.span(for_stmt.target.as_ref())),
            ));
        };
        let var_name = target_name.id.to_string();
        if self.loop_vars.contains(&var_name) {
            return Err(FrontendError::new(
                format!("nested `for` loop cannot reuse loop variable `{var_name}`"),
                Some(span),
            ));
        }
        if !self.in_helper
            && (var_name == self.prog.scan.dt_param
                || var_name == self.prog.scan.inp_param
                || var_name == self.prog.scan.st_param
                || var_name == self.prog.scan.out_param)
        {
            return Err(FrontendError::new(
                format!("`for` loop variable cannot shadow scan parameter `{var_name}`"),
                Some(span),
            ));
        }

        let Expr::Call(call) = for_stmt.iter.as_ref() else {
            return Err(FrontendError::new(
                "rejected for determinism: `for` must iterate over constant-bound `range(...)`",
                Some(self.lines.span(for_stmt.iter.as_ref())),
            ));
        };
        if !matches!(call.func.as_ref(), Expr::Name(n) if n.id.as_str() == "range")
            || !call.keywords.is_empty()
            || call.args.is_empty()
            || call.args.len() > 3
        {
            return Err(FrontendError::new(
                "rejected for determinism: `for` must use `range(stop)`, `range(start, stop)`, or `range(start, stop, step)`",
                Some(self.lines.span(call)),
            ));
        }

        let mut range_args = Vec::with_capacity(call.args.len());
        for a in &call.args {
            let cv = eval_const_expr(
                a,
                &self.prog.consts,
                &self.prog.enum_by_name,
                &self.prog.enum_variants,
                self.lines,
            )?;
            let val = coerce_const_to_type(cv, Type::I32, self.lines.span(a))?;
            let Val::I32(iv) = val else { unreachable!() };
            range_args.push(iv as i64);
        }

        let (start, stop, step) = match range_args.as_slice() {
            [stop] => (0, *stop, 1),
            [start, stop] => (*start, *stop, 1),
            [start, stop, step] => (*start, *stop, *step),
            _ => unreachable!(),
        };
        if step == 0 {
            return Err(FrontendError::new(
                "`range(...)` step argument must not be 0",
                Some(self.lines.span(call)),
            ));
        }

        let mut iters = Vec::new();
        let mut cur = start;
        while (step > 0 && cur < stop) || (step < 0 && cur > stop) {
            if iters.len() >= MAX_UNROLL_ITERS {
                return Err(FrontendError::new(
                    format!(
                        "rejected for determinism: `range(...)` exceeds max unroll limit of {MAX_UNROLL_ITERS} iterations"
                    ),
                    Some(self.lines.span(call)),
                ));
            }
            iters.push(cur as i32);
            cur += step;
        }

        let saved_local = self.locals.get(&var_name).copied();
        self.loop_vars.insert(var_name.clone());
        let mut any_def_ret = false;
        for idx_val in iters {
            let idx_node = self.b.i32_const(idx_val);
            self.locals.insert(var_name.clone(), idx_node);
            if self.lower_block(&for_stmt.body, guard)? {
                any_def_ret = true;
            }
        }
        self.loop_vars.remove(&var_name);
        match saved_local {
            Some(prev) => {
                self.locals.insert(var_name, prev);
            }
            None => {
                self.locals.remove(&var_name);
            }
        }
        Ok(any_def_ret)
    }

    fn lower_bool_expr(&mut self, expr: &Expr, guard: NodeId) -> Result<NodeId, FrontendError> {
        let span = self.lines.span(expr);
        let node = self.lower_expr_materialized(expr, guard, Some(Type::Bool))?;
        if self.b.node_type(node) != Type::Bool {
            return Err(FrontendError::new(
                format!(
                    "rejected for determinism: implicit truthiness is forbidden (expected `bool`, got {:?}; use explicit comparison like `!= 0`)",
                    self.b.node_type(node)
                ),
                Some(span),
            ));
        }
        Ok(node)
    }

    fn lower_expr_typed(
        &mut self,
        expr: &Expr,
        guard: NodeId,
        expected: Type,
    ) -> Result<NodeId, FrontendError> {
        let span = self.lines.span(expr);
        let lv = self.lower_expr(expr, guard, Some(expected))?;
        self.materialize_as(lv, expected, span)
    }

    fn lower_expr_materialized(
        &mut self,
        expr: &Expr,
        guard: NodeId,
        hint: Option<Type>,
    ) -> Result<NodeId, FrontendError> {
        let span = self.lines.span(expr);
        let lv = self.lower_expr(expr, guard, hint)?;
        match lv {
            LoweredVal::Node(n) => Ok(n),
            LoweredVal::UntypedInt(v, s) => {
                let target = hint.filter(|t| t.is_int()).unwrap_or(Type::I32);
                self.materialize_int_literal(v, target, s)
            }
        }
        .map_err(|mut e| {
            if e.span.is_none() {
                e.span = Some(span);
            }
            e
        })
    }

    fn materialize_as(
        &mut self,
        lv: LoweredVal,
        expected: Type,
        span: Span,
    ) -> Result<NodeId, FrontendError> {
        match lv {
            LoweredVal::UntypedInt(v, s) => {
                if !expected.is_int() {
                    return Err(FrontendError::new(
                        format!("type error: integer literal cannot be used as {expected:?}"),
                        Some(s),
                    ));
                }
                self.materialize_int_literal(v, expected, s)
            }
            LoweredVal::Node(n) => {
                let got = self.b.node_type(n);
                if got != expected {
                    return Err(FrontendError::new(
                        format!(
                            "type error: expected {expected:?}, got {got:?} (implicit conversions are forbidden)"
                        ),
                        Some(span),
                    ));
                }
                Ok(n)
            }
        }
    }

    fn materialize_int_literal(
        &mut self,
        v: i128,
        ty: Type,
        span: Span,
    ) -> Result<NodeId, FrontendError> {
        let (min, max) = ty.int_bounds().ok_or_else(|| {
            FrontendError::new(format!("expected integer type, got {ty:?}"), Some(span))
        })?;
        if v < min as i128 || v > max as i128 {
            return Err(FrontendError::new(
                format!("integer literal {v} out of range [{min}, {max}] for {ty:?}"),
                Some(span),
            ));
        }
        Ok(self.b.konst(Val::from_i64_wrapping(ty, v as i64)))
    }

    fn unify_pair(
        &mut self,
        lhs: LoweredVal,
        rhs: LoweredVal,
        hint: Option<Type>,
        span: Span,
    ) -> Result<(NodeId, NodeId), FrontendError> {
        match (lhs, rhs) {
            (LoweredVal::Node(l), LoweredVal::Node(r)) => {
                let lt = self.b.node_type(l);
                let rt = self.b.node_type(r);
                if lt != rt {
                    return Err(FrontendError::new(
                        format!(
                            "type error: mixed operand types {lt:?} and {rt:?} (explicit cast required)"
                        ),
                        Some(span),
                    ));
                }
                Ok((l, r))
            }
            (LoweredVal::Node(l), LoweredVal::UntypedInt(rv, rs)) => {
                let lt = self.b.node_type(l);
                if !lt.is_int() {
                    return Err(FrontendError::new(
                        format!("type error: cannot combine {lt:?} with integer literal"),
                        Some(span),
                    ));
                }
                let r = self.materialize_int_literal(rv, lt, rs)?;
                Ok((l, r))
            }
            (LoweredVal::UntypedInt(lv, ls), LoweredVal::Node(r)) => {
                let rt = self.b.node_type(r);
                if !rt.is_int() {
                    return Err(FrontendError::new(
                        format!("type error: cannot combine integer literal with {rt:?}"),
                        Some(span),
                    ));
                }
                let l = self.materialize_int_literal(lv, rt, ls)?;
                Ok((l, r))
            }
            (LoweredVal::UntypedInt(lv, ls), LoweredVal::UntypedInt(rv, rs)) => {
                let ty = hint.filter(|t| t.is_int()).unwrap_or(Type::I32);
                let l = self.materialize_int_literal(lv, ty, ls)?;
                let r = self.materialize_int_literal(rv, ty, rs)?;
                Ok((l, r))
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        guard: NodeId,
        hint: Option<Type>,
    ) -> Result<LoweredVal, FrontendError> {
        let span = self.lines.span(expr);
        match expr {
            Expr::Constant(c) => match &c.value {
                Constant::Bool(b) => Ok(LoweredVal::Node(self.b.bool_const(*b))),
                Constant::Int(bi) => {
                    let s = bi.to_string();
                    let v = s.parse::<i128>().map_err(|_| {
                        FrontendError::new(
                            format!("integer literal `{s}` out of supported range"),
                            Some(span),
                        )
                    })?;
                    Ok(LoweredVal::UntypedInt(v, span))
                }
                Constant::Float(_) => Err(FrontendError::new(
                    "rejected for determinism: `float` literals are forbidden",
                    Some(span),
                )),
                Constant::Str(_) => Err(FrontendError::new(
                    "rejected for determinism: `str` values are forbidden",
                    Some(span),
                )),
                _ => Err(FrontendError::new(
                    "rejected for determinism: unsupported literal",
                    Some(span),
                )),
            },
            Expr::Name(n) => {
                let name = n.id.as_str();
                if let Some(&lid) = self.locals.get(name) {
                    return Ok(LoweredVal::Node(lid));
                }
                if self.maybe_unassigned.contains(name) {
                    return Err(FrontendError::new(
                        format!(
                            "local variable `{name}` is not definitely assigned on all branches"
                        ),
                        Some(span),
                    ));
                }
                if !self.in_helper && name == self.prog.scan.dt_param {
                    return Ok(LoweredVal::Node(self.b.dt()));
                }
                if let Some(cv) = self.prog.consts.get(name) {
                    return match cv {
                        ConstVal::Bool(b) => Ok(LoweredVal::Node(self.b.bool_const(*b))),
                        ConstVal::UntypedInt(v) => Ok(LoweredVal::UntypedInt(*v, span)),
                        ConstVal::Typed(val) => Ok(LoweredVal::Node(self.b.konst(*val))),
                    };
                }
                Err(FrontendError::new(
                    format!("undefined variable `{name}`"),
                    Some(span),
                ))
            }
            Expr::Attribute(attr) => self.lower_attribute(attr, span),
            Expr::UnaryOp(u) => self.lower_unary(u, guard, hint, span),
            Expr::BinOp(bin) => self.lower_binop(bin, guard, hint, span),
            Expr::BoolOp(bo) => {
                let mut cur_guard = guard;
                let mut acc = match bo.op {
                    BoolOp::And => self.b.bool_const(true),
                    BoolOp::Or => self.b.bool_const(false),
                };
                for val_expr in &bo.values {
                    let v = self.lower_bool_expr(val_expr, cur_guard)?;
                    match bo.op {
                        BoolOp::And => {
                            acc = self.b.and(acc, v);
                            cur_guard = self.b.and(cur_guard, v);
                        }
                        BoolOp::Or => {
                            acc = self.b.or(acc, v);
                            let not_v = self.b.not(v);
                            cur_guard = self.b.and(cur_guard, not_v);
                        }
                    }
                }
                Ok(LoweredVal::Node(acc))
            }
            Expr::Compare(cmp) => self.lower_compare(cmp, guard, span),
            Expr::IfExp(ifexp) => {
                let cond = self.lower_bool_expr(&ifexp.test, guard)?;
                let then_guard = self.b.and(guard, cond);
                let not_cond = self.b.not(cond);
                let else_guard = self.b.and(guard, not_cond);

                let then_lv = self.lower_expr(&ifexp.body, then_guard, hint)?;
                let else_lv = self.lower_expr(&ifexp.orelse, else_guard, hint)?;
                let (t_node, e_node) = self.unify_pair(then_lv, else_lv, hint, span)?;
                Ok(LoweredVal::Node(self.b.ite(cond, t_node, e_node)))
            }
            Expr::Call(call) => self.lower_call(call, guard, span),
            Expr::List(_) | Expr::Tuple(_) | Expr::Dict(_) | Expr::Set(_) => {
                Err(FrontendError::new(
                    "rejected for determinism: heap container literals (`list`, `tuple`, `dict`, `set`) are forbidden",
                    Some(span),
                ))
            }
            Expr::ListComp(_) | Expr::SetComp(_) | Expr::DictComp(_) | Expr::GeneratorExp(_) => {
                Err(FrontendError::new(
                    "rejected for determinism: comprehensions and generators are forbidden",
                    Some(span),
                ))
            }
            Expr::Lambda(_) => Err(FrontendError::new(
                "rejected for determinism: `lambda` expressions are forbidden inside scan logic",
                Some(span),
            )),
            _ => Err(FrontendError::new(
                "rejected for determinism: unsupported expression",
                Some(span),
            )),
        }
    }

    fn lower_attribute(
        &mut self,
        attr: &ast::ExprAttribute,
        span: Span,
    ) -> Result<LoweredVal, FrontendError> {
        // Case 1: Enum.VARIANT
        if let Expr::Name(base) = attr.value.as_ref() {
            if let Some(&eid) = self.prog.enum_by_name.get(base.id.as_str()) {
                if let Some(&idx) = self.prog.enum_variants.get(&(eid, attr.attr.to_string())) {
                    return Ok(LoweredVal::Node(self.b.konst(Val::Enum(eid, idx))));
                }
                return Err(FrontendError::new(
                    format!("unknown Enum variant `{}.{}`", base.id, attr.attr),
                    Some(span),
                ));
            }
            if !self.in_helper {
                let bname = base.id.as_str();
                let fname = attr.attr.as_str();
                if bname == self.prog.scan.inp_param {
                    let &iid = self.prog.input_fields.get(fname).ok_or_else(|| {
                        FrontendError::new(
                            format!("unknown input field `Inputs.{fname}`"),
                            Some(span),
                        )
                    })?;
                    return Ok(LoweredVal::Node(self.b.input(iid)));
                }
                if bname == self.prog.scan.out_param {
                    let &oid = self.prog.output_fields.get(fname).ok_or_else(|| {
                        FrontendError::new(
                            format!("unknown output field `Outputs.{fname}`"),
                            Some(span),
                        )
                    })?;
                    return Ok(LoweredVal::Node(self.cur_outputs[oid.0 as usize]));
                }
                if bname == self.prog.scan.st_param {
                    let sf = self.prog.state_fields.get(fname).ok_or_else(|| {
                        FrontendError::new(
                            format!("unknown state field `State.{fname}`"),
                            Some(span),
                        )
                    })?;
                    return match sf {
                        StateField::Scalar(sid) => {
                            Ok(LoweredVal::Node(self.cur_state[sid.0 as usize]))
                        }
                        StateField::Fb(_) => Err(FrontendError::new(
                            format!(
                                "function block `State.{fname}` cannot be used as a scalar value (access `.q`, `.et`, or call `.step(...)`)"
                            ),
                            Some(span),
                        )),
                    };
                }
            }
        }

        // Case 2: st.<fb>.q or st.<fb>.et
        if !self.in_helper
            && let Expr::Attribute(inner) = attr.value.as_ref()
            && let Expr::Name(base) = inner.value.as_ref()
            && base.id.as_str() == self.prog.scan.st_param
        {
            let fb_name = inner.attr.as_str();
            let prop = attr.attr.as_str();
            if let Some(StateField::Fb(layout)) = self.prog.state_fields.get(fb_name) {
                return match (layout, prop) {
                    (
                        FbLayout::Ton { q, .. }
                        | FbLayout::Tof { q, .. }
                        | FbLayout::Tp { q, .. }
                        | FbLayout::Sr { q }
                        | FbLayout::Rs { q }
                        | FbLayout::RTrig { q, .. }
                        | FbLayout::FTrig { q, .. },
                        "q",
                    ) => Ok(LoweredVal::Node(self.cur_state[q.0 as usize])),
                    (
                        FbLayout::Ton { et, .. }
                        | FbLayout::Tof { et, .. }
                        | FbLayout::Tp { et, .. },
                        "et",
                    ) => Ok(LoweredVal::Node(self.cur_state[et.0 as usize])),
                    _ => Err(FrontendError::new(
                        format!(
                            "unsupported property `.{prop}` on function block `State.{fb_name}`"
                        ),
                        Some(span),
                    )),
                };
            }
        }

        Err(FrontendError::new(
            "rejected for determinism: unsupported attribute access",
            Some(span),
        ))
    }

    fn lower_unary(
        &mut self,
        u: &ast::ExprUnaryOp,
        guard: NodeId,
        hint: Option<Type>,
        span: Span,
    ) -> Result<LoweredVal, FrontendError> {
        match u.op {
            ast::UnaryOp::Not => {
                let b = self.lower_bool_expr(&u.operand, guard)?;
                Ok(LoweredVal::Node(self.b.not(b)))
            }
            ast::UnaryOp::USub => {
                let inner = self.lower_expr(&u.operand, guard, hint)?;
                match inner {
                    LoweredVal::UntypedInt(v, s) => Ok(LoweredVal::UntypedInt(-v, s)),
                    LoweredVal::Node(n) => {
                        let ty = self.b.node_type(n);
                        if ty.is_unsigned() {
                            return Err(FrontendError::new(
                                format!("rejected: unary `-` is forbidden on unsigned type {ty:?}"),
                                Some(span),
                            ));
                        }
                        if !ty.is_signed() {
                            return Err(FrontendError::new(
                                format!("unary `-` requires signed integer, got {ty:?}"),
                                Some(span),
                            ));
                        }
                        Ok(LoweredVal::Node(self.b.checked_neg(guard, n, Some(span))))
                    }
                }
            }
            ast::UnaryOp::UAdd => {
                let inner = self.lower_expr(&u.operand, guard, hint)?;
                if let LoweredVal::Node(n) = inner
                    && !self.b.node_type(n).is_int()
                {
                    return Err(FrontendError::new(
                        format!("unary `+` requires integer, got {:?}", self.b.node_type(n)),
                        Some(span),
                    ));
                }
                Ok(inner)
            }
            ast::UnaryOp::Invert => Err(FrontendError::new(
                "rejected for determinism: bitwise `~` is not supported in v1",
                Some(span),
            )),
        }
    }

    fn lower_binop(
        &mut self,
        bin: &ast::ExprBinOp,
        guard: NodeId,
        hint: Option<Type>,
        span: Span,
    ) -> Result<LoweredVal, FrontendError> {
        match bin.op {
            Operator::Div => {
                return Err(FrontendError::new(
                    "rejected for determinism: float division `/` is forbidden (use integer floor division `//`)",
                    Some(span),
                ));
            }
            Operator::Pow => {
                return Err(FrontendError::new(
                    "rejected for determinism: exponentiation `**` is not supported in v1",
                    Some(span),
                ));
            }
            Operator::LShift | Operator::RShift => {
                return Err(FrontendError::new(
                    "rejected for determinism: bit-shift operators (`<<`, `>>`) are not supported in v1",
                    Some(span),
                ));
            }
            Operator::BitAnd | Operator::BitOr | Operator::BitXor => {
                return Err(FrontendError::new(
                    "rejected for determinism: bitwise operators (`&`, `|`, `^`) are not supported in v1",
                    Some(span),
                ));
            }
            Operator::Add | Operator::Sub | Operator::Mult | Operator::FloorDiv | Operator::Mod => {
            }
            _ => {
                return Err(FrontendError::new(
                    "rejected for determinism: unsupported binary operator",
                    Some(span),
                ));
            }
        }

        let lv = self.lower_expr(&bin.left, guard, hint)?;
        let rv = self.lower_expr(&bin.right, guard, hint)?;
        let (l, r) = self.unify_pair(lv, rv, hint, span)?;
        let ty = self.b.node_type(l);
        if !ty.is_int() {
            return Err(FrontendError::new(
                format!(
                    "arithmetic operator requires integer operands, got {ty:?} (`bool`-as-`int` is forbidden)"
                ),
                Some(span),
            ));
        }

        let res = match bin.op {
            Operator::Add => self.b.checked_add(guard, l, r, Some(span)),
            Operator::Sub => self.b.checked_sub(guard, l, r, Some(span)),
            Operator::Mult => self.b.checked_mul(guard, l, r, Some(span)),
            Operator::FloorDiv => self.b.checked_floor_div(guard, l, r, Some(span)),
            Operator::Mod => self.b.checked_floor_mod(guard, l, r, Some(span)),
            _ => unreachable!(),
        };
        Ok(LoweredVal::Node(res))
    }

    fn lower_compare(
        &mut self,
        cmp: &ast::ExprCompare,
        guard: NodeId,
        span: Span,
    ) -> Result<LoweredVal, FrontendError> {
        let mut cur_guard = guard;
        let mut left_lv = self.lower_expr(&cmp.left, cur_guard, None)?;
        let mut acc = self.b.bool_const(true);

        for (op, right_expr) in cmp.ops.iter().zip(cmp.comparators.iter()) {
            let right_lv = self.lower_expr(right_expr, cur_guard, None)?;
            let (l, r) = self.unify_pair(left_lv, right_lv, None, span)?;
            let ty = self.b.node_type(l);

            let cmp_node = match op {
                CmpOp::Eq => self.b.binary(BinOp::Eq, l, r),
                CmpOp::NotEq => self.b.binary(BinOp::Ne, l, r),
                CmpOp::Lt | CmpOp::LtE | CmpOp::Gt | CmpOp::GtE => {
                    if !ty.is_int() {
                        return Err(FrontendError::new(
                            format!("ordering comparison requires integer operands, got {ty:?}"),
                            Some(span),
                        ));
                    }
                    let bop = match op {
                        CmpOp::Lt => BinOp::Lt,
                        CmpOp::LtE => BinOp::Le,
                        CmpOp::Gt => BinOp::Gt,
                        CmpOp::GtE => BinOp::Ge,
                        _ => unreachable!(),
                    };
                    self.b.binary(bop, l, r)
                }
                CmpOp::Is | CmpOp::IsNot => {
                    return Err(FrontendError::new(
                        "rejected for determinism: `is`/`is not` is not supported (use `==`/`!=`)",
                        Some(span),
                    ));
                }
                CmpOp::In | CmpOp::NotIn => {
                    return Err(FrontendError::new(
                        "rejected for determinism: `in`/`not in` is not supported",
                        Some(span),
                    ));
                }
            };

            acc = self.b.and(acc, cmp_node);
            cur_guard = self.b.and(cur_guard, cmp_node);
            // Reuse already-evaluated `r` (middle operand evaluated exactly once!).
            left_lv = LoweredVal::Node(r);
        }

        Ok(LoweredVal::Node(acc))
    }

    fn lower_call(
        &mut self,
        call: &ast::ExprCall,
        guard: NodeId,
        span: Span,
    ) -> Result<LoweredVal, FrontendError> {
        if !call.keywords.is_empty() {
            return Err(FrontendError::new(
                "keyword arguments in calls are not supported inside scan/helper bodies",
                Some(span),
            ));
        }

        // Case 1: Method call `st.<fb>.step(...)`
        if let Expr::Attribute(attr) = call.func.as_ref() {
            if attr.attr.as_str() == "step"
                && !self.in_helper
                && let Expr::Attribute(inner) = attr.value.as_ref()
                && let Expr::Name(base) = inner.value.as_ref()
                && base.id.as_str() == self.prog.scan.st_param
            {
                let fb_name = inner.attr.as_str();
                let layout = match self.prog.state_fields.get(fb_name) {
                    Some(StateField::Fb(l)) => l.clone(),
                    _ => {
                        return Err(FrontendError::new(
                            format!("`State.{fb_name}` is not a built-in function block"),
                            Some(span),
                        ));
                    }
                };
                let q = self.lower_fb_step(fb_name, &layout, &call.args, guard, span)?;
                return Ok(LoweredVal::Node(q));
            }
            return Err(FrontendError::new(
                "rejected for determinism: only built-in FB `st.<fb>.step(...)` method calls are supported",
                Some(span),
            ));
        }

        // Case 2: Explicit integer cast `i16(x)`, `u16(x)`, `i32(x)`, `u32(x)`
        if let Expr::Name(n) = call.func.as_ref() {
            let cast_ty = match n.id.as_str() {
                "i16" => Some(Type::I16),
                "u16" => Some(Type::U16),
                "i32" => Some(Type::I32),
                "u32" => Some(Type::U32),
                _ => None,
            };
            if let Some(target) = cast_ty {
                if call.args.len() != 1 {
                    return Err(FrontendError::new(
                        format!("cast `{}(...)` expects exactly 1 argument", n.id),
                        Some(span),
                    ));
                }
                let lv = self.lower_expr(&call.args[0], guard, Some(target))?;
                return match lv {
                    LoweredVal::UntypedInt(v, s) => Ok(LoweredVal::Node(
                        self.materialize_int_literal(v, target, s)?,
                    )),
                    LoweredVal::Node(arg) => {
                        if !self.b.node_type(arg).is_int() {
                            return Err(FrontendError::new(
                                format!(
                                    "cannot cast {:?} to {target:?} (`bool`-as-`int` is forbidden)",
                                    self.b.node_type(arg)
                                ),
                                Some(span),
                            ));
                        }
                        Ok(LoweredVal::Node(self.b.checked_cast(
                            guard,
                            arg,
                            target,
                            Some(span),
                        )))
                    }
                };
            }

            // Case 3: Pure helper function call
            if let Some(helper) = self.prog.helpers.get(n.id.as_str()) {
                if self.call_stack.iter().any(|c| c == &helper.name) {
                    return Err(FrontendError::new(
                        format!(
                            "rejected for determinism: recursion detected in helper `{}`",
                            helper.name
                        ),
                        Some(span),
                    ));
                }
                if call.args.len() != helper.params.len() {
                    return Err(FrontendError::new(
                        format!(
                            "helper `{}` expects {} arguments, got {}",
                            helper.name,
                            helper.params.len(),
                            call.args.len()
                        ),
                        Some(span),
                    ));
                }

                let mut arg_nodes = Vec::with_capacity(call.args.len());
                for (arg_expr, (_, pty)) in call.args.iter().zip(helper.params.iter()) {
                    arg_nodes.push(self.lower_expr_typed(arg_expr, guard, *pty)?);
                }

                // Save outer scope (scoped early `return`!)
                let saved_locals = std::mem::take(&mut self.locals);
                let saved_maybe = std::mem::take(&mut self.maybe_unassigned);
                let saved_loops = std::mem::take(&mut self.loop_vars);
                let saved_in_helper = self.in_helper;
                let saved_returned = self.returned;
                let saved_return_val = self.return_val;
                let saved_expected_ret = self.expected_ret_ty;

                self.in_helper = true;
                self.returned = self.b.bool_const(false);
                self.return_val = None;
                self.expected_ret_ty = Some(helper.ret_ty);
                for ((pname, _), node) in helper.params.iter().zip(arg_nodes) {
                    self.locals.insert(pname.clone(), node);
                }
                self.call_stack.push(helper.name.clone());

                let def_ret = self.lower_block(&helper.body, guard)?;
                let ret_val = self.return_val;

                self.call_stack.pop();
                self.locals = saved_locals;
                self.maybe_unassigned = saved_maybe;
                self.loop_vars = saved_loops;
                self.in_helper = saved_in_helper;
                self.returned = saved_returned;
                self.return_val = saved_return_val;
                self.expected_ret_ty = saved_expected_ret;

                if !def_ret {
                    return Err(FrontendError::new(
                        format!(
                            "helper `{}` does not return a value on all paths",
                            helper.name
                        ),
                        Some(helper.span),
                    ));
                }
                let rv = ret_val.ok_or_else(|| {
                    FrontendError::new(
                        format!("helper `{}` produced no return value", helper.name),
                        Some(helper.span),
                    )
                })?;
                return Ok(LoweredVal::Node(rv));
            }
        }

        Err(FrontendError::new(
            "rejected for determinism: unsupported function call",
            Some(span),
        ))
    }

    fn lower_fb_step(
        &mut self,
        fb_name: &str,
        layout: &FbLayout,
        args: &[Expr],
        guard: NodeId,
        span: Span,
    ) -> Result<NodeId, FrontendError> {
        let zero = self.b.i32_const(0);
        let false_n = self.b.bool_const(false);
        let true_n = self.b.bool_const(true);

        match *layout {
            FbLayout::Ton {
                pt_ms,
                et,
                q,
                was_in,
            } => {
                self.check_timer_args(fb_name, args, span)?;
                let inp = self.lower_bool_expr(&args[0], guard)?;
                let dt = self.b.dt();
                let pt = self.b.i32_const(pt_ms);

                let cur_et = self.cur_state[et.0 as usize];
                let cur_q = self.cur_state[q.0 as usize];
                let cur_was_in = self.cur_state[was_in.0 as usize];

                // sat_min(cur_et + dt, pt) = ite(dt >= pt - cur_et, pt, cur_et + dt)
                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let next_et_held = self.b.ite(sat, pt, sum);
                let q_held = self.b.binary(BinOp::Ge, next_et_held, pt);
                let q_rise = self.b.bool_const(pt_ms == 0);

                // If IN && was_in => held; elif IN => rising edge; else => reset
                let et_in = self.b.ite(cur_was_in, next_et_held, zero);
                let q_in = self.b.ite(cur_was_in, q_held, q_rise);

                let new_et = self.b.ite(inp, et_in, zero);
                let new_q = self.b.ite(inp, q_in, false_n);
                let new_was_in = inp;

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[was_in.0 as usize] = self.b.ite(guard, new_was_in, cur_was_in);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::Tof {
                pt_ms,
                et,
                q,
                armed,
                was_in,
            } => {
                self.check_timer_args(fb_name, args, span)?;
                let inp = self.lower_bool_expr(&args[0], guard)?;
                let dt = self.b.dt();
                let pt = self.b.i32_const(pt_ms);
                let pt_gt_0 = self.b.bool_const(pt_ms > 0);

                let cur_et = self.cur_state[et.0 as usize];
                let cur_q = self.cur_state[q.0 as usize];
                let cur_armed = self.cur_state[armed.0 as usize];
                let cur_was_in = self.cur_state[was_in.0 as usize];

                // Armed off-delay branch
                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let et_run = self.b.ite(sat, pt, sum);
                let still = self.b.binary(BinOp::Lt, et_run, pt);

                // !IN && !was_in: if armed -> run; else -> q=False, et=cur_et, armed=False
                let et_not_was = self.b.ite(cur_armed, et_run, cur_et);
                let q_not_was = self.b.ite(cur_armed, still, false_n);
                let armed_not_was = self.b.ite(cur_armed, still, false_n);

                // !IN: if was_in (falling edge) -> et=0, q=(pt>0), armed=(pt>0); else -> not_was
                let et_off = self.b.ite(cur_was_in, zero, et_not_was);
                let q_off = self.b.ite(cur_was_in, pt_gt_0, q_not_was);
                let armed_off = self.b.ite(cur_was_in, pt_gt_0, armed_not_was);

                // IN: q=True, et=0, armed=True, was_in=True
                let new_et = self.b.ite(inp, zero, et_off);
                let new_q = self.b.ite(inp, true_n, q_off);
                let new_armed = self.b.ite(inp, true_n, armed_off);
                let new_was_in = inp;

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[armed.0 as usize] = self.b.ite(guard, new_armed, cur_armed);
                self.cur_state[was_in.0 as usize] = self.b.ite(guard, new_was_in, cur_was_in);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::Tp {
                pt_ms,
                et,
                q,
                active,
                prev_in,
            } => {
                self.check_timer_args(fb_name, args, span)?;
                let inp = self.lower_bool_expr(&args[0], guard)?;
                let dt = self.b.dt();
                let pt = self.b.i32_const(pt_ms);
                let pt_gt_0 = self.b.bool_const(pt_ms > 0);

                let cur_et = self.cur_state[et.0 as usize];
                let cur_q = self.cur_state[q.0 as usize];
                let cur_active = self.cur_state[active.0 as usize];
                let cur_prev_in = self.cur_state[prev_in.0 as usize];

                let not_prev = self.b.not(cur_prev_in);
                let rising = self.b.and(inp, not_prev);
                let not_active = self.b.not(cur_active);
                let trigger = self.b.and(not_active, rising);

                // Active branch
                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let et_act = self.b.ite(sat, pt, sum);
                let expired = self.b.binary(BinOp::Ge, et_act, pt);
                let q_act = self.b.not(expired);
                let active_act = q_act;

                // Idle (!active && !trigger) branch
                let et_idle = self.b.ite(inp, cur_et, zero);

                // Combine active vs idle
                let et_no_trig = self.b.ite(cur_active, et_act, et_idle);
                let q_no_trig = self.b.ite(cur_active, q_act, false_n);
                let active_no_trig = self.b.ite(cur_active, active_act, false_n);

                // Combine trigger vs non-trigger
                let new_et = self.b.ite(trigger, zero, et_no_trig);
                let new_q = self.b.ite(trigger, pt_gt_0, q_no_trig);
                let new_active = self.b.ite(trigger, pt_gt_0, active_no_trig);

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[active.0 as usize] = self.b.ite(guard, new_active, cur_active);
                self.cur_state[prev_in.0 as usize] = self.b.ite(guard, inp, cur_prev_in);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::Sr { q } => {
                if args.len() != 2 {
                    return Err(FrontendError::new(
                        format!("`State.{fb_name}.step(s1, r)` expects 2 arguments"),
                        Some(span),
                    ));
                }
                let s1 = self.lower_bool_expr(&args[0], guard)?;
                let r = self.lower_bool_expr(&args[1], guard)?;
                let cur_q = self.cur_state[q.0 as usize];
                let not_r = self.b.not(r);
                let hold = self.b.and(cur_q, not_r);
                let new_q = self.b.or(s1, hold);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::Rs { q } => {
                if args.len() != 2 {
                    return Err(FrontendError::new(
                        format!("`State.{fb_name}.step(s, r1)` expects 2 arguments"),
                        Some(span),
                    ));
                }
                let s = self.lower_bool_expr(&args[0], guard)?;
                let r1 = self.lower_bool_expr(&args[1], guard)?;
                let cur_q = self.cur_state[q.0 as usize];
                let not_r1 = self.b.not(r1);
                let set_or_hold = self.b.or(s, cur_q);
                let new_q = self.b.and(not_r1, set_or_hold);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::RTrig { q, prev } => {
                if args.len() != 1 {
                    return Err(FrontendError::new(
                        format!("`State.{fb_name}.step(clk)` expects 1 argument"),
                        Some(span),
                    ));
                }
                let clk = self.lower_bool_expr(&args[0], guard)?;
                let cur_q = self.cur_state[q.0 as usize];
                let cur_prev = self.cur_state[prev.0 as usize];
                let not_prev = self.b.not(cur_prev);
                let new_q = self.b.and(clk, not_prev);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[prev.0 as usize] = self.b.ite(guard, clk, cur_prev);
                Ok(self.cur_state[q.0 as usize])
            }
            FbLayout::FTrig { q, prev } => {
                if args.len() != 1 {
                    return Err(FrontendError::new(
                        format!("`State.{fb_name}.step(clk)` expects 1 argument"),
                        Some(span),
                    ));
                }
                let clk = self.lower_bool_expr(&args[0], guard)?;
                let cur_q = self.cur_state[q.0 as usize];
                let cur_prev = self.cur_state[prev.0 as usize];
                let not_clk = self.b.not(clk);
                let new_q = self.b.and(not_clk, cur_prev);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[prev.0 as usize] = self.b.ite(guard, clk, cur_prev);
                Ok(self.cur_state[q.0 as usize])
            }
        }
    }

    fn check_timer_args(
        &self,
        fb_name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<(), FrontendError> {
        if args.len() != 2 {
            return Err(FrontendError::new(
                format!("timer `State.{fb_name}.step(inp, dt_ms)` expects 2 arguments"),
                Some(span),
            ));
        }
        let is_dt_param =
            matches!(&args[1], Expr::Name(n) if n.id.as_str() == self.prog.scan.dt_param);
        if !is_dt_param {
            return Err(FrontendError::new(
                format!(
                    "timer `State.{fb_name}.step(inp, dt_ms)` requires the `{}` scan parameter directly as its second argument",
                    self.prog.scan.dt_param
                ),
                Some(self.lines.span(&args[1])),
            ));
        }
        Ok(())
    }

    fn parse_type_expr(&self, expr: &Expr) -> Result<Type, FrontendError> {
        let Expr::Name(n) = expr else {
            return Err(FrontendError::new(
                "unsupported local type annotation",
                Some(self.lines.span(expr)),
            ));
        };
        match n.id.as_str() {
            "bool" => Ok(Type::Bool),
            "int" | "i32" => Ok(Type::I32),
            "u32" => Ok(Type::U32),
            "i16" => Ok(Type::I16),
            "u16" => Ok(Type::U16),
            other => self
                .prog
                .enum_by_name
                .get(other)
                .copied()
                .map(Type::Enum)
                .ok_or_else(|| {
                    FrontendError::new(
                        format!("unknown type `{other}`"),
                        Some(self.lines.span(expr)),
                    )
                }),
        }
    }
}
