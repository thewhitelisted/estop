//! Flat Guarded-SSA DAG IR (`ScanMachine`) and hash-consing builder.

use std::collections::HashMap;
use std::fmt;

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct NodeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct InputId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct OutputId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct StateId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EnumId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ObligationId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Span {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<String>,
    pub bit_width: u8,
}

impl EnumDecl {
    pub fn new(name: impl Into<String>, variants: Vec<String>) -> Self {
        let count = variants.len();
        let bit_width = if count <= 1 {
            1
        } else {
            ((count - 1).ilog2() as u8) + 1
        };
        Self {
            name: name.into(),
            variants,
            bit_width,
        }
    }

    pub fn variant_count(&self) -> u32 {
        self.variants.len() as u32
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Type {
    Bool,
    I16,
    U16,
    I32,
    U32,
    Enum(EnumId),
}

impl Type {
    pub fn is_int(self) -> bool {
        matches!(self, Type::I16 | Type::U16 | Type::I32 | Type::U32)
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Type::I16 | Type::I32)
    }

    pub fn is_unsigned(self) -> bool {
        matches!(self, Type::U16 | Type::U32)
    }

    pub fn bit_width(self, enums: &[EnumDecl]) -> u8 {
        match self {
            Type::Bool => 1,
            Type::I16 | Type::U16 => 16,
            Type::I32 | Type::U32 => 32,
            Type::Enum(id) => enums[id.0 as usize].bit_width,
        }
    }

    pub fn int_bounds(self) -> Option<(i64, i64)> {
        match self {
            Type::I16 => Some((i16::MIN as i64, i16::MAX as i64)),
            Type::U16 => Some((0, u16::MAX as i64)),
            Type::I32 => Some((i32::MIN as i64, i32::MAX as i64)),
            Type::U32 => Some((0, u32::MAX as i64)),
            Type::Bool | Type::Enum(_) => None,
        }
    }

    pub fn default_val(self) -> Val {
        match self {
            Type::Bool => Val::Bool(false),
            Type::I16 => Val::I16(0),
            Type::U16 => Val::U16(0),
            Type::I32 => Val::I32(0),
            Type::U32 => Val::U32(0),
            Type::Enum(id) => Val::Enum(id, 0),
        }
    }

    pub fn display_name(&self, enums: &[EnumDecl]) -> String {
        match self {
            Type::Bool => "bool".to_string(),
            Type::I16 => "i16".to_string(),
            Type::U16 => "u16".to_string(),
            Type::I32 => "i32".to_string(),
            Type::U32 => "u32".to_string(),
            Type::Enum(id) => enums[id.0 as usize].name.clone(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Val {
    Bool(bool),
    I16(i16),
    U16(u16),
    I32(i32),
    U32(u32),
    Enum(EnumId, u32),
}

impl Val {
    pub fn ty(self) -> Type {
        match self {
            Val::Bool(_) => Type::Bool,
            Val::I16(_) => Type::I16,
            Val::U16(_) => Type::U16,
            Val::I32(_) => Type::I32,
            Val::U32(_) => Type::U32,
            Val::Enum(id, _) => Type::Enum(id),
        }
    }

    pub fn as_bool(self) -> bool {
        match self {
            Val::Bool(b) => b,
            _ => panic!("expected Bool, got {self:?}"),
        }
    }

    pub fn as_i64(self) -> i64 {
        match self {
            Val::I16(v) => v as i64,
            Val::U16(v) => v as i64,
            Val::I32(v) => v as i64,
            Val::U32(v) => v as i64,
            _ => panic!("expected integer Val, got {self:?}"),
        }
    }

    pub fn from_i64_wrapping(ty: Type, v: i64) -> Val {
        match ty {
            Type::I16 => Val::I16(v as i16),
            Type::U16 => Val::U16(v as u16),
            Type::I32 => Val::I32(v as i32),
            Type::U32 => Val::U32(v as u32),
            _ => panic!("cannot construct integer Val for {ty:?}"),
        }
    }

    pub fn from_i64_checked(ty: Type, v: i64) -> Option<Val> {
        let (min, max) = ty.int_bounds()?;
        if v < min || v > max {
            None
        } else {
            Some(Self::from_i64_wrapping(ty, v))
        }
    }

    pub fn format_with_enums(self, enums: &[EnumDecl]) -> String {
        match self {
            Val::Bool(b) => if b { "1" } else { "0" }.to_string(),
            Val::I16(v) => v.to_string(),
            Val::U16(v) => v.to_string(),
            Val::I32(v) => v.to_string(),
            Val::U32(v) => v.to_string(),
            Val::Enum(id, idx) => enums
                .get(id.0 as usize)
                .and_then(|e| e.variants.get(idx as usize))
                .cloned()
                .unwrap_or_else(|| format!("?{idx}")),
        }
    }
}

impl fmt::Display for Val {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Val::Bool(b) => write!(f, "{b}"),
            Val::I16(v) => write!(f, "{v}"),
            Val::U16(v) => write!(f, "{v}"),
            Val::I32(v) => write!(f, "{v}"),
            Val::U32(v) => write!(f, "{v}"),
            Val::Enum(id, idx) => write!(f, "Enum({}::{})", id.0, idx),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PortDecl {
    pub name: String,
    pub ty: Type,
    pub default: Val,
}

/// Structural domain invariant on a state slot (used for symbolic bounds & k-induction `s_0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DomainBound {
    /// Inclusive integer range `min <= slot <= max` (e.g., timer `0 <= et <= pt`).
    IntRange { min: i64, max: i64 },
    /// If `cond_state` is `false`, this integer slot must equal `0` (e.g., `!pending => age == 0`).
    ImpliesZero { cond_state: StateId },
    /// If `cond_state` is `true`, this integer slot must be `< bound` (e.g., `pending => age < max_scans`).
    ImpliesLt { cond_state: StateId, bound: i64 },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StateSlot {
    pub name: String,
    pub ty: Type,
    pub init: Val,
    /// Preserved across `PowerCycle` faults (`Retain[T]`).
    pub retain: bool,
    /// External spec observer slot (`prev(...)`, `[[within]]`): never reset by `PowerCycle`.
    pub observer: bool,
    pub bounds: Vec<DomainBound>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    FloorDiv,
    FloorMod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    /// Returns `true` iff `lhs * rhs` does not overflow the operand integer type
    /// (evaluated via widened multiply in concrete eval and SMT `QF_BV`).
    MulNoOverflow,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Expr {
    Const(Val),
    Input(InputId),
    State(StateId),
    OutputPrev(OutputId),
    Dt,
    ScanIndex,
    PowerCycled,
    Unary {
        op: UnaryOp,
        arg: NodeId,
    },
    Binary {
        op: BinOp,
        lhs: NodeId,
        rhs: NodeId,
    },
    Cast {
        arg: NodeId,
        target: Type,
    },
    Ite {
        cond: NodeId,
        then_val: NodeId,
        else_val: NodeId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ObligationKind {
    Overflow,
    DivByZero,
    InlineAssert,
    SpecInvariant,
    WithinTimeout,
}

impl fmt::Display for ObligationKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ObligationKind::Overflow => write!(f, "Overflow"),
            ObligationKind::DivByZero => write!(f, "DivByZero"),
            ObligationKind::InlineAssert => write!(f, "InlineAssert"),
            ObligationKind::SpecInvariant => write!(f, "SpecInvariant"),
            ObligationKind::WithinTimeout => write!(f, "WithinTimeout"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Obligation {
    pub id: ObligationId,
    pub kind: ObligationKind,
    pub name: String,
    pub guard: NodeId,
    pub cond: NodeId,
    pub span: Option<Span>,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Assume {
    pub name: String,
    pub cond: NodeId,
}

/// Flat, acyclic, guarded-SSA single-scan transition machine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScanMachine {
    pub enums: Vec<EnumDecl>,
    pub inputs: Vec<PortDecl>,
    pub outputs: Vec<PortDecl>,
    pub state: Vec<StateSlot>,
    pub nodes: Vec<Expr>,
    pub node_types: Vec<Type>,
    pub next_state: Vec<NodeId>,
    pub next_outputs: Vec<NodeId>,
    pub assumes: Vec<Assume>,
    pub obligations: Vec<Obligation>,
}

impl ScanMachine {
    pub fn node_type(&self, id: NodeId) -> Type {
        self.node_types[id.0 as usize]
    }

    pub fn retained_count(&self) -> usize {
        self.state
            .iter()
            .filter(|s| s.retain && !s.observer)
            .count()
    }

    pub fn controller_state_count(&self) -> usize {
        self.state.iter().filter(|s| !s.observer).count()
    }
}

// ============================================================================
// Totalized arithmetic & cast semantics (shared by constant folding & evaluator)
// ============================================================================

/// Totalized unary op matching SMT bitvector semantics (no panics on dead branches).
#[inline]
pub fn eval_unary_total(op: UnaryOp, arg: Val) -> Val {
    match (op, arg) {
        (UnaryOp::Not, Val::Bool(b)) => Val::Bool(!b),
        (UnaryOp::Neg, Val::I16(v)) => Val::I16(v.wrapping_neg()),
        (UnaryOp::Neg, Val::I32(v)) => Val::I32(v.wrapping_neg()),
        _ => panic!("type mismatch in eval_unary_total: {op:?} on {arg:?}"),
    }
}

/// Exact Python signed floored division and modulo, totalized for `t == 0` and `(MIN, -1)`.
#[inline]
fn signed_floor_div_mod_i64(s: i64, t: i64, min_val: i64) -> (i64, i64) {
    if t == 0 {
        return (0, 0);
    }
    if s == min_val && t == -1 {
        // Matches SMT bvsdiv(MIN, -1) == MIN, bvsrem == 0, bvsmod == 0.
        return (min_val, 0);
    }
    let q = s / t;
    let r = s % t;
    if r != 0 && ((s < 0) != (t < 0)) {
        (q - 1, r + t)
    } else {
        (q, r)
    }
}

/// Totalized binary op matching SMT bitvector semantics (no panics on dead branches).
#[inline]
pub fn eval_binary_total(op: BinOp, lhs: Val, rhs: Val) -> Val {
    match op {
        BinOp::And => Val::Bool(lhs.as_bool() && rhs.as_bool()),
        BinOp::Or => Val::Bool(lhs.as_bool() || rhs.as_bool()),
        BinOp::Eq => Val::Bool(lhs == rhs),
        BinOp::Ne => Val::Bool(lhs != rhs),
        BinOp::Lt => Val::Bool(lhs.as_i64() < rhs.as_i64()),
        BinOp::Le => Val::Bool(lhs.as_i64() <= rhs.as_i64()),
        BinOp::Gt => Val::Bool(lhs.as_i64() > rhs.as_i64()),
        BinOp::Ge => Val::Bool(lhs.as_i64() >= rhs.as_i64()),
        BinOp::Add => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => Val::I16(a.wrapping_add(b)),
            (Val::U16(a), Val::U16(b)) => Val::U16(a.wrapping_add(b)),
            (Val::I32(a), Val::I32(b)) => Val::I32(a.wrapping_add(b)),
            (Val::U32(a), Val::U32(b)) => Val::U32(a.wrapping_add(b)),
            _ => panic!("type mismatch in Add: {lhs:?}, {rhs:?}"),
        },
        BinOp::Sub => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => Val::I16(a.wrapping_sub(b)),
            (Val::U16(a), Val::U16(b)) => Val::U16(a.wrapping_sub(b)),
            (Val::I32(a), Val::I32(b)) => Val::I32(a.wrapping_sub(b)),
            (Val::U32(a), Val::U32(b)) => Val::U32(a.wrapping_sub(b)),
            _ => panic!("type mismatch in Sub: {lhs:?}, {rhs:?}"),
        },
        BinOp::Mul => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => Val::I16(a.wrapping_mul(b)),
            (Val::U16(a), Val::U16(b)) => Val::U16(a.wrapping_mul(b)),
            (Val::I32(a), Val::I32(b)) => Val::I32(a.wrapping_mul(b)),
            (Val::U32(a), Val::U32(b)) => Val::U32(a.wrapping_mul(b)),
            _ => panic!("type mismatch in Mul: {lhs:?}, {rhs:?}"),
        },
        BinOp::MulNoOverflow => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => Val::Bool(a.checked_mul(b).is_some()),
            (Val::U16(a), Val::U16(b)) => Val::Bool(a.checked_mul(b).is_some()),
            (Val::I32(a), Val::I32(b)) => Val::Bool(a.checked_mul(b).is_some()),
            (Val::U32(a), Val::U32(b)) => Val::Bool(a.checked_mul(b).is_some()),
            _ => panic!("type mismatch in MulNoOverflow: {lhs:?}, {rhs:?}"),
        },
        BinOp::FloorDiv => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => {
                let (q, _) = signed_floor_div_mod_i64(a as i64, b as i64, i16::MIN as i64);
                Val::I16(q as i16)
            }
            (Val::U16(a), Val::U16(b)) => Val::U16(a.checked_div(b).unwrap_or(0)),
            (Val::I32(a), Val::I32(b)) => {
                let (q, _) = signed_floor_div_mod_i64(a as i64, b as i64, i32::MIN as i64);
                Val::I32(q as i32)
            }
            (Val::U32(a), Val::U32(b)) => Val::U32(a.checked_div(b).unwrap_or(0)),
            _ => panic!("type mismatch in FloorDiv: {lhs:?}, {rhs:?}"),
        },
        BinOp::FloorMod => match (lhs, rhs) {
            (Val::I16(a), Val::I16(b)) => {
                let (_, r) = signed_floor_div_mod_i64(a as i64, b as i64, i16::MIN as i64);
                Val::I16(r as i16)
            }
            (Val::U16(a), Val::U16(b)) => Val::U16(if b == 0 { 0 } else { a % b }),
            (Val::I32(a), Val::I32(b)) => {
                let (_, r) = signed_floor_div_mod_i64(a as i64, b as i64, i32::MIN as i64);
                Val::I32(r as i32)
            }
            (Val::U32(a), Val::U32(b)) => Val::U32(if b == 0 { 0 } else { a % b }),
            _ => panic!("type mismatch in FloorMod: {lhs:?}, {rhs:?}"),
        },
    }
}

/// Totalized integer cast (truncation / sign-extension / zero-extension).
/// Range/overflow checks are emitted as separate `Overflow` obligations.
#[inline]
pub fn eval_cast_total(arg: Val, target: Type) -> Val {
    let raw = arg.as_i64();
    Val::from_i64_wrapping(target, raw)
}

// ============================================================================
// Hash-consing + Constant-folding ScanMachineBuilder
// ============================================================================

#[derive(Debug, Default)]
pub struct ScanMachineBuilder {
    pub enums: Vec<EnumDecl>,
    pub inputs: Vec<PortDecl>,
    pub outputs: Vec<PortDecl>,
    pub state: Vec<StateSlot>,
    nodes: Vec<Expr>,
    node_types: Vec<Type>,
    intern: HashMap<Expr, NodeId>,
    pub assumes: Vec<Assume>,
    pub obligations: Vec<Obligation>,
}

impl ScanMachineBuilder {
    pub fn new() -> Self {
        Self::default()
    }

    /// Reconstruct a mutable builder from an existing `ScanMachine` (for attaching spec monitors).
    pub fn from_machine(m: ScanMachine) -> (Self, Vec<NodeId>, Vec<NodeId>) {
        let mut intern = HashMap::with_capacity(m.nodes.len());
        for (i, expr) in m.nodes.iter().enumerate() {
            intern.insert(expr.clone(), NodeId(i as u32));
        }
        let b = Self {
            enums: m.enums,
            inputs: m.inputs,
            outputs: m.outputs,
            state: m.state,
            nodes: m.nodes,
            node_types: m.node_types,
            intern,
            assumes: m.assumes,
            obligations: m.obligations,
        };
        (b, m.next_state, m.next_outputs)
    }

    pub fn add_assume(&mut self, name: impl Into<String>, cond: NodeId) {
        debug_assert_eq!(self.node_type(cond), Type::Bool);
        self.assumes.push(Assume {
            name: name.into(),
            cond,
        });
    }

    pub fn add_enum(&mut self, decl: EnumDecl) -> EnumId {
        let id = EnumId(self.enums.len() as u32);
        self.enums.push(decl);
        id
    }

    pub fn add_input(&mut self, name: impl Into<String>, ty: Type, default: Val) -> InputId {
        debug_assert_eq!(ty, default.ty());
        let id = InputId(self.inputs.len() as u32);
        self.inputs.push(PortDecl {
            name: name.into(),
            ty,
            default,
        });
        id
    }

    pub fn add_output(&mut self, name: impl Into<String>, ty: Type, default: Val) -> OutputId {
        debug_assert_eq!(ty, default.ty());
        let id = OutputId(self.outputs.len() as u32);
        self.outputs.push(PortDecl {
            name: name.into(),
            ty,
            default,
        });
        id
    }

    pub fn add_state(
        &mut self,
        name: impl Into<String>,
        ty: Type,
        init: Val,
        retain: bool,
        observer: bool,
        bounds: Vec<DomainBound>,
    ) -> StateId {
        debug_assert_eq!(ty, init.ty());
        let id = StateId(self.state.len() as u32);
        self.state.push(StateSlot {
            name: name.into(),
            ty,
            init,
            retain,
            observer,
            bounds,
        });
        id
    }

    pub fn node_type(&self, id: NodeId) -> Type {
        self.node_types[id.0 as usize]
    }

    pub fn const_val(&self, id: NodeId) -> Option<Val> {
        match self.nodes[id.0 as usize] {
            Expr::Const(v) => Some(v),
            _ => None,
        }
    }

    fn intern_expr(&mut self, expr: Expr, ty: Type) -> NodeId {
        if let Some(&existing) = self.intern.get(&expr) {
            return existing;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(expr.clone());
        self.node_types.push(ty);
        self.intern.insert(expr, id);
        id
    }

    pub fn konst(&mut self, v: Val) -> NodeId {
        self.intern_expr(Expr::Const(v), v.ty())
    }

    pub fn bool_const(&mut self, b: bool) -> NodeId {
        self.konst(Val::Bool(b))
    }

    pub fn i32_const(&mut self, v: i32) -> NodeId {
        self.konst(Val::I32(v))
    }

    pub fn input(&mut self, id: InputId) -> NodeId {
        let ty = self.inputs[id.0 as usize].ty;
        self.intern_expr(Expr::Input(id), ty)
    }

    pub fn state(&mut self, id: StateId) -> NodeId {
        let ty = self.state[id.0 as usize].ty;
        self.intern_expr(Expr::State(id), ty)
    }

    pub fn output_prev(&mut self, id: OutputId) -> NodeId {
        let ty = self.outputs[id.0 as usize].ty;
        self.intern_expr(Expr::OutputPrev(id), ty)
    }

    pub fn dt(&mut self) -> NodeId {
        self.intern_expr(Expr::Dt, Type::I32)
    }

    pub fn scan_index(&mut self) -> NodeId {
        self.intern_expr(Expr::ScanIndex, Type::I32)
    }

    pub fn power_cycled(&mut self) -> NodeId {
        self.intern_expr(Expr::PowerCycled, Type::Bool)
    }

    pub fn unary(&mut self, op: UnaryOp, arg: NodeId) -> NodeId {
        let ty = self.node_type(arg);
        if let Some(v) = self.const_val(arg) {
            return self.konst(eval_unary_total(op, v));
        }
        // Simplify double negation / double not
        if let Expr::Unary {
            op: inner_op,
            arg: inner_arg,
        } = self.nodes[arg.0 as usize]
            && inner_op == op
        {
            return inner_arg;
        }
        self.intern_expr(Expr::Unary { op, arg }, ty)
    }

    pub fn not(&mut self, arg: NodeId) -> NodeId {
        debug_assert_eq!(self.node_type(arg), Type::Bool);
        self.unary(UnaryOp::Not, arg)
    }

    pub fn binary(&mut self, op: BinOp, lhs: NodeId, rhs: NodeId) -> NodeId {
        let lhs_ty = self.node_type(lhs);
        debug_assert_eq!(lhs_ty, self.node_type(rhs));

        // Constant folding
        if let (Some(lv), Some(rv)) = (self.const_val(lhs), self.const_val(rhs)) {
            return self.konst(eval_binary_total(op, lv, rv));
        }

        // Boolean algebraic identities (crucial for keeping path_guards compact)
        match op {
            BinOp::And => {
                if lhs == rhs {
                    return lhs;
                }
                if let Some(Val::Bool(false)) = self.const_val(lhs) {
                    return lhs;
                }
                if let Some(Val::Bool(false)) = self.const_val(rhs) {
                    return rhs;
                }
                if let Some(Val::Bool(true)) = self.const_val(lhs) {
                    return rhs;
                }
                if let Some(Val::Bool(true)) = self.const_val(rhs) {
                    return lhs;
                }
            }
            BinOp::Or => {
                if lhs == rhs {
                    return lhs;
                }
                if let Some(Val::Bool(true)) = self.const_val(lhs) {
                    return lhs;
                }
                if let Some(Val::Bool(true)) = self.const_val(rhs) {
                    return rhs;
                }
                if let Some(Val::Bool(false)) = self.const_val(lhs) {
                    return rhs;
                }
                if let Some(Val::Bool(false)) = self.const_val(rhs) {
                    return lhs;
                }
            }
            BinOp::Eq if lhs == rhs => return self.bool_const(true),
            BinOp::Ne if lhs == rhs => return self.bool_const(false),
            _ => {}
        }

        let res_ty = match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or
            | BinOp::MulNoOverflow => Type::Bool,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::FloorMod => lhs_ty,
        };
        self.intern_expr(Expr::Binary { op, lhs, rhs }, res_ty)
    }

    pub fn and(&mut self, lhs: NodeId, rhs: NodeId) -> NodeId {
        self.binary(BinOp::And, lhs, rhs)
    }

    pub fn or(&mut self, lhs: NodeId, rhs: NodeId) -> NodeId {
        self.binary(BinOp::Or, lhs, rhs)
    }

    pub fn cast(&mut self, arg: NodeId, target: Type) -> NodeId {
        if self.node_type(arg) == target {
            return arg;
        }
        if let Some(v) = self.const_val(arg) {
            return self.konst(eval_cast_total(v, target));
        }
        self.intern_expr(Expr::Cast { arg, target }, target)
    }

    pub fn ite(&mut self, cond: NodeId, then_val: NodeId, else_val: NodeId) -> NodeId {
        let ty = self.node_type(then_val);
        debug_assert_eq!(self.node_type(cond), Type::Bool);
        debug_assert_eq!(ty, self.node_type(else_val));

        if then_val == else_val {
            return then_val;
        }
        if let Some(Val::Bool(b)) = self.const_val(cond) {
            return if b { then_val } else { else_val };
        }
        if ty == Type::Bool {
            if let (Some(Val::Bool(true)), Some(Val::Bool(false))) =
                (self.const_val(then_val), self.const_val(else_val))
            {
                return cond;
            }
            if let (Some(Val::Bool(false)), Some(Val::Bool(true))) =
                (self.const_val(then_val), self.const_val(else_val))
            {
                return self.not(cond);
            }
        }
        self.intern_expr(
            Expr::Ite {
                cond,
                then_val,
                else_val,
            },
            ty,
        )
    }

    pub fn add_obligation(
        &mut self,
        kind: ObligationKind,
        name: impl Into<String>,
        guard: NodeId,
        cond: NodeId,
        span: Option<Span>,
        message: impl Into<String>,
    ) -> ObligationId {
        debug_assert_eq!(self.node_type(guard), Type::Bool);
        debug_assert_eq!(self.node_type(cond), Type::Bool);
        let id = ObligationId(self.obligations.len() as u32);
        self.obligations.push(Obligation {
            id,
            kind,
            name: name.into(),
            guard,
            cond,
            span,
            message: message.into(),
        });
        id
    }

    /// Checked unary negation on signed integer (`x != MIN`).
    pub fn checked_neg(&mut self, guard: NodeId, arg: NodeId, span: Option<Span>) -> NodeId {
        let ty = self.node_type(arg);
        debug_assert!(ty.is_signed());
        let (min_v, _) = ty.int_bounds().unwrap();
        let min_node = self.konst(Val::from_i64_wrapping(ty, min_v));
        let ok = self.binary(BinOp::Ne, arg, min_node);
        self.add_obligation(
            ObligationKind::Overflow,
            "neg_overflow",
            guard,
            ok,
            span,
            format!(
                "signed negation overflow on {}",
                ty.display_name(&self.enums)
            ),
        );
        self.unary(UnaryOp::Neg, arg)
    }

    /// Checked integer addition (emits `Overflow` obligation under `guard`).
    pub fn checked_add(
        &mut self,
        guard: NodeId,
        lhs: NodeId,
        rhs: NodeId,
        span: Option<Span>,
    ) -> NodeId {
        let ty = self.node_type(lhs);
        debug_assert!(ty.is_int());
        let res = self.binary(BinOp::Add, lhs, rhs);
        let ok = if ty.is_unsigned() {
            self.binary(BinOp::Ge, res, lhs)
        } else {
            let zero = self.konst(Val::from_i64_wrapping(ty, 0));
            let l_pos = self.binary(BinOp::Ge, lhs, zero);
            let r_pos = self.binary(BinOp::Ge, rhs, zero);
            let res_neg = self.binary(BinOp::Lt, res, zero);
            let pos_ovf_1 = self.and(l_pos, r_pos);
            let pos_ovf = self.and(pos_ovf_1, res_neg);

            let l_neg = self.binary(BinOp::Lt, lhs, zero);
            let r_neg = self.binary(BinOp::Lt, rhs, zero);
            let res_pos = self.binary(BinOp::Ge, res, zero);
            let neg_ovf_1 = self.and(l_neg, r_neg);
            let neg_ovf = self.and(neg_ovf_1, res_pos);

            let ovf = self.or(pos_ovf, neg_ovf);
            self.not(ovf)
        };
        self.add_obligation(
            ObligationKind::Overflow,
            "add_overflow",
            guard,
            ok,
            span,
            format!("addition overflow on {}", ty.display_name(&self.enums)),
        );
        res
    }

    /// Checked integer subtraction (emits `Overflow` obligation under `guard`).
    pub fn checked_sub(
        &mut self,
        guard: NodeId,
        lhs: NodeId,
        rhs: NodeId,
        span: Option<Span>,
    ) -> NodeId {
        let ty = self.node_type(lhs);
        debug_assert!(ty.is_int());
        let res = self.binary(BinOp::Sub, lhs, rhs);
        let ok = if ty.is_unsigned() {
            self.binary(BinOp::Ge, lhs, rhs)
        } else {
            let zero = self.konst(Val::from_i64_wrapping(ty, 0));
            let l_pos = self.binary(BinOp::Ge, lhs, zero);
            let r_neg = self.binary(BinOp::Lt, rhs, zero);
            let res_neg = self.binary(BinOp::Lt, res, zero);
            let pos_ovf_1 = self.and(l_pos, r_neg);
            let pos_ovf = self.and(pos_ovf_1, res_neg);

            let l_neg = self.binary(BinOp::Lt, lhs, zero);
            let r_pos = self.binary(BinOp::Ge, rhs, zero);
            let res_pos = self.binary(BinOp::Ge, res, zero);
            let neg_ovf_1 = self.and(l_neg, r_pos);
            let neg_ovf = self.and(neg_ovf_1, res_pos);

            let ovf = self.or(pos_ovf, neg_ovf);
            self.not(ovf)
        };
        self.add_obligation(
            ObligationKind::Overflow,
            "sub_overflow",
            guard,
            ok,
            span,
            format!("subtraction overflow on {}", ty.display_name(&self.enums)),
        );
        res
    }

    /// Checked integer multiplication (emits `Overflow` obligation via widened multiply check).
    pub fn checked_mul(
        &mut self,
        guard: NodeId,
        lhs: NodeId,
        rhs: NodeId,
        span: Option<Span>,
    ) -> NodeId {
        let ty = self.node_type(lhs);
        debug_assert!(ty.is_int());
        let res = self.binary(BinOp::Mul, lhs, rhs);
        let ok = self.binary(BinOp::MulNoOverflow, lhs, rhs);
        self.add_obligation(
            ObligationKind::Overflow,
            "mul_overflow",
            guard,
            ok,
            span,
            format!(
                "multiplication overflow on {}",
                ty.display_name(&self.enums)
            ),
        );
        res
    }

    /// Checked Python floored division (`//`): emits `DivByZero` and (for signed) `MIN // -1` `Overflow`.
    pub fn checked_floor_div(
        &mut self,
        guard: NodeId,
        lhs: NodeId,
        rhs: NodeId,
        span: Option<Span>,
    ) -> NodeId {
        let ty = self.node_type(lhs);
        debug_assert!(ty.is_int());
        let zero = self.konst(Val::from_i64_wrapping(ty, 0));
        let nonzero = self.binary(BinOp::Ne, rhs, zero);
        self.add_obligation(
            ObligationKind::DivByZero,
            "div_by_zero",
            guard,
            nonzero,
            span,
            "integer floor division by zero",
        );
        if ty.is_signed() {
            let (min_v, _) = ty.int_bounds().unwrap();
            let min_n = self.konst(Val::from_i64_wrapping(ty, min_v));
            let neg1 = self.konst(Val::from_i64_wrapping(ty, -1));
            let l_min = self.binary(BinOp::Eq, lhs, min_n);
            let r_neg1 = self.binary(BinOp::Eq, rhs, neg1);
            let bad = self.and(l_min, r_neg1);
            let not_bad = self.not(bad);
            self.add_obligation(
                ObligationKind::Overflow,
                "div_overflow",
                guard,
                not_bad,
                span,
                format!(
                    "signed division overflow (MIN // -1) on {}",
                    ty.display_name(&self.enums)
                ),
            );
        }
        self.binary(BinOp::FloorDiv, lhs, rhs)
    }

    /// Checked Python floored modulo (`%`): emits `DivByZero` only (`MIN % -1 == 0` is valid).
    pub fn checked_floor_mod(
        &mut self,
        guard: NodeId,
        lhs: NodeId,
        rhs: NodeId,
        span: Option<Span>,
    ) -> NodeId {
        let ty = self.node_type(lhs);
        debug_assert!(ty.is_int());
        let zero = self.konst(Val::from_i64_wrapping(ty, 0));
        let nonzero = self.binary(BinOp::Ne, rhs, zero);
        self.add_obligation(
            ObligationKind::DivByZero,
            "mod_by_zero",
            guard,
            nonzero,
            span,
            "integer modulo by zero",
        );
        self.binary(BinOp::FloorMod, lhs, rhs)
    }

    /// Checked explicit integer cast: emits `Overflow` if source value can fall outside target range.
    pub fn checked_cast(
        &mut self,
        guard: NodeId,
        arg: NodeId,
        target: Type,
        span: Option<Span>,
    ) -> NodeId {
        let src = self.node_type(arg);
        debug_assert!(src.is_int() && target.is_int());
        if src == target {
            return arg;
        }
        let (s_min, s_max) = src.int_bounds().unwrap();
        let (t_min, t_max) = target.int_bounds().unwrap();

        let mut cond = self.bool_const(true);
        if s_min < t_min {
            let lo = self.konst(Val::from_i64_wrapping(src, t_min));
            let ge_lo = self.binary(BinOp::Ge, arg, lo);
            cond = self.and(cond, ge_lo);
        }
        if s_max > t_max {
            let hi = self.konst(Val::from_i64_wrapping(src, t_max));
            let le_hi = self.binary(BinOp::Le, arg, hi);
            cond = self.and(cond, le_hi);
        }
        if self.const_val(cond) != Some(Val::Bool(true)) {
            self.add_obligation(
                ObligationKind::Overflow,
                "cast_overflow",
                guard,
                cond,
                span,
                format!(
                    "cast from {} to {} out of range",
                    src.display_name(&self.enums),
                    target.display_name(&self.enums)
                ),
            );
        }
        self.cast(arg, target)
    }

    /// Build the immutable `ScanMachine`.
    pub fn build(self, next_state: Vec<NodeId>, next_outputs: Vec<NodeId>) -> ScanMachine {
        assert_eq!(
            next_state.len(),
            self.state.len(),
            "next_state length must match state slots"
        );
        assert_eq!(
            next_outputs.len(),
            self.outputs.len(),
            "next_outputs length must match output ports"
        );
        for (i, &n) in next_state.iter().enumerate() {
            assert_eq!(
                self.node_types[n.0 as usize], self.state[i].ty,
                "next_state[{i}] type mismatch"
            );
        }
        for (i, &n) in next_outputs.iter().enumerate() {
            assert_eq!(
                self.node_types[n.0 as usize], self.outputs[i].ty,
                "next_outputs[{i}] type mismatch"
            );
        }
        ScanMachine {
            enums: self.enums,
            inputs: self.inputs,
            outputs: self.outputs,
            state: self.state,
            nodes: self.nodes,
            node_types: self.node_types,
            next_state,
            next_outputs,
            assumes: self.assumes,
            obligations: self.obligations,
        }
    }
}
