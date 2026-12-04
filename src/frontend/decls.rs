//! Top-level declaration extraction: imports, enums, dataclasses, FBs, constants, helpers, `scan`.

use std::collections::HashMap;

use rustpython_parser::ast::{self, Constant, Expr, Stmt};

use crate::frontend::{FrontendError, LineIndex};
use crate::ir::{
    DomainBound, EnumDecl, EnumId, InputId, OutputId, ScanMachineBuilder, Span, StateId, Type, Val,
};

#[derive(Debug, Clone)]
pub(crate) enum ConstVal {
    Bool(bool),
    /// Untyped integer literal (can unify with any integer type in range).
    UntypedInt(i128),
    /// Explicitly typed scalar or enum value.
    Typed(Val),
}

#[derive(Debug, Clone)]
pub(crate) enum FbLayout {
    Ton {
        pt_ms: i32,
        et: StateId,
        q: StateId,
        was_in: StateId,
    },
    Tof {
        pt_ms: i32,
        et: StateId,
        q: StateId,
        armed: StateId,
        was_in: StateId,
    },
    Tp {
        pt_ms: i32,
        et: StateId,
        q: StateId,
        active: StateId,
        prev_in: StateId,
    },
    Sr {
        q: StateId,
    },
    Rs {
        q: StateId,
    },
    RTrig {
        q: StateId,
        prev: StateId,
    },
    FTrig {
        q: StateId,
        prev: StateId,
    },
}

#[derive(Debug, Clone)]
pub(crate) enum StateField {
    Scalar(StateId),
    Fb(FbLayout),
}

#[derive(Debug, Clone)]
pub(crate) struct HelperFn {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub ret_ty: Type,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub(crate) struct ScanFn {
    pub inp_param: String,
    pub st_param: String,
    pub out_param: String,
    pub dt_param: String,
    pub body: Vec<Stmt>,
}

pub(crate) struct ParsedProgram {
    pub enum_by_name: HashMap<String, EnumId>,
    pub enum_variants: HashMap<(EnumId, String), u32>,
    pub consts: HashMap<String, ConstVal>,
    pub input_fields: HashMap<String, InputId>,
    pub output_fields: HashMap<String, OutputId>,
    pub state_fields: HashMap<String, StateField>,
    pub helpers: HashMap<String, HelperFn>,
    pub scan: ScanFn,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FbKind {
    Ton,
    Tof,
    Tp,
    Sr,
    Rs,
    RTrig,
    FTrig,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FieldTypeSpec {
    Scalar(Type),
    Fb(FbKind),
}

const ALLOWED_MODULES: &[&str] = &["__future__", "dataclasses", "enum", "typing", "estop_rt"];

pub(crate) fn extract_program(
    suite: &[Stmt],
    lines: &LineIndex,
) -> Result<(ParsedProgram, ScanMachineBuilder), FrontendError> {
    let mut builder = ScanMachineBuilder::new();
    let mut enum_by_name: HashMap<String, EnumId> = HashMap::new();
    let mut enum_variants: HashMap<(EnumId, String), u32> = HashMap::new();
    let mut consts: HashMap<String, ConstVal> = HashMap::new();
    let mut input_fields: HashMap<String, InputId> = HashMap::new();
    let mut output_fields: HashMap<String, OutputId> = HashMap::new();
    let mut state_fields: HashMap<String, StateField> = HashMap::new();
    let mut helpers: HashMap<String, HelperFn> = HashMap::new();
    let mut scan: Option<ScanFn> = None;

    let mut seen_inputs = false;
    let mut seen_outputs = false;
    let mut seen_state = false;

    // Pass 1: validate imports, extract enums and module constants.
    for stmt in suite {
        match stmt {
            Stmt::Import(imp) => {
                return Err(FrontendError::new(
                    "rejected for determinism: bare `import` is not allowed; use `from <allowed> import ...` (allowed: dataclasses, enum, typing, estop_rt)",
                    Some(lines.span(imp)),
                ));
            }
            Stmt::ImportFrom(imp) => {
                let module = imp.module.as_deref().unwrap_or("");
                if imp.level.map(|l| l.to_u32()).unwrap_or(0) > 0
                    || !ALLOWED_MODULES.contains(&module)
                {
                    return Err(FrontendError::new(
                        format!(
                            "rejected for determinism: import from `{module}` is not in allowlist (allowed: dataclasses, enum, typing, estop_rt)"
                        ),
                        Some(lines.span(imp)),
                    ));
                }
                for alias in &imp.names {
                    if alias.name.as_str() == "*" {
                        return Err(FrontendError::new(
                            "rejected for determinism: wildcard `import *` is not allowed",
                            Some(lines.span(alias)),
                        ));
                    }
                }
            }
            Stmt::Expr(expr_stmt) => {
                // Allow module docstring only.
                if matches!(
                    expr_stmt.value.as_ref(),
                    Expr::Constant(c) if matches!(c.value, Constant::Str(_))
                ) {
                    continue;
                }
                return Err(FrontendError::new(
                    "rejected for determinism: top-level expression statements are not allowed",
                    Some(lines.span(expr_stmt)),
                ));
            }
            Stmt::ClassDef(cls) => {
                if is_enum_class(cls) {
                    let name = cls.name.to_string();
                    if enum_by_name.contains_key(&name) {
                        return Err(FrontendError::new(
                            format!("duplicate Enum `{name}`"),
                            Some(lines.span(cls)),
                        ));
                    }
                    let variants = parse_enum_variants(cls, lines)?;
                    let eid = builder.add_enum(EnumDecl::new(name.clone(), variants.clone()));
                    for (idx, vname) in variants.into_iter().enumerate() {
                        enum_variants.insert((eid, vname), idx as u32);
                    }
                    enum_by_name.insert(name, eid);
                }
            }
            Stmt::Assign(assign) => {
                if assign.targets.len() != 1 {
                    return Err(FrontendError::new(
                        "rejected for determinism: chained top-level assignments are not allowed",
                        Some(lines.span(assign)),
                    ));
                }
                let Expr::Name(name) = &assign.targets[0] else {
                    return Err(FrontendError::new(
                        "rejected for determinism: top-level assignment target must be a simple name",
                        Some(lines.span(&assign.targets[0])),
                    ));
                };
                let val =
                    eval_const_expr(&assign.value, &consts, &enum_by_name, &enum_variants, lines)?;
                consts.insert(name.id.to_string(), val);
            }
            Stmt::AnnAssign(ann) => {
                let Expr::Name(name) = ann.target.as_ref() else {
                    return Err(FrontendError::new(
                        "rejected for determinism: top-level annotated assignment target must be a simple name",
                        Some(lines.span(ann.target.as_ref())),
                    ));
                };
                let ty = parse_scalar_type(&ann.annotation, &enum_by_name, lines)?;
                let Some(val_expr) = ann.value.as_ref() else {
                    return Err(FrontendError::new(
                        "top-level constant must have a value",
                        Some(lines.span(ann)),
                    ));
                };
                let cv = eval_const_expr(val_expr, &consts, &enum_by_name, &enum_variants, lines)?;
                let typed = coerce_const_to_type(cv, ty, lines.span(val_expr.as_ref()))?;
                consts.insert(name.id.to_string(), ConstVal::Typed(typed));
            }
            Stmt::FunctionDef(_) => {}
            _ => {
                return Err(FrontendError::new(
                    "rejected for determinism: unsupported top-level statement",
                    Some(lines.span(stmt)),
                ));
            }
        }
    }

    // Pass 2: extract @dataclass Inputs, Outputs, State and functions.
    for stmt in suite {
        match stmt {
            Stmt::ClassDef(cls) => {
                if is_enum_class(cls) {
                    continue;
                }
                if !has_dataclass_decorator(cls) {
                    return Err(FrontendError::new(
                        format!(
                            "rejected for determinism: class `{}` must be an `Enum` or `@dataclass` (`Inputs`, `Outputs`, or `State`)",
                            cls.name
                        ),
                        Some(lines.span(cls)),
                    ));
                }
                match cls.name.as_str() {
                    "Inputs" => {
                        if seen_inputs {
                            return Err(FrontendError::new(
                                "duplicate `Inputs` dataclass",
                                Some(lines.span(cls)),
                            ));
                        }
                        seen_inputs = true;
                        parse_port_dataclass(
                            cls,
                            true,
                            &enum_by_name,
                            &enum_variants,
                            &consts,
                            &mut builder,
                            &mut input_fields,
                            &mut output_fields,
                            lines,
                        )?;
                    }
                    "Outputs" => {
                        if seen_outputs {
                            return Err(FrontendError::new(
                                "duplicate `Outputs` dataclass",
                                Some(lines.span(cls)),
                            ));
                        }
                        seen_outputs = true;
                        parse_port_dataclass(
                            cls,
                            false,
                            &enum_by_name,
                            &enum_variants,
                            &consts,
                            &mut builder,
                            &mut input_fields,
                            &mut output_fields,
                            lines,
                        )?;
                    }
                    "State" => {
                        if seen_state {
                            return Err(FrontendError::new(
                                "duplicate `State` dataclass",
                                Some(lines.span(cls)),
                            ));
                        }
                        seen_state = true;
                        parse_state_dataclass(
                            cls,
                            &enum_by_name,
                            &enum_variants,
                            &consts,
                            &mut builder,
                            &mut state_fields,
                            lines,
                        )?;
                    }
                    other => {
                        return Err(FrontendError::new(
                            format!(
                                "rejected for determinism: user-defined class `{other}` is not supported in v1 (only `Enum`, `Inputs`, `Outputs`, `State`)"
                            ),
                            Some(lines.span(cls)),
                        ));
                    }
                }
            }
            Stmt::FunctionDef(func) => {
                if !func.decorator_list.is_empty() {
                    return Err(FrontendError::new(
                        "rejected for determinism: function decorators are not supported",
                        Some(lines.span(func)),
                    ));
                }
                if func.name.as_str() == "scan" {
                    if scan.is_some() {
                        return Err(FrontendError::new(
                            "duplicate `scan` function",
                            Some(lines.span(func)),
                        ));
                    }
                    scan = Some(parse_scan_fn(func, lines)?);
                } else {
                    let h = parse_helper_fn(func, &enum_by_name, lines)?;
                    if helpers.contains_key(&h.name) {
                        return Err(FrontendError::new(
                            format!("duplicate helper function `{}`", h.name),
                            Some(lines.span(func)),
                        ));
                    }
                    helpers.insert(h.name.clone(), h);
                }
            }
            _ => {}
        }
    }

    if !seen_inputs {
        return Err(FrontendError::new(
            "missing `@dataclass class Inputs`",
            None,
        ));
    }
    if !seen_outputs {
        return Err(FrontendError::new(
            "missing `@dataclass class Outputs`",
            None,
        ));
    }
    if !seen_state {
        return Err(FrontendError::new("missing `@dataclass class State`", None));
    }
    let scan = scan.ok_or_else(|| {
        FrontendError::new(
            "missing entry point `def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:`",
            None,
        )
    })?;

    Ok((
        ParsedProgram {
            enum_by_name,
            enum_variants,
            consts,
            input_fields,
            output_fields,
            state_fields,
            helpers,
            scan,
        },
        builder,
    ))
}

fn is_enum_class(cls: &ast::StmtClassDef) -> bool {
    cls.bases
        .iter()
        .any(|b| matches!(b, Expr::Name(n) if n.id.as_str() == "Enum"))
}

fn has_dataclass_decorator(cls: &ast::StmtClassDef) -> bool {
    cls.decorator_list.iter().any(|d| match d {
        Expr::Name(n) => n.id.as_str() == "dataclass",
        Expr::Call(c) => matches!(c.func.as_ref(), Expr::Name(n) if n.id.as_str() == "dataclass"),
        _ => false,
    })
}

fn parse_enum_variants(
    cls: &ast::StmtClassDef,
    lines: &LineIndex,
) -> Result<Vec<String>, FrontendError> {
    let mut variants = Vec::new();
    for stmt in &cls.body {
        match stmt {
            Stmt::Pass(_) => continue,
            Stmt::Expr(e) if matches!(e.value.as_ref(), Expr::Constant(c) if matches!(c.value, Constant::Str(_))) =>
            {
                continue;
            }
            Stmt::Assign(a) => {
                if a.targets.len() != 1 {
                    return Err(FrontendError::new(
                        "Enum variant assignment must have a single target",
                        Some(lines.span(a)),
                    ));
                }
                let Expr::Name(n) = &a.targets[0] else {
                    return Err(FrontendError::new(
                        "Enum variant must be an identifier",
                        Some(lines.span(&a.targets[0])),
                    ));
                };
                let vname = n.id.to_string();
                if variants.contains(&vname) {
                    return Err(FrontendError::new(
                        format!("duplicate Enum variant `{}.{vname}`", cls.name),
                        Some(lines.span(a)),
                    ));
                }
                variants.push(vname);
            }
            _ => {
                return Err(FrontendError::new(
                    format!("unsupported statement inside Enum `{}`", cls.name),
                    Some(lines.span(stmt)),
                ));
            }
        }
    }
    if variants.is_empty() {
        return Err(FrontendError::new(
            format!("Enum `{}` must declare at least one variant", cls.name),
            Some(lines.span(cls)),
        ));
    }
    Ok(variants)
}

fn parse_scalar_type(
    expr: &Expr,
    enum_by_name: &HashMap<String, EnumId>,
    lines: &LineIndex,
) -> Result<Type, FrontendError> {
    let Expr::Name(n) = expr else {
        return Err(FrontendError::new(
            "rejected for determinism: unsupported type annotation (expected bool, int/i32, u32, i16, u16, or Enum)",
            Some(lines.span(expr)),
        ));
    };
    match n.id.as_str() {
        "bool" => Ok(Type::Bool),
        "int" | "i32" => Ok(Type::I32),
        "u32" => Ok(Type::U32),
        "i16" => Ok(Type::I16),
        "u16" => Ok(Type::U16),
        other => {
            if let Some(&eid) = enum_by_name.get(other) {
                Ok(Type::Enum(eid))
            } else {
                Err(FrontendError::new(
                    format!("unknown or unsupported type `{other}`"),
                    Some(lines.span(expr)),
                ))
            }
        }
    }
}

fn parse_field_type(
    expr: &Expr,
    enum_by_name: &HashMap<String, EnumId>,
    lines: &LineIndex,
) -> Result<(FieldTypeSpec, bool), FrontendError> {
    if let Expr::Subscript(sub) = expr
        && matches!(sub.value.as_ref(), Expr::Name(n) if n.id.as_str() == "Retain")
    {
        let (inner, nested_retain) = parse_field_type(&sub.slice, enum_by_name, lines)?;
        if nested_retain {
            return Err(FrontendError::new(
                "nested `Retain[Retain[...]]` is not allowed",
                Some(lines.span(expr)),
            ));
        }
        return Ok((inner, true));
    }
    if let Expr::Name(n) = expr {
        let fb = match n.id.as_str() {
            "TON" => Some(FbKind::Ton),
            "TOF" => Some(FbKind::Tof),
            "TP" => Some(FbKind::Tp),
            "SR" => Some(FbKind::Sr),
            "RS" => Some(FbKind::Rs),
            "R_TRIG" => Some(FbKind::RTrig),
            "F_TRIG" => Some(FbKind::FTrig),
            _ => None,
        };
        if let Some(kind) = fb {
            return Ok((FieldTypeSpec::Fb(kind), false));
        }
    }
    Ok((
        FieldTypeSpec::Scalar(parse_scalar_type(expr, enum_by_name, lines)?),
        false,
    ))
}

#[allow(clippy::too_many_arguments)]
fn parse_port_dataclass(
    cls: &ast::StmtClassDef,
    is_input: bool,
    enum_by_name: &HashMap<String, EnumId>,
    enum_variants: &HashMap<(EnumId, String), u32>,
    consts: &HashMap<String, ConstVal>,
    builder: &mut ScanMachineBuilder,
    input_fields: &mut HashMap<String, InputId>,
    output_fields: &mut HashMap<String, OutputId>,
    lines: &LineIndex,
) -> Result<(), FrontendError> {
    let kind_name = if is_input { "Inputs" } else { "Outputs" };
    for stmt in &cls.body {
        match stmt {
            Stmt::Pass(_) => continue,
            Stmt::Expr(e) if matches!(e.value.as_ref(), Expr::Constant(c) if matches!(c.value, Constant::Str(_))) =>
            {
                continue;
            }
            Stmt::AnnAssign(ann) => {
                let Expr::Name(fname) = ann.target.as_ref() else {
                    return Err(FrontendError::new(
                        format!("invalid field in `{kind_name}`"),
                        Some(lines.span(ann)),
                    ));
                };
                let (spec, retain) = parse_field_type(&ann.annotation, enum_by_name, lines)?;
                if retain {
                    return Err(FrontendError::new(
                        format!(
                            "rejected for determinism: `Retain[...]` is only allowed on `State`, not `{kind_name}.{}`",
                            fname.id
                        ),
                        Some(lines.span(ann)),
                    ));
                }
                let FieldTypeSpec::Scalar(ty) = spec else {
                    return Err(FrontendError::new(
                        format!(
                            "function blocks are only allowed on `State`, not `{kind_name}.{}`",
                            fname.id
                        ),
                        Some(lines.span(ann)),
                    ));
                };
                let default = match ann.value.as_ref() {
                    Some(vexpr) => {
                        let cv =
                            eval_const_expr(vexpr, consts, enum_by_name, enum_variants, lines)?;
                        coerce_const_to_type(cv, ty, lines.span(vexpr.as_ref()))?
                    }
                    None => ty.default_val(),
                };
                let name_str = fname.id.to_string();
                if is_input {
                    if input_fields.contains_key(&name_str) {
                        return Err(FrontendError::new(
                            format!("duplicate field `Inputs.{name_str}`"),
                            Some(lines.span(ann)),
                        ));
                    }
                    let id = builder.add_input(name_str.clone(), ty, default);
                    input_fields.insert(name_str, id);
                } else {
                    if output_fields.contains_key(&name_str) {
                        return Err(FrontendError::new(
                            format!("duplicate field `Outputs.{name_str}`"),
                            Some(lines.span(ann)),
                        ));
                    }
                    let id = builder.add_output(name_str.clone(), ty, default);
                    output_fields.insert(name_str, id);
                }
            }
            _ => {
                return Err(FrontendError::new(
                    format!("unsupported statement in `{kind_name}` dataclass"),
                    Some(lines.span(stmt)),
                ));
            }
        }
    }
    Ok(())
}

fn parse_state_dataclass(
    cls: &ast::StmtClassDef,
    enum_by_name: &HashMap<String, EnumId>,
    enum_variants: &HashMap<(EnumId, String), u32>,
    consts: &HashMap<String, ConstVal>,
    builder: &mut ScanMachineBuilder,
    state_fields: &mut HashMap<String, StateField>,
    lines: &LineIndex,
) -> Result<(), FrontendError> {
    for stmt in &cls.body {
        match stmt {
            Stmt::Pass(_) => continue,
            Stmt::Expr(e) if matches!(e.value.as_ref(), Expr::Constant(c) if matches!(c.value, Constant::Str(_))) =>
            {
                continue;
            }
            Stmt::AnnAssign(ann) => {
                let Expr::Name(fname) = ann.target.as_ref() else {
                    return Err(FrontendError::new(
                        "invalid field in `State`",
                        Some(lines.span(ann)),
                    ));
                };
                let name_str = fname.id.to_string();
                if state_fields.contains_key(&name_str) {
                    return Err(FrontendError::new(
                        format!("duplicate field `State.{name_str}`"),
                        Some(lines.span(ann)),
                    ));
                }
                let (spec, retain) = parse_field_type(&ann.annotation, enum_by_name, lines)?;
                match spec {
                    FieldTypeSpec::Scalar(ty) => {
                        let init = match ann.value.as_ref() {
                            Some(vexpr) => {
                                let cv = eval_const_expr(
                                    vexpr,
                                    consts,
                                    enum_by_name,
                                    enum_variants,
                                    lines,
                                )?;
                                coerce_const_to_type(cv, ty, lines.span(vexpr.as_ref()))?
                            }
                            None => ty.default_val(),
                        };
                        let sid = builder.add_state(
                            format!("st.{name_str}"),
                            ty,
                            init,
                            retain,
                            false,
                            vec![],
                        );
                        state_fields.insert(name_str, StateField::Scalar(sid));
                    }
                    FieldTypeSpec::Fb(fb_kind) => {
                        let layout = build_fb_slots(
                            &name_str,
                            fb_kind,
                            retain,
                            ann.value.as_deref(),
                            consts,
                            enum_by_name,
                            enum_variants,
                            builder,
                            lines,
                            lines.span(ann),
                        )?;
                        state_fields.insert(name_str, StateField::Fb(layout));
                    }
                }
            }
            _ => {
                return Err(FrontendError::new(
                    "unsupported statement in `State` dataclass",
                    Some(lines.span(stmt)),
                ));
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn build_fb_slots(
    field_name: &str,
    fb_kind: FbKind,
    retain: bool,
    init_expr: Option<&Expr>,
    consts: &HashMap<String, ConstVal>,
    enum_by_name: &HashMap<String, EnumId>,
    enum_variants: &HashMap<(EnumId, String), u32>,
    builder: &mut ScanMachineBuilder,
    lines: &LineIndex,
    span: Span,
) -> Result<FbLayout, FrontendError> {
    let pt_ms = match fb_kind {
        FbKind::Ton | FbKind::Tof | FbKind::Tp => {
            let expr = init_expr.ok_or_else(|| {
                FrontendError::new(
                    format!("timer `State.{field_name}` must specify `pt_ms` (e.g. `ton(500)`)"),
                    Some(span),
                )
            })?;
            Some(extract_timer_pt(
                expr,
                fb_kind,
                consts,
                enum_by_name,
                enum_variants,
                lines,
            )?)
        }
        FbKind::Sr | FbKind::Rs | FbKind::RTrig | FbKind::FTrig => None,
    };

    let layout = match fb_kind {
        FbKind::Ton => {
            let pt = pt_ms.unwrap();
            let et = builder.add_state(
                format!("st.{field_name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                vec![DomainBound::IntRange {
                    min: 0,
                    max: pt as i64,
                }],
            );
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let was_in = builder.add_state(
                format!("st.{field_name}.was_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::Ton {
                pt_ms: pt,
                et,
                q,
                was_in,
            }
        }
        FbKind::Tof => {
            let pt = pt_ms.unwrap();
            let et = builder.add_state(
                format!("st.{field_name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                vec![DomainBound::IntRange {
                    min: 0,
                    max: pt as i64,
                }],
            );
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let armed = builder.add_state(
                format!("st.{field_name}.armed"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let was_in = builder.add_state(
                format!("st.{field_name}.was_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::Tof {
                pt_ms: pt,
                et,
                q,
                armed,
                was_in,
            }
        }
        FbKind::Tp => {
            let pt = pt_ms.unwrap();
            let et = builder.add_state(
                format!("st.{field_name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                vec![DomainBound::IntRange {
                    min: 0,
                    max: pt as i64,
                }],
            );
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let active = builder.add_state(
                format!("st.{field_name}.active"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let prev_in = builder.add_state(
                format!("st.{field_name}.prev_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::Tp {
                pt_ms: pt,
                et,
                q,
                active,
                prev_in,
            }
        }
        FbKind::Sr => {
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::Sr { q }
        }
        FbKind::Rs => {
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::Rs { q }
        }
        FbKind::RTrig => {
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let prev = builder.add_state(
                format!("st.{field_name}.prev"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::RTrig { q, prev }
        }
        FbKind::FTrig => {
            let q = builder.add_state(
                format!("st.{field_name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            let prev = builder.add_state(
                format!("st.{field_name}.prev"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            );
            FbLayout::FTrig { q, prev }
        }
    };
    Ok(layout)
}

fn extract_timer_pt(
    expr: &Expr,
    expected_kind: FbKind,
    consts: &HashMap<String, ConstVal>,
    enum_by_name: &HashMap<String, EnumId>,
    enum_variants: &HashMap<(EnumId, String), u32>,
    lines: &LineIndex,
) -> Result<i32, FrontendError> {
    // Support:
    //   ton(500) / TON(500) / TON(pt_ms=500)
    //   field(default_factory=lambda: TON(500))
    let call = match expr {
        Expr::Call(c) => c,
        _ => {
            return Err(FrontendError::new(
                "timer initializer must be `ton(pt)`, `TON(pt)`, or `field(default_factory=lambda: TON(pt))`",
                Some(lines.span(expr)),
            ));
        }
    };

    let func_name = match call.func.as_ref() {
        Expr::Name(n) => n.id.as_str(),
        _ => "",
    };

    if func_name == "field" {
        for kw in &call.keywords {
            if kw.arg.as_deref() == Some("default_factory")
                && let Expr::Lambda(lam) = &kw.value
            {
                return extract_timer_pt(
                    &lam.body,
                    expected_kind,
                    consts,
                    enum_by_name,
                    enum_variants,
                    lines,
                );
            }
        }
        return Err(FrontendError::new(
            "timer `field(...)` must use `default_factory=lambda: TON(pt_ms)`",
            Some(lines.span(expr)),
        ));
    }

    let (upper, lower) = match expected_kind {
        FbKind::Ton => ("TON", "ton"),
        FbKind::Tof => ("TOF", "tof"),
        FbKind::Tp => ("TP", "tp"),
        _ => unreachable!(),
    };
    if func_name != upper && func_name != lower {
        return Err(FrontendError::new(
            format!(
                "timer initializer mismatch: expected `{lower}(...)` or `{upper}(...)`, got `{func_name}(...)`"
            ),
            Some(lines.span(expr)),
        ));
    }

    let pt_expr = if call.args.len() == 1 && call.keywords.is_empty() {
        &call.args[0]
    } else if call.args.is_empty()
        && call.keywords.len() == 1
        && call.keywords[0].arg.as_deref() == Some("pt_ms")
    {
        &call.keywords[0].value
    } else {
        return Err(FrontendError::new(
            format!("`{func_name}` expects a single compile-time `pt_ms` argument"),
            Some(lines.span(expr)),
        ));
    };

    let cv = eval_const_expr(pt_expr, consts, enum_by_name, enum_variants, lines)?;
    let val = coerce_const_to_type(cv, Type::I32, lines.span(pt_expr))?;
    let Val::I32(pt) = val else { unreachable!() };
    if pt < 0 {
        return Err(FrontendError::new(
            format!("timer `pt_ms` must be non-negative, got {pt}"),
            Some(lines.span(pt_expr)),
        ));
    }
    Ok(pt)
}

fn parse_scan_fn(func: &ast::StmtFunctionDef, lines: &LineIndex) -> Result<ScanFn, FrontendError> {
    if !func.args.posonlyargs.is_empty()
        || !func.args.kwonlyargs.is_empty()
        || func.args.vararg.is_some()
        || func.args.kwarg.is_some()
        || func.args.args.len() != 4
    {
        return Err(FrontendError::new(
            "`scan` must have signature `def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:`",
            Some(lines.span(func)),
        ));
    }
    let expected = [("Inputs", 0), ("State", 1), ("Outputs", 2)];
    for (exp_ty, idx) in expected {
        let arg = &func.args.args[idx];
        let ok = match arg.def.annotation.as_deref() {
            Some(Expr::Name(n)) => n.id.as_str() == exp_ty,
            _ => false,
        };
        if !ok {
            return Err(FrontendError::new(
                format!(
                    "`scan` parameter #{} (`{}`) must be annotated as `{exp_ty}`",
                    idx + 1,
                    arg.def.arg
                ),
                Some(lines.span(&arg.def)),
            ));
        }
    }
    let dt_arg = &func.args.args[3];
    let dt_ok = match dt_arg.def.annotation.as_deref() {
        Some(Expr::Name(n)) => n.id.as_str() == "int" || n.id.as_str() == "i32",
        _ => false,
    };
    if !dt_ok {
        return Err(FrontendError::new(
            format!(
                "`scan` parameter #4 (`{}`) must be annotated as `int` or `i32`",
                dt_arg.def.arg
            ),
            Some(lines.span(&dt_arg.def)),
        ));
    }

    Ok(ScanFn {
        inp_param: func.args.args[0].def.arg.to_string(),
        st_param: func.args.args[1].def.arg.to_string(),
        out_param: func.args.args[2].def.arg.to_string(),
        dt_param: dt_arg.def.arg.to_string(),
        body: func.body.clone(),
    })
}

fn parse_helper_fn(
    func: &ast::StmtFunctionDef,
    enum_by_name: &HashMap<String, EnumId>,
    lines: &LineIndex,
) -> Result<HelperFn, FrontendError> {
    if !func.args.posonlyargs.is_empty()
        || !func.args.kwonlyargs.is_empty()
        || func.args.vararg.is_some()
        || func.args.kwarg.is_some()
    {
        return Err(FrontendError::new(
            format!(
                "helper `{}`: only positional scalar/Enum parameters are supported",
                func.name
            ),
            Some(lines.span(func)),
        ));
    }
    let mut params = Vec::with_capacity(func.args.args.len());
    for arg in &func.args.args {
        let Some(ann) = arg.def.annotation.as_deref() else {
            return Err(FrontendError::new(
                format!(
                    "helper `{}` parameter `{}` must have a type annotation",
                    func.name, arg.def.arg
                ),
                Some(lines.span(&arg.def)),
            ));
        };
        let ty = parse_scalar_type(ann, enum_by_name, lines)?;
        params.push((arg.def.arg.to_string(), ty));
    }
    let Some(ret_ann) = func.returns.as_deref() else {
        return Err(FrontendError::new(
            format!(
                "helper `{}` must have a scalar/Enum return type annotation",
                func.name
            ),
            Some(lines.span(func)),
        ));
    };
    let ret_ty = parse_scalar_type(ret_ann, enum_by_name, lines)?;
    Ok(HelperFn {
        name: func.name.to_string(),
        params,
        ret_ty,
        body: func.body.clone(),
        span: lines.span(func),
    })
}

pub(crate) fn eval_const_expr(
    expr: &Expr,
    consts: &HashMap<String, ConstVal>,
    enum_by_name: &HashMap<String, EnumId>,
    enum_variants: &HashMap<(EnumId, String), u32>,
    lines: &LineIndex,
) -> Result<ConstVal, FrontendError> {
    match expr {
        Expr::Constant(c) => match &c.value {
            Constant::Bool(b) => Ok(ConstVal::Bool(*b)),
            Constant::Int(bi) => {
                let s = bi.to_string();
                let v = s.parse::<i128>().map_err(|_| {
                    FrontendError::new(
                        format!("integer literal `{s}` out of supported range"),
                        Some(lines.span(expr)),
                    )
                })?;
                Ok(ConstVal::UntypedInt(v))
            }
            Constant::Float(_) => Err(FrontendError::new(
                "rejected for determinism: `float` literals are forbidden",
                Some(lines.span(expr)),
            )),
            Constant::Str(_) => Err(FrontendError::new(
                "rejected for determinism: `str` values are forbidden",
                Some(lines.span(expr)),
            )),
            _ => Err(FrontendError::new(
                "rejected for determinism: unsupported constant literal",
                Some(lines.span(expr)),
            )),
        },
        Expr::UnaryOp(u) => {
            let inner = eval_const_expr(&u.operand, consts, enum_by_name, enum_variants, lines)?;
            match (u.op, inner) {
                (ast::UnaryOp::USub, ConstVal::UntypedInt(v)) => Ok(ConstVal::UntypedInt(-v)),
                (ast::UnaryOp::UAdd, ConstVal::UntypedInt(v)) => Ok(ConstVal::UntypedInt(v)),
                (ast::UnaryOp::Not, ConstVal::Bool(b)) => Ok(ConstVal::Bool(!b)),
                _ => Err(FrontendError::new(
                    "unsupported unary operation in constant expression",
                    Some(lines.span(expr)),
                )),
            }
        }
        Expr::Name(n) => consts.get(n.id.as_str()).cloned().ok_or_else(|| {
            FrontendError::new(
                format!("unknown constant `{}`", n.id),
                Some(lines.span(expr)),
            )
        }),
        Expr::Attribute(attr) => {
            if let Expr::Name(base) = attr.value.as_ref()
                && let Some(&eid) = enum_by_name.get(base.id.as_str())
            {
                if let Some(&idx) = enum_variants.get(&(eid, attr.attr.to_string())) {
                    return Ok(ConstVal::Typed(Val::Enum(eid, idx)));
                }
                return Err(FrontendError::new(
                    format!("unknown Enum variant `{}.{}`", base.id, attr.attr),
                    Some(lines.span(expr)),
                ));
            }
            Err(FrontendError::new(
                "unsupported attribute in constant expression",
                Some(lines.span(expr)),
            ))
        }
        Expr::Call(call) => {
            if let Expr::Name(n) = call.func.as_ref() {
                if n.id.as_str() == "field"
                    && let Some(kw) = call
                        .keywords
                        .iter()
                        .find(|kw| kw.arg.as_deref() == Some("default"))
                {
                    return eval_const_expr(&kw.value, consts, enum_by_name, enum_variants, lines);
                }
                let target_ty = match n.id.as_str() {
                    "i16" => Some(Type::I16),
                    "u16" => Some(Type::U16),
                    "i32" => Some(Type::I32),
                    "u32" => Some(Type::U32),
                    _ => None,
                };
                if let Some(ty) = target_ty {
                    if call.args.len() != 1 || !call.keywords.is_empty() {
                        return Err(FrontendError::new(
                            format!("cast `{}(...)` expects 1 positional argument", n.id),
                            Some(lines.span(expr)),
                        ));
                    }
                    let inner =
                        eval_const_expr(&call.args[0], consts, enum_by_name, enum_variants, lines)?;
                    let v = coerce_const_to_type(inner, ty, lines.span(expr))?;
                    return Ok(ConstVal::Typed(v));
                }
            }
            Err(FrontendError::new(
                "unsupported call in constant expression",
                Some(lines.span(expr)),
            ))
        }
        _ => Err(FrontendError::new(
            "expected a compile-time constant expression",
            Some(lines.span(expr)),
        )),
    }
}

pub(crate) fn coerce_const_to_type(
    cv: ConstVal,
    ty: Type,
    span: Span,
) -> Result<Val, FrontendError> {
    match (cv, ty) {
        (ConstVal::Bool(b), Type::Bool) => Ok(Val::Bool(b)),
        (ConstVal::Bool(_), _) => Err(FrontendError::new(
            "type error: cannot use `bool` where an integer or Enum is expected",
            Some(span),
        )),
        (ConstVal::UntypedInt(v), t) if t.is_int() => {
            let (min, max) = t.int_bounds().unwrap();
            if v < min as i128 || v > max as i128 {
                return Err(FrontendError::new(
                    format!("integer literal {v} out of range [{min}, {max}] for {t:?}"),
                    Some(span),
                ));
            }
            Ok(Val::from_i64_wrapping(t, v as i64))
        }
        (ConstVal::UntypedInt(_), _) => Err(FrontendError::new(
            "type error: cannot use integer literal for `bool` or `Enum`",
            Some(span),
        )),
        (ConstVal::Typed(v), t) => {
            if v.ty() == t {
                Ok(v)
            } else {
                Err(FrontendError::new(
                    format!("type error: expected {t:?}, got {:?}", v.ty()),
                    Some(span),
                ))
            }
        }
    }
}
