//! Hand-rolled IEC 61131-3 Structured Text (`.st`) subset frontend (zero external crates).
//! Lowers directly into `ScanMachine` with identical FB and checked-arithmetic semantics.

use std::collections::HashMap;

use crate::frontend::FrontendError;
use crate::ir::{
    BinOp, DomainBound, NodeId, OutputId, ScanMachine, ScanMachineBuilder, Span, StateId, Type, Val,
};

// ============================================================================
// 1. Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Int(i128),
    TimeMs(i32),
    Assign, // :=
    Arrow,  // =>
    Ne,     // <>
    Le,     // <=
    Ge,     // >=
    Eq,     // =
    Lt,     // <
    Gt,     // >
    Plus,   // +
    Minus,  // -
    Star,   // *
    Slash,  // /
    LParen, // (
    RParen, // )
    Colon,  // :
    Semi,   // ;
    Comma,  // ,
    Dot,    // .
    Eof,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokKind,
    span: Span,
}

fn lex(src: &str) -> Result<Vec<Token>, FrontendError> {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1u32;
    let mut col = 1u32;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            if b == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
            continue;
        }
        // Line comment `// ...`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        // Nested block comment `(* ... *)`
        if b == b'(' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start_span = Span { line, col };
            let mut depth = 1usize;
            i += 2;
            col += 2;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'(' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b')' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else {
                    if bytes[i] == b'\n' {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
            }
            if depth > 0 {
                return Err(FrontendError::new(
                    "unterminated `(* ... *)` block comment",
                    Some(start_span),
                ));
            }
            continue;
        }

        let span = Span { line, col };

        // Two-char tokens
        if i + 1 < bytes.len() {
            let two = (b, bytes[i + 1]);
            let kind = match two {
                (b':', b'=') => Some(TokKind::Assign),
                (b'=', b'>') => Some(TokKind::Arrow),
                (b'<', b'>') => Some(TokKind::Ne),
                (b'<', b'=') => Some(TokKind::Le),
                (b'>', b'=') => Some(TokKind::Ge),
                _ => None,
            };
            if let Some(k) = kind {
                tokens.push(Token { kind: k, span });
                i += 2;
                col += 2;
                continue;
            }
        }

        // Single-char tokens
        let single = match b {
            b'=' => Some(TokKind::Eq),
            b'<' => Some(TokKind::Lt),
            b'>' => Some(TokKind::Gt),
            b'+' => Some(TokKind::Plus),
            b'-' => Some(TokKind::Minus),
            b'*' => Some(TokKind::Star),
            b'/' => Some(TokKind::Slash),
            b'(' => Some(TokKind::LParen),
            b')' => Some(TokKind::RParen),
            b':' => Some(TokKind::Colon),
            b';' => Some(TokKind::Semi),
            b',' => Some(TokKind::Comma),
            b'.' => Some(TokKind::Dot),
            _ => None,
        };
        if let Some(k) = single {
            tokens.push(Token { kind: k, span });
            i += 1;
            col += 1;
            continue;
        }

        // Number literal (reject floats like `1.5`)
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            if i < bytes.len() && bytes[i] == b'.' {
                return Err(FrontendError::new(
                    "rejected for determinism: floating-point (`REAL`) literals are forbidden",
                    Some(span),
                ));
            }
            let cleaned: String = src[start..i].chars().filter(|&c| c != '_').collect();
            let val = cleaned.parse::<i128>().map_err(|_| {
                FrontendError::new(format!("invalid integer literal `{cleaned}`"), Some(span))
            })?;
            tokens.push(Token {
                kind: TokKind::Int(val),
                span,
            });
            continue;
        }

        // Identifier or TIME literal (`T#50ms`, `TIME#2s`)
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
                col += 1;
            }
            let word = &src[start..i];
            if i < bytes.len() && bytes[i] == b'#' {
                let upper = word.to_ascii_uppercase();
                if upper == "T" || upper == "TIME" {
                    i += 1;
                    col += 1;
                    let num_start = i;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        i += 1;
                        col += 1;
                    }
                    let num_str = &src[num_start..i];
                    let unit_start = i;
                    while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                        i += 1;
                        col += 1;
                    }
                    let unit = src[unit_start..i].to_ascii_lowercase();
                    let n = num_str.parse::<i64>().map_err(|_| {
                        FrontendError::new(
                            format!("invalid TIME literal `{word}#{num_str}{unit}`"),
                            Some(span),
                        )
                    })?;
                    let ms: i64 = match unit.as_str() {
                        "ms" => n,
                        "s" => n.checked_mul(1000).ok_or_else(|| {
                            FrontendError::new("TIME literal overflows i32 ms", Some(span))
                        })?,
                        _ => {
                            return Err(FrontendError::new(
                                format!("unsupported TIME unit `{unit}` (supported: `ms`, `s`)"),
                                Some(span),
                            ));
                        }
                    };
                    if ms < 0 || ms > i32::MAX as i64 {
                        return Err(FrontendError::new(
                            format!("TIME literal {ms}ms out of non-negative i32 range"),
                            Some(span),
                        ));
                    }
                    tokens.push(Token {
                        kind: TokKind::TimeMs(ms as i32),
                        span,
                    });
                    continue;
                }
            }
            tokens.push(Token {
                kind: TokKind::Ident(word.to_string()),
                span,
            });
            continue;
        }

        return Err(FrontendError::new(
            format!("unexpected character `{}` in ST source", b as char),
            Some(span),
        ));
    }

    tokens.push(Token {
        kind: TokKind::Eof,
        span: Span { line, col },
    });
    Ok(tokens)
}

// ============================================================================
// 2. AST & Parser
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StFbKind {
    Ton,
    Tof,
    Tp,
    Sr,
    Rs,
    RTrig,
    FTrig,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StVarType {
    Scalar(Type),
    Fb(StFbKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VarSection {
    Input,
    Output,
    Var { retain: bool },
}

#[derive(Debug, Clone)]
struct VarDecl {
    name: String,
    section: VarSection,
    ty: StVarType,
    init: Option<StExpr>,
    span: Span,
}

#[derive(Debug, Clone)]
enum StStmt {
    Assign {
        target: String,
        expr: StExpr,
        span: Span,
    },
    FbCall {
        fb_name: String,
        in_args: Vec<(String, StExpr, Span)>,
        out_args: Vec<(String, String, Span)>,
        span: Span,
    },
    If {
        branches: Vec<(StExpr, Vec<StStmt>, Span)>,
        else_body: Vec<StStmt>,
    },
    Return,
}

#[derive(Debug, Clone)]
enum StExpr {
    Bool(bool, Span),
    Int(i128, Span),
    TimeMs(i32, Span),
    Var(String, Span),
    Member {
        base: String,
        field: String,
        span: Span,
    },
    Unary {
        op: StUnaryOp,
        arg: Box<StExpr>,
        span: Span,
    },
    Binary {
        op: StBinOp,
        lhs: Box<StExpr>,
        rhs: Box<StExpr>,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StUnaryOp {
    Not,
    Neg,
    Pos,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StBinOp {
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
}

struct Parser {
    toks: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn new(toks: Vec<Token>) -> Self {
        Self { toks, pos: 0 }
    }

    fn peek(&self) -> &Token {
        &self.toks[self.pos]
    }

    fn peek_next(&self) -> Option<&Token> {
        self.toks.get(self.pos + 1)
    }

    fn advance(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.peek().kind, TokKind::Ident(s) if s.eq_ignore_ascii_case(kw))
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        if self.is_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<Span, FrontendError> {
        if self.is_kw(kw) {
            Ok(self.advance().span)
        } else {
            Err(FrontendError::new(
                format!("expected keyword `{kw}`, found `{:?}`", self.peek().kind),
                Some(self.peek().span),
            ))
        }
    }

    fn expect_kind(&mut self, expected: TokKind, label: &str) -> Result<Span, FrontendError> {
        if self.peek().kind == expected {
            Ok(self.advance().span)
        } else {
            Err(FrontendError::new(
                format!("expected `{label}`, found `{:?}`", self.peek().kind),
                Some(self.peek().span),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), FrontendError> {
        let t = self.advance();
        match t.kind {
            TokKind::Ident(s) => Ok((s, t.span)),
            other => Err(FrontendError::new(
                format!("expected identifier, found `{other:?}`"),
                Some(t.span),
            )),
        }
    }

    fn parse_program(&mut self) -> Result<(Vec<VarDecl>, Vec<StStmt>), FrontendError> {
        self.expect_kw("PROGRAM")?;
        let (_prog_name, _) = self.expect_ident()?;

        let mut decls = Vec::new();
        while self.is_kw("VAR_INPUT") || self.is_kw("VAR_OUTPUT") || self.is_kw("VAR") {
            let section = if self.eat_kw("VAR_INPUT") {
                if self.eat_kw("RETAIN") {
                    return Err(FrontendError::new(
                        "rejected for determinism: `RETAIN` is only allowed on `VAR`, not `VAR_INPUT`",
                        Some(self.peek().span),
                    ));
                }
                VarSection::Input
            } else if self.eat_kw("VAR_OUTPUT") {
                if self.eat_kw("RETAIN") {
                    return Err(FrontendError::new(
                        "rejected for determinism: `RETAIN` is only allowed on `VAR`, not `VAR_OUTPUT`",
                        Some(self.peek().span),
                    ));
                }
                VarSection::Output
            } else {
                self.expect_kw("VAR")?;
                let retain = self.eat_kw("RETAIN");
                VarSection::Var { retain }
            };

            while !self.is_kw("END_VAR") {
                if self.peek().kind == TokKind::Eof {
                    return Err(FrontendError::new(
                        "unterminated `VAR` block (missing `END_VAR`)",
                        Some(self.peek().span),
                    ));
                }
                let (name, span) = self.expect_ident()?;
                self.expect_kind(TokKind::Colon, ":")?;
                let (ty_name, ty_span) = self.expect_ident()?;
                let ty = parse_st_type(&ty_name, ty_span)?;
                let init = if self.peek().kind == TokKind::Assign {
                    self.advance();
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.expect_kind(TokKind::Semi, ";")?;
                decls.push(VarDecl {
                    name,
                    section,
                    ty,
                    init,
                    span,
                });
            }
            self.expect_kw("END_VAR")?;
        }

        let body = self.parse_stmt_list(&["END_PROGRAM"])?;
        self.expect_kw("END_PROGRAM")?;
        if self.peek().kind != TokKind::Eof {
            return Err(FrontendError::new(
                format!(
                    "unexpected trailing token `{:?}` after `END_PROGRAM`",
                    self.peek().kind
                ),
                Some(self.peek().span),
            ));
        }
        Ok((decls, body))
    }

    fn parse_stmt_list(&mut self, terminators: &[&str]) -> Result<Vec<StStmt>, FrontendError> {
        let mut stmts = Vec::new();
        while self.peek().kind != TokKind::Eof && !terminators.iter().any(|kw| self.is_kw(kw)) {
            stmts.push(self.parse_stmt()?);
        }
        Ok(stmts)
    }

    fn parse_stmt(&mut self) -> Result<StStmt, FrontendError> {
        let span = self.peek().span;
        if self.is_kw("IF") {
            self.advance();
            let mut branches = Vec::new();
            let cond = self.parse_expr()?;
            self.expect_kw("THEN")?;
            let body = self.parse_stmt_list(&["ELSIF", "ELSE", "END_IF"])?;
            branches.push((cond, body, span));

            while self.is_kw("ELSIF") {
                let es = self.advance().span;
                let econd = self.parse_expr()?;
                self.expect_kw("THEN")?;
                let ebody = self.parse_stmt_list(&["ELSIF", "ELSE", "END_IF"])?;
                branches.push((econd, ebody, es));
            }

            let else_body = if self.eat_kw("ELSE") {
                self.parse_stmt_list(&["END_IF"])?
            } else {
                Vec::new()
            };
            self.expect_kw("END_IF")?;
            self.expect_kind(TokKind::Semi, ";")?;
            return Ok(StStmt::If {
                branches,
                else_body,
            });
        }

        if self.eat_kw("RETURN") {
            self.expect_kind(TokKind::Semi, ";")?;
            return Ok(StStmt::Return);
        }

        if self.is_kw("WHILE") || self.is_kw("REPEAT") {
            return Err(FrontendError::new(
                "rejected for determinism: `WHILE`/`REPEAT` loops are forbidden in ST subset",
                Some(span),
            ));
        }

        let (ident, id_span) = self.expect_ident()?;
        match self.peek().kind {
            TokKind::Assign => {
                self.advance();
                let expr = self.parse_expr()?;
                self.expect_kind(TokKind::Semi, ";")?;
                Ok(StStmt::Assign {
                    target: ident,
                    expr,
                    span: id_span,
                })
            }
            TokKind::Dot => {
                // Reject external writes like `MyTimer.Q := TRUE;`
                self.advance();
                let (member, _) = self.expect_ident()?;
                Err(FrontendError::new(
                    format!(
                        "cannot write directly to FB member `{ident}.{member}` (call `{ident}(...)` instead)"
                    ),
                    Some(id_span),
                ))
            }
            TokKind::LParen => {
                self.advance();
                let mut in_args = Vec::new();
                let mut out_args = Vec::new();
                while self.peek().kind != TokKind::RParen {
                    let (param, pspan) = self.expect_ident()?;
                    if self.peek().kind == TokKind::Assign {
                        self.advance();
                        let val = self.parse_expr()?;
                        in_args.push((param, val, pspan));
                    } else if self.peek().kind == TokKind::Arrow {
                        self.advance();
                        let (out_var, _) = self.expect_ident()?;
                        out_args.push((param, out_var, pspan));
                    } else {
                        return Err(FrontendError::new(
                            format!("expected `:=` or `=>` after FB parameter `{param}`"),
                            Some(self.peek().span),
                        ));
                    }
                    if self.peek().kind == TokKind::Comma {
                        self.advance();
                    } else {
                        break;
                    }
                }
                self.expect_kind(TokKind::RParen, ")")?;
                self.expect_kind(TokKind::Semi, ";")?;
                Ok(StStmt::FbCall {
                    fb_name: ident,
                    in_args,
                    out_args,
                    span: id_span,
                })
            }
            _ => Err(FrontendError::new(
                format!("expected `:=` or `(` after `{ident}`"),
                Some(self.peek().span),
            )),
        }
    }

    fn parse_expr(&mut self) -> Result<StExpr, FrontendError> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<StExpr, FrontendError> {
        let mut lhs = self.parse_and()?;
        while self.is_kw("OR") {
            let span = self.advance().span;
            let rhs = self.parse_and()?;
            lhs = StExpr::Binary {
                op: StBinOp::Or,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<StExpr, FrontendError> {
        let mut lhs = self.parse_cmp()?;
        while self.is_kw("AND") {
            let span = self.advance().span;
            let rhs = self.parse_cmp()?;
            lhs = StExpr::Binary {
                op: StBinOp::And,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<StExpr, FrontendError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek().kind {
                TokKind::Eq => StBinOp::Eq,
                TokKind::Ne => StBinOp::Ne,
                TokKind::Lt => StBinOp::Lt,
                TokKind::Le => StBinOp::Le,
                TokKind::Gt => StBinOp::Gt,
                TokKind::Ge => StBinOp::Ge,
                _ => break,
            };
            let span = self.advance().span;
            let rhs = self.parse_add()?;
            lhs = StExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<StExpr, FrontendError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek().kind {
                TokKind::Plus => StBinOp::Add,
                TokKind::Minus => StBinOp::Sub,
                _ => break,
            };
            let span = self.advance().span;
            let rhs = self.parse_mul()?;
            lhs = StExpr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<StExpr, FrontendError> {
        let mut lhs = self.parse_unary()?;
        loop {
            if self.peek().kind == TokKind::Star {
                let span = self.advance().span;
                let rhs = self.parse_unary()?;
                lhs = StExpr::Binary {
                    op: StBinOp::Mul,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    span,
                };
            } else if self.peek().kind == TokKind::Slash || self.is_kw("MOD") {
                let span = self.peek().span;
                return Err(FrontendError::new(
                    "rejected in ST subset: `/` and `MOD` are forbidden to prevent IEC truncated vs Python floored division divergence",
                    Some(span),
                ));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<StExpr, FrontendError> {
        if self.is_kw("NOT") {
            let span = self.advance().span;
            let arg = self.parse_unary()?;
            return Ok(StExpr::Unary {
                op: StUnaryOp::Not,
                arg: Box::new(arg),
                span,
            });
        }
        if self.peek().kind == TokKind::Minus {
            let span = self.advance().span;
            let arg = self.parse_unary()?;
            return Ok(StExpr::Unary {
                op: StUnaryOp::Neg,
                arg: Box::new(arg),
                span,
            });
        }
        if self.peek().kind == TokKind::Plus {
            let span = self.advance().span;
            let arg = self.parse_unary()?;
            return Ok(StExpr::Unary {
                op: StUnaryOp::Pos,
                arg: Box::new(arg),
                span,
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<StExpr, FrontendError> {
        let t = self.advance();
        match t.kind {
            TokKind::Int(v) => Ok(StExpr::Int(v, t.span)),
            TokKind::TimeMs(ms) => Ok(StExpr::TimeMs(ms, t.span)),
            TokKind::LParen => {
                let inner = self.parse_expr()?;
                self.expect_kind(TokKind::RParen, ")")?;
                Ok(inner)
            }
            TokKind::Ident(s) => {
                if s.eq_ignore_ascii_case("TRUE") {
                    return Ok(StExpr::Bool(true, t.span));
                }
                if s.eq_ignore_ascii_case("FALSE") {
                    return Ok(StExpr::Bool(false, t.span));
                }
                if self.peek().kind == TokKind::Dot {
                    self.advance();
                    let (field, _) = self.expect_ident()?;
                    return Ok(StExpr::Member {
                        base: s,
                        field,
                        span: t.span,
                    });
                }
                // Check for unsupported function call inside expression
                if self.peek().kind == TokKind::LParen && self.peek_next().is_some() {
                    return Err(FrontendError::new(
                        format!("unsupported call `{s}(...)` inside ST expression"),
                        Some(t.span),
                    ));
                }
                Ok(StExpr::Var(s, t.span))
            }
            other => Err(FrontendError::new(
                format!("unexpected token `{other:?}` in ST expression"),
                Some(t.span),
            )),
        }
    }
}

fn parse_st_type(name: &str, span: Span) -> Result<StVarType, FrontendError> {
    match name.to_ascii_uppercase().as_str() {
        "BOOL" => Ok(StVarType::Scalar(Type::Bool)),
        "INT" => Ok(StVarType::Scalar(Type::I16)),
        "UINT" => Ok(StVarType::Scalar(Type::U16)),
        "DINT" => Ok(StVarType::Scalar(Type::I32)),
        "UDINT" => Ok(StVarType::Scalar(Type::U32)),
        "TON" => Ok(StVarType::Fb(StFbKind::Ton)),
        "TOF" => Ok(StVarType::Fb(StFbKind::Tof)),
        "TP" => Ok(StVarType::Fb(StFbKind::Tp)),
        "SR" => Ok(StVarType::Fb(StFbKind::Sr)),
        "RS" => Ok(StVarType::Fb(StFbKind::Rs)),
        "R_TRIG" => Ok(StVarType::Fb(StFbKind::RTrig)),
        "F_TRIG" => Ok(StVarType::Fb(StFbKind::FTrig)),
        "REAL" | "LREAL" | "ARRAY" | "STRUCT" | "STRING" => Err(FrontendError::new(
            format!("rejected for determinism: ST type `{name}` is forbidden in v1"),
            Some(span),
        )),
        _ => Err(FrontendError::new(
            format!("unknown ST type `{name}`"),
            Some(span),
        )),
    }
}

// ============================================================================
// 3. Lowering to ScanMachine
// ============================================================================

#[derive(Debug, Clone)]
enum StFbLayout {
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
enum VarSlot {
    Input(crate::ir::InputId),
    Output(OutputId),
    State(StateId),
    Fb(StFbLayout),
}

#[derive(Debug, Clone, Copy)]
enum LowerVal {
    UntypedInt(i128, Span),
    Node(NodeId),
}

fn collect_timer_pts(
    stmts: &[StStmt],
    timer_kinds: &HashMap<String, StFbKind>,
    pts: &mut HashMap<String, i32>,
) -> Result<(), FrontendError> {
    for stmt in stmts {
        match stmt {
            StStmt::FbCall {
                fb_name,
                in_args,
                span,
                ..
            } => {
                let key = fb_name.to_ascii_lowercase();
                if matches!(
                    timer_kinds.get(&key),
                    Some(StFbKind::Ton | StFbKind::Tof | StFbKind::Tp)
                ) {
                    let pt_arg = in_args
                        .iter()
                        .find(|(p, _, _)| p.eq_ignore_ascii_case("PT"))
                        .ok_or_else(|| {
                            FrontendError::new(
                                format!("timer call `{fb_name}(...)` must specify compile-time `PT := ...`"),
                                Some(*span),
                            )
                        })?;
                    let pt_ms = eval_const_pt(&pt_arg.1)?;
                    if let Some(&prev_pt) = pts.get(&key) {
                        if prev_pt != pt_ms {
                            return Err(FrontendError::new(
                                format!(
                                    "conflicting `PT` values on timer `{fb_name}`: {prev_pt}ms vs {pt_ms}ms"
                                ),
                                Some(pt_arg.2),
                            ));
                        }
                    } else {
                        pts.insert(key, pt_ms);
                    }
                }
            }
            StStmt::If {
                branches,
                else_body,
                ..
            } => {
                for (_, body, _) in branches {
                    collect_timer_pts(body, timer_kinds, pts)?;
                }
                collect_timer_pts(else_body, timer_kinds, pts)?;
            }
            StStmt::Assign { .. } | StStmt::Return => {}
        }
    }
    Ok(())
}

fn eval_const_pt(expr: &StExpr) -> Result<i32, FrontendError> {
    match *expr {
        StExpr::TimeMs(ms, _) => Ok(ms),
        StExpr::Int(v, span) => {
            if v < 0 || v > i32::MAX as i128 {
                Err(FrontendError::new(
                    format!("timer `PT` {v} out of non-negative i32 range"),
                    Some(span),
                ))
            } else {
                Ok(v as i32)
            }
        }
        StExpr::Unary {
            op: StUnaryOp::Pos,
            ref arg,
            ..
        } => eval_const_pt(arg),
        _ => Err(FrontendError::new(
            "timer `PT` must be a compile-time constant (`T#50ms`, `T#2s`, or non-negative integer literal)",
            Some(expr_span(expr)),
        )),
    }
}

fn eval_const_init(expr: &StExpr, ty: Type) -> Result<Val, FrontendError> {
    let span = expr_span(expr);
    match (expr, ty) {
        (StExpr::Bool(b, _), Type::Bool) => Ok(Val::Bool(*b)),
        (StExpr::Int(v, _), t) if t.is_int() => {
            let (min, max) = t.int_bounds().unwrap();
            if *v < min as i128 || *v > max as i128 {
                return Err(FrontendError::new(
                    format!("initializer {v} out of range [{min}, {max}] for {t:?}"),
                    Some(span),
                ));
            }
            Ok(Val::from_i64_wrapping(t, *v as i64))
        }
        (
            StExpr::Unary {
                op: StUnaryOp::Neg,
                arg,
                ..
            },
            t,
        ) if t.is_int() => {
            if let StExpr::Int(v, _) = **arg {
                let nv = -v;
                let (min, max) = t.int_bounds().unwrap();
                if nv < min as i128 || nv > max as i128 {
                    return Err(FrontendError::new(
                        format!("initializer {nv} out of range [{min}, {max}] for {t:?}"),
                        Some(span),
                    ));
                }
                return Ok(Val::from_i64_wrapping(t, nv as i64));
            }
            Err(FrontendError::new(
                "variable initializer must be a compile-time constant",
                Some(span),
            ))
        }
        _ => Err(FrontendError::new(
            format!("invalid constant initializer for type {ty:?}"),
            Some(span),
        )),
    }
}

fn expr_span(expr: &StExpr) -> Span {
    match expr {
        StExpr::Bool(_, s)
        | StExpr::Int(_, s)
        | StExpr::TimeMs(_, s)
        | StExpr::Var(_, s)
        | StExpr::Member { span: s, .. }
        | StExpr::Unary { span: s, .. }
        | StExpr::Binary { span: s, .. } => *s,
    }
}

/// Compile an IEC 61131-3 Structured Text (`.st`) program into a flat `ScanMachine`.
pub fn compile_st(src: &str, _filename: &str) -> Result<ScanMachine, FrontendError> {
    let toks = lex(src)?;
    let mut parser = Parser::new(toks);
    let (decls, body) = parser.parse_program()?;

    // Collect timer kinds & pre-extract constant PT values from FB calls
    let mut timer_kinds = HashMap::new();
    for d in &decls {
        if let StVarType::Fb(k) = d.ty {
            timer_kinds.insert(d.name.to_ascii_lowercase(), k);
        }
    }
    let mut timer_pts = HashMap::new();
    collect_timer_pts(&body, &timer_kinds, &mut timer_pts)?;

    let mut b = ScanMachineBuilder::new();
    let mut vars: HashMap<String, VarSlot> = HashMap::new();

    for d in decls {
        let key = d.name.to_ascii_lowercase();
        if vars.contains_key(&key) {
            return Err(FrontendError::new(
                format!(
                    "duplicate variable `{}` (ST identifiers are case-insensitive)",
                    d.name
                ),
                Some(d.span),
            ));
        }
        match (d.section, d.ty) {
            (VarSection::Input, StVarType::Scalar(ty)) => {
                let def = match &d.init {
                    Some(e) => eval_const_init(e, ty)?,
                    None => ty.default_val(),
                };
                let id = b.add_input(d.name, ty, def);
                vars.insert(key, VarSlot::Input(id));
            }
            (VarSection::Output, StVarType::Scalar(ty)) => {
                let def = match &d.init {
                    Some(e) => eval_const_init(e, ty)?,
                    None => ty.default_val(),
                };
                let id = b.add_output(d.name, ty, def);
                vars.insert(key, VarSlot::Output(id));
            }
            (VarSection::Input | VarSection::Output, StVarType::Fb(_)) => {
                return Err(FrontendError::new(
                    format!(
                        "function block `{}` is only allowed in `VAR` or `VAR RETAIN`",
                        d.name
                    ),
                    Some(d.span),
                ));
            }
            (VarSection::Var { retain }, StVarType::Scalar(ty)) => {
                let init = match &d.init {
                    Some(e) => eval_const_init(e, ty)?,
                    None => ty.default_val(),
                };
                let sid = b.add_state(format!("st.{}", d.name), ty, init, retain, false, vec![]);
                vars.insert(key, VarSlot::State(sid));
            }
            (VarSection::Var { retain }, StVarType::Fb(kind)) => {
                let pt = timer_pts.get(&key).copied().unwrap_or(0);
                let layout = alloc_st_fb(&mut b, &d.name, kind, pt, retain);
                vars.insert(key, VarSlot::Fb(layout));
            }
        }
    }

    let cur_state: Vec<NodeId> = (0..b.state.len())
        .map(|i| b.state(StateId(i as u32)))
        .collect();
    let cur_outputs: Vec<NodeId> = (0..b.outputs.len())
        .map(|i| b.output_prev(OutputId(i as u32)))
        .collect();
    let returned = b.bool_const(false);
    let true_n = b.bool_const(true);

    let mut lowerer = StLowerer {
        b,
        vars,
        cur_state,
        cur_outputs,
        returned,
    };

    lowerer.lower_block(&body, true_n)?;
    Ok(lowerer.b.build(lowerer.cur_state, lowerer.cur_outputs))
}

fn alloc_st_fb(
    b: &mut ScanMachineBuilder,
    name: &str,
    kind: StFbKind,
    pt_ms: i32,
    retain: bool,
) -> StFbLayout {
    let et_bounds = vec![DomainBound::IntRange {
        min: 0,
        max: pt_ms as i64,
    }];
    match kind {
        StFbKind::Ton => StFbLayout::Ton {
            pt_ms,
            et: b.add_state(
                format!("st.{name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                et_bounds,
            ),
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            was_in: b.add_state(
                format!("st.{name}.was_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::Tof => StFbLayout::Tof {
            pt_ms,
            et: b.add_state(
                format!("st.{name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                et_bounds,
            ),
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            armed: b.add_state(
                format!("st.{name}.armed"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            was_in: b.add_state(
                format!("st.{name}.was_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::Tp => StFbLayout::Tp {
            pt_ms,
            et: b.add_state(
                format!("st.{name}.et"),
                Type::I32,
                Val::I32(0),
                retain,
                false,
                et_bounds,
            ),
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            active: b.add_state(
                format!("st.{name}.active"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            prev_in: b.add_state(
                format!("st.{name}.prev_in"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::Sr => StFbLayout::Sr {
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::Rs => StFbLayout::Rs {
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::RTrig => StFbLayout::RTrig {
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            prev: b.add_state(
                format!("st.{name}.prev"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
        StFbKind::FTrig => StFbLayout::FTrig {
            q: b.add_state(
                format!("st.{name}.q"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
            prev: b.add_state(
                format!("st.{name}.prev"),
                Type::Bool,
                Val::Bool(false),
                retain,
                false,
                vec![],
            ),
        },
    }
}

struct StLowerer {
    b: ScanMachineBuilder,
    vars: HashMap<String, VarSlot>,
    cur_state: Vec<NodeId>,
    cur_outputs: Vec<NodeId>,
    returned: NodeId,
}

impl StLowerer {
    fn eff_guard(&mut self, block_guard: NodeId) -> NodeId {
        let not_ret = self.b.not(self.returned);
        self.b.and(block_guard, not_ret)
    }

    fn lower_block(&mut self, stmts: &[StStmt], block_guard: NodeId) -> Result<(), FrontendError> {
        for s in stmts {
            let g = self.eff_guard(block_guard);
            self.lower_stmt(s, g)?;
        }
        Ok(())
    }

    fn assign_var(
        &mut self,
        name: &str,
        val: NodeId,
        guard: NodeId,
        span: Span,
    ) -> Result<(), FrontendError> {
        let key = name.to_ascii_lowercase();
        let slot = self.vars.get(&key).cloned().ok_or_else(|| {
            FrontendError::new(format!("undefined ST variable `{name}`"), Some(span))
        })?;
        match slot {
            VarSlot::Input(_) => Err(FrontendError::new(
                format!("cannot write to `VAR_INPUT` `{name}`"),
                Some(span),
            )),
            VarSlot::Fb(_) => Err(FrontendError::new(
                format!("cannot assign directly to function block `{name}`"),
                Some(span),
            )),
            VarSlot::Output(oid) => {
                let ty = self.b.outputs[oid.0 as usize].ty;
                if self.b.node_type(val) != ty {
                    return Err(FrontendError::new(
                        format!(
                            "type mismatch assigning to `{name}`: expected {ty:?}, got {:?}",
                            self.b.node_type(val)
                        ),
                        Some(span),
                    ));
                }
                let prev = self.cur_outputs[oid.0 as usize];
                self.cur_outputs[oid.0 as usize] = self.b.ite(guard, val, prev);
                Ok(())
            }
            VarSlot::State(sid) => {
                let ty = self.b.state[sid.0 as usize].ty;
                if self.b.node_type(val) != ty {
                    return Err(FrontendError::new(
                        format!(
                            "type mismatch assigning to `{name}`: expected {ty:?}, got {:?}",
                            self.b.node_type(val)
                        ),
                        Some(span),
                    ));
                }
                let prev = self.cur_state[sid.0 as usize];
                self.cur_state[sid.0 as usize] = self.b.ite(guard, val, prev);
                Ok(())
            }
        }
    }

    fn lower_stmt(&mut self, stmt: &StStmt, guard: NodeId) -> Result<(), FrontendError> {
        match stmt {
            StStmt::Return => {
                self.returned = self.b.or(self.returned, guard);
                Ok(())
            }
            StStmt::Assign { target, expr, span } => {
                let key = target.to_ascii_lowercase();
                let target_ty = match self.vars.get(&key) {
                    Some(VarSlot::Output(oid)) => Some(self.b.outputs[oid.0 as usize].ty),
                    Some(VarSlot::State(sid)) => Some(self.b.state[sid.0 as usize].ty),
                    Some(VarSlot::Input(_)) => {
                        return Err(FrontendError::new(
                            format!("cannot write to `VAR_INPUT` `{target}`"),
                            Some(*span),
                        ));
                    }
                    Some(VarSlot::Fb(_)) => {
                        return Err(FrontendError::new(
                            format!("cannot assign directly to function block `{target}`"),
                            Some(*span),
                        ));
                    }
                    None => {
                        return Err(FrontendError::new(
                            format!("undefined ST variable `{target}`"),
                            Some(*span),
                        ));
                    }
                };
                let val = self.lower_expr_typed(expr, guard, target_ty.unwrap())?;
                self.assign_var(target, val, guard, *span)
            }
            StStmt::If {
                branches,
                else_body,
                ..
            } => self.lower_if_chain(branches, else_body, guard),
            StStmt::FbCall {
                fb_name,
                in_args,
                out_args,
                span,
            } => self.lower_fb_call(fb_name, in_args, out_args, guard, *span),
        }
    }

    fn lower_if_chain(
        &mut self,
        branches: &[(StExpr, Vec<StStmt>, Span)],
        else_body: &[StStmt],
        guard: NodeId,
    ) -> Result<(), FrontendError> {
        if branches.is_empty() {
            return self.lower_block(else_body, guard);
        }
        let (ref cond_expr, ref then_body, _) = branches[0];
        let cond = self.lower_bool(cond_expr, guard)?;
        let then_g = self.b.and(guard, cond);
        let not_cond = self.b.not(cond);
        let else_g = self.b.and(guard, not_cond);

        let before_state = self.cur_state.clone();
        let before_outputs = self.cur_outputs.clone();
        let before_ret = self.returned;

        self.lower_block(then_body, then_g)?;
        let then_state = self.cur_state.clone();
        let then_outputs = self.cur_outputs.clone();
        let then_ret = self.returned;

        self.cur_state = before_state;
        self.cur_outputs = before_outputs;
        self.returned = before_ret;

        self.lower_if_chain(&branches[1..], else_body, else_g)?;

        for i in 0..self.cur_state.len() {
            self.cur_state[i] = self.b.ite(cond, then_state[i], self.cur_state[i]);
        }
        for i in 0..self.cur_outputs.len() {
            self.cur_outputs[i] = self.b.ite(cond, then_outputs[i], self.cur_outputs[i]);
        }
        self.returned = self.b.ite(cond, then_ret, self.returned);
        Ok(())
    }

    fn find_bool_arg(
        &mut self,
        fb_name: &str,
        in_args: &[(String, StExpr, Span)],
        param: &str,
        guard: NodeId,
        span: Span,
    ) -> Result<NodeId, FrontendError> {
        let (_, expr, _) = in_args
            .iter()
            .find(|(p, _, _)| p.eq_ignore_ascii_case(param))
            .ok_or_else(|| {
                FrontendError::new(
                    format!("FB call `{fb_name}(...)` missing required parameter `{param} := ...`"),
                    Some(span),
                )
            })?;
        self.lower_bool(expr, guard)
    }

    fn lower_fb_call(
        &mut self,
        fb_name: &str,
        in_args: &[(String, StExpr, Span)],
        out_args: &[(String, String, Span)],
        guard: NodeId,
        span: Span,
    ) -> Result<(), FrontendError> {
        let key = fb_name.to_ascii_lowercase();
        let layout = match self.vars.get(&key) {
            Some(VarSlot::Fb(l)) => l.clone(),
            _ => {
                return Err(FrontendError::new(
                    format!("`{fb_name}` is not a declared function block"),
                    Some(span),
                ));
            }
        };

        let zero = self.b.i32_const(0);
        let false_n = self.b.bool_const(false);
        let true_n = self.b.bool_const(true);

        let (q_node, et_node): (NodeId, Option<NodeId>) = match layout {
            StFbLayout::Ton {
                pt_ms,
                et,
                q,
                was_in,
            } => {
                let inp = self.find_bool_arg(fb_name, in_args, "IN", guard, span)?;
                let dt = self.b.dt();
                let pt = self.b.i32_const(pt_ms);
                let cur_et = self.cur_state[et.0 as usize];
                let cur_q = self.cur_state[q.0 as usize];
                let cur_was_in = self.cur_state[was_in.0 as usize];

                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let next_et_held = self.b.ite(sat, pt, sum);
                let q_held = self.b.binary(BinOp::Ge, next_et_held, pt);
                let q_rise = self.b.bool_const(pt_ms == 0);

                let et_in = self.b.ite(cur_was_in, next_et_held, zero);
                let q_in = self.b.ite(cur_was_in, q_held, q_rise);
                let new_et = self.b.ite(inp, et_in, zero);
                let new_q = self.b.ite(inp, q_in, false_n);

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[was_in.0 as usize] = self.b.ite(guard, inp, cur_was_in);
                (
                    self.cur_state[q.0 as usize],
                    Some(self.cur_state[et.0 as usize]),
                )
            }
            StFbLayout::Tof {
                pt_ms,
                et,
                q,
                armed,
                was_in,
            } => {
                let inp = self.find_bool_arg(fb_name, in_args, "IN", guard, span)?;
                let dt = self.b.dt();
                let pt = self.b.i32_const(pt_ms);
                let pt_gt_0 = self.b.bool_const(pt_ms > 0);
                let cur_et = self.cur_state[et.0 as usize];
                let cur_q = self.cur_state[q.0 as usize];
                let cur_armed = self.cur_state[armed.0 as usize];
                let cur_was_in = self.cur_state[was_in.0 as usize];

                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let et_run = self.b.ite(sat, pt, sum);
                let still = self.b.binary(BinOp::Lt, et_run, pt);

                let et_not_was = self.b.ite(cur_armed, et_run, cur_et);
                let q_not_was = self.b.ite(cur_armed, still, false_n);
                let armed_not_was = self.b.ite(cur_armed, still, false_n);

                let et_off = self.b.ite(cur_was_in, zero, et_not_was);
                let q_off = self.b.ite(cur_was_in, pt_gt_0, q_not_was);
                let armed_off = self.b.ite(cur_was_in, pt_gt_0, armed_not_was);

                let new_et = self.b.ite(inp, zero, et_off);
                let new_q = self.b.ite(inp, true_n, q_off);
                let new_armed = self.b.ite(inp, true_n, armed_off);

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[armed.0 as usize] = self.b.ite(guard, new_armed, cur_armed);
                self.cur_state[was_in.0 as usize] = self.b.ite(guard, inp, cur_was_in);
                (
                    self.cur_state[q.0 as usize],
                    Some(self.cur_state[et.0 as usize]),
                )
            }
            StFbLayout::Tp {
                pt_ms,
                et,
                q,
                active,
                prev_in,
            } => {
                let inp = self.find_bool_arg(fb_name, in_args, "IN", guard, span)?;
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

                let rem = self.b.binary(BinOp::Sub, pt, cur_et);
                let sat = self.b.binary(BinOp::Ge, dt, rem);
                let sum = self.b.binary(BinOp::Add, cur_et, dt);
                let et_act = self.b.ite(sat, pt, sum);
                let expired = self.b.binary(BinOp::Ge, et_act, pt);
                let q_act = self.b.not(expired);
                let et_idle = self.b.ite(inp, cur_et, zero);

                let et_no_trig = self.b.ite(cur_active, et_act, et_idle);
                let q_no_trig = self.b.ite(cur_active, q_act, false_n);
                let active_no_trig = self.b.ite(cur_active, q_act, false_n);

                let new_et = self.b.ite(trigger, zero, et_no_trig);
                let new_q = self.b.ite(trigger, pt_gt_0, q_no_trig);
                let new_active = self.b.ite(trigger, pt_gt_0, active_no_trig);

                self.cur_state[et.0 as usize] = self.b.ite(guard, new_et, cur_et);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[active.0 as usize] = self.b.ite(guard, new_active, cur_active);
                self.cur_state[prev_in.0 as usize] = self.b.ite(guard, inp, cur_prev_in);
                (
                    self.cur_state[q.0 as usize],
                    Some(self.cur_state[et.0 as usize]),
                )
            }
            StFbLayout::Sr { q } => {
                let s1 = self.find_bool_arg(fb_name, in_args, "S1", guard, span)?;
                let r = self.find_bool_arg(fb_name, in_args, "R", guard, span)?;
                let cur_q = self.cur_state[q.0 as usize];
                let not_r = self.b.not(r);
                let hold = self.b.and(cur_q, not_r);
                let new_q = self.b.or(s1, hold);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                (self.cur_state[q.0 as usize], None)
            }
            StFbLayout::Rs { q } => {
                let s = self.find_bool_arg(fb_name, in_args, "S", guard, span)?;
                let r1 = self.find_bool_arg(fb_name, in_args, "R1", guard, span)?;
                let cur_q = self.cur_state[q.0 as usize];
                let not_r1 = self.b.not(r1);
                let set_or_hold = self.b.or(s, cur_q);
                let new_q = self.b.and(not_r1, set_or_hold);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                (self.cur_state[q.0 as usize], None)
            }
            StFbLayout::RTrig { q, prev } => {
                let clk = self.find_bool_arg(fb_name, in_args, "CLK", guard, span)?;
                let cur_q = self.cur_state[q.0 as usize];
                let cur_prev = self.cur_state[prev.0 as usize];
                let not_prev = self.b.not(cur_prev);
                let new_q = self.b.and(clk, not_prev);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[prev.0 as usize] = self.b.ite(guard, clk, cur_prev);
                (self.cur_state[q.0 as usize], None)
            }
            StFbLayout::FTrig { q, prev } => {
                let clk = self.find_bool_arg(fb_name, in_args, "CLK", guard, span)?;
                let cur_q = self.cur_state[q.0 as usize];
                let cur_prev = self.cur_state[prev.0 as usize];
                let not_clk = self.b.not(clk);
                let new_q = self.b.and(not_clk, cur_prev);
                self.cur_state[q.0 as usize] = self.b.ite(guard, new_q, cur_q);
                self.cur_state[prev.0 as usize] = self.b.ite(guard, clk, cur_prev);
                (self.cur_state[q.0 as usize], None)
            }
        };

        for (param, target, pspan) in out_args {
            if param.eq_ignore_ascii_case("Q") || param.eq_ignore_ascii_case("Q1") {
                self.assign_var(target, q_node, guard, *pspan)?;
            } else if param.eq_ignore_ascii_case("ET") {
                let et_n = et_node.ok_or_else(|| {
                    FrontendError::new(format!("FB `{fb_name}` has no `ET` output"), Some(*pspan))
                })?;
                self.assign_var(target, et_n, guard, *pspan)?;
            } else {
                return Err(FrontendError::new(
                    format!("unknown FB output parameter `{param}` on `{fb_name}`"),
                    Some(*pspan),
                ));
            }
        }
        Ok(())
    }

    fn lower_bool(&mut self, expr: &StExpr, guard: NodeId) -> Result<NodeId, FrontendError> {
        let span = expr_span(expr);
        let n = self.lower_expr_typed(expr, guard, Type::Bool)?;
        if self.b.node_type(n) != Type::Bool {
            return Err(FrontendError::new(
                format!("expected BOOL expression, got {:?}", self.b.node_type(n)),
                Some(span),
            ));
        }
        Ok(n)
    }

    fn lower_expr_typed(
        &mut self,
        expr: &StExpr,
        guard: NodeId,
        expected: Type,
    ) -> Result<NodeId, FrontendError> {
        let span = expr_span(expr);
        let lv = self.lower_expr(expr, guard, Some(expected))?;
        match lv {
            LowerVal::UntypedInt(v, s) => {
                if !expected.is_int() {
                    return Err(FrontendError::new(
                        format!("type error: integer literal cannot be used as {expected:?}"),
                        Some(s),
                    ));
                }
                self.materialize_int(v, expected, s)
            }
            LowerVal::Node(n) => {
                if self.b.node_type(n) != expected {
                    return Err(FrontendError::new(
                        format!(
                            "type error: expected {expected:?}, got {:?}",
                            self.b.node_type(n)
                        ),
                        Some(span),
                    ));
                }
                Ok(n)
            }
        }
    }

    fn materialize_int(&mut self, v: i128, ty: Type, span: Span) -> Result<NodeId, FrontendError> {
        let (min, max) = ty.int_bounds().ok_or_else(|| {
            FrontendError::new(format!("expected int type, got {ty:?}"), Some(span))
        })?;
        if v < min as i128 || v > max as i128 {
            return Err(FrontendError::new(
                format!("integer literal {v} out of range [{min}, {max}] for {ty:?}"),
                Some(span),
            ));
        }
        Ok(self.b.konst(Val::from_i64_wrapping(ty, v as i64)))
    }

    fn unify(
        &mut self,
        lhs: LowerVal,
        rhs: LowerVal,
        hint: Option<Type>,
        span: Span,
    ) -> Result<(NodeId, NodeId), FrontendError> {
        match (lhs, rhs) {
            (LowerVal::Node(l), LowerVal::Node(r)) => {
                if self.b.node_type(l) != self.b.node_type(r) {
                    return Err(FrontendError::new(
                        format!(
                            "mixed operand types {:?} and {:?}",
                            self.b.node_type(l),
                            self.b.node_type(r)
                        ),
                        Some(span),
                    ));
                }
                Ok((l, r))
            }
            (LowerVal::Node(l), LowerVal::UntypedInt(v, s)) => {
                let lt = self.b.node_type(l);
                let r = self.materialize_int(v, lt, s)?;
                Ok((l, r))
            }
            (LowerVal::UntypedInt(v, s), LowerVal::Node(r)) => {
                let rt = self.b.node_type(r);
                let l = self.materialize_int(v, rt, s)?;
                Ok((l, r))
            }
            (LowerVal::UntypedInt(lv, ls), LowerVal::UntypedInt(rv, rs)) => {
                let ty = hint.filter(|t| t.is_int()).unwrap_or(Type::I32);
                let l = self.materialize_int(lv, ty, ls)?;
                let r = self.materialize_int(rv, ty, rs)?;
                Ok((l, r))
            }
        }
    }

    fn lower_expr(
        &mut self,
        expr: &StExpr,
        guard: NodeId,
        hint: Option<Type>,
    ) -> Result<LowerVal, FrontendError> {
        match expr {
            StExpr::Bool(b, _) => Ok(LowerVal::Node(self.b.bool_const(*b))),
            StExpr::Int(v, s) => Ok(LowerVal::UntypedInt(*v, *s)),
            StExpr::TimeMs(ms, _) => Ok(LowerVal::Node(self.b.i32_const(*ms))),
            StExpr::Var(name, span) => {
                let key = name.to_ascii_lowercase();
                match self.vars.get(&key) {
                    Some(VarSlot::Input(id)) => Ok(LowerVal::Node(self.b.input(*id))),
                    Some(VarSlot::Output(id)) => {
                        Ok(LowerVal::Node(self.cur_outputs[id.0 as usize]))
                    }
                    Some(VarSlot::State(id)) => Ok(LowerVal::Node(self.cur_state[id.0 as usize])),
                    Some(VarSlot::Fb(_)) => Err(FrontendError::new(
                        format!(
                            "function block `{name}` cannot be read directly (use `{name}.Q` or `{name}.ET`)"
                        ),
                        Some(*span),
                    )),
                    None => Err(FrontendError::new(
                        format!("undefined ST variable `{name}`"),
                        Some(*span),
                    )),
                }
            }
            StExpr::Member { base, field, span } => {
                let key = base.to_ascii_lowercase();
                let Some(VarSlot::Fb(layout)) = self.vars.get(&key) else {
                    return Err(FrontendError::new(
                        format!("`{base}` is not a function block"),
                        Some(*span),
                    ));
                };
                let f = field.to_ascii_uppercase();
                match (layout, f.as_str()) {
                    (
                        StFbLayout::Ton { q, .. }
                        | StFbLayout::Tof { q, .. }
                        | StFbLayout::Tp { q, .. }
                        | StFbLayout::Sr { q }
                        | StFbLayout::Rs { q }
                        | StFbLayout::RTrig { q, .. }
                        | StFbLayout::FTrig { q, .. },
                        "Q" | "Q1",
                    ) => Ok(LowerVal::Node(self.cur_state[q.0 as usize])),
                    (
                        StFbLayout::Ton { et, .. }
                        | StFbLayout::Tof { et, .. }
                        | StFbLayout::Tp { et, .. },
                        "ET",
                    ) => Ok(LowerVal::Node(self.cur_state[et.0 as usize])),
                    _ => Err(FrontendError::new(
                        format!("unsupported FB member `{base}.{field}`"),
                        Some(*span),
                    )),
                }
            }
            StExpr::Unary { op, arg, span } => match op {
                StUnaryOp::Not => {
                    let b = self.lower_bool(arg, guard)?;
                    Ok(LowerVal::Node(self.b.not(b)))
                }
                StUnaryOp::Neg => {
                    let inner = self.lower_expr(arg, guard, hint)?;
                    match inner {
                        LowerVal::UntypedInt(v, s) => Ok(LowerVal::UntypedInt(-v, s)),
                        LowerVal::Node(n) => {
                            if !self.b.node_type(n).is_signed() {
                                return Err(FrontendError::new(
                                    "unary `-` requires signed integer",
                                    Some(*span),
                                ));
                            }
                            Ok(LowerVal::Node(self.b.checked_neg(guard, n, Some(*span))))
                        }
                    }
                }
                StUnaryOp::Pos => self.lower_expr(arg, guard, hint),
            },
            StExpr::Binary { op, lhs, rhs, span } => match op {
                StBinOp::And => {
                    let l = self.lower_bool(lhs, guard)?;
                    let r_guard = self.b.and(guard, l);
                    let r = self.lower_bool(rhs, r_guard)?;
                    Ok(LowerVal::Node(self.b.and(l, r)))
                }
                StBinOp::Or => {
                    let l = self.lower_bool(lhs, guard)?;
                    let not_l = self.b.not(l);
                    let r_guard = self.b.and(guard, not_l);
                    let r = self.lower_bool(rhs, r_guard)?;
                    Ok(LowerVal::Node(self.b.or(l, r)))
                }
                StBinOp::Eq
                | StBinOp::Ne
                | StBinOp::Lt
                | StBinOp::Le
                | StBinOp::Gt
                | StBinOp::Ge => {
                    let lv = self.lower_expr(lhs, guard, None)?;
                    let rv = self.lower_expr(rhs, guard, None)?;
                    let (l, r) = self.unify(lv, rv, None, *span)?;
                    let bop = match op {
                        StBinOp::Eq => BinOp::Eq,
                        StBinOp::Ne => BinOp::Ne,
                        StBinOp::Lt => BinOp::Lt,
                        StBinOp::Le => BinOp::Le,
                        StBinOp::Gt => BinOp::Gt,
                        StBinOp::Ge => BinOp::Ge,
                        _ => unreachable!(),
                    };
                    if !matches!(op, StBinOp::Eq | StBinOp::Ne) && !self.b.node_type(l).is_int() {
                        return Err(FrontendError::new(
                            "ordering comparison requires integer operands",
                            Some(*span),
                        ));
                    }
                    Ok(LowerVal::Node(self.b.binary(bop, l, r)))
                }
                StBinOp::Add | StBinOp::Sub | StBinOp::Mul => {
                    let lv = self.lower_expr(lhs, guard, hint)?;
                    let rv = self.lower_expr(rhs, guard, hint)?;
                    let (l, r) = self.unify(lv, rv, hint, *span)?;
                    if !self.b.node_type(l).is_int() {
                        return Err(FrontendError::new(
                            "arithmetic requires integer operands",
                            Some(*span),
                        ));
                    }
                    let res = match op {
                        StBinOp::Add => self.b.checked_add(guard, l, r, Some(*span)),
                        StBinOp::Sub => self.b.checked_sub(guard, l, r, Some(*span)),
                        StBinOp::Mul => self.b.checked_mul(guard, l, r, Some(*span)),
                        _ => unreachable!(),
                    };
                    Ok(LowerVal::Node(res))
                }
            },
        }
    }
}
