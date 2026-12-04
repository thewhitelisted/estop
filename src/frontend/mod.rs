//! Deterministic Python-subset frontend (`rustpython-parser` quarantined here).

mod decls;
mod lower;
pub mod st;

use std::fmt;
use std::path::Path;

use rustpython_parser::ast::{self, Ranged};
use rustpython_parser::Parse;

use crate::ir::{ScanMachine, Span};

#[derive(Debug, Clone)]
pub struct FrontendError {
    pub message: String,
    pub span: Option<Span>,
}

impl FrontendError {
    pub fn new(message: impl Into<String>, span: Option<Span>) -> Self {
        Self {
            message: message.into(),
            span,
        }
    }
}

impl fmt::Display for FrontendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.span {
            Some(s) => write!(f, "line {}:{}: {}", s.line, s.col, self.message),
            None => write!(f, "{}", self.message),
        }
    }
}

impl std::error::Error for FrontendError {}

/// Maps byte offsets from `rustpython-parser` to 1-based `(line, col)` spans.
pub(crate) struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Self { line_starts }
    }

    pub fn span_of_offset(&self, offset: usize) -> Span {
        let idx = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let line = (idx + 1) as u32;
        let col = (offset.saturating_sub(self.line_starts[idx]) + 1) as u32;
        Span { line, col }
    }

    pub fn span<R: Ranged>(&self, node: &R) -> Span {
        self.span_of_offset(node.range().start().to_usize())
    }
}

/// Compile a deterministic Python controller source string into a flat `ScanMachine`.
pub fn compile_python(src: &str, filename: &str) -> Result<ScanMachine, FrontendError> {
    let lines = LineIndex::new(src);
    let suite = ast::Suite::parse(src, filename).map_err(|e| {
        let span = lines.span_of_offset(e.offset.to_usize());
        FrontendError::new(format!("Python syntax error: {}", e.error), Some(span))
    })?;

    let (program, builder) = decls::extract_program(&suite, &lines)?;
    lower::lower_program(&program, builder, &lines)
}

/// Compile either a `.py` or IEC 61131-3 `.st` controller, dispatched by file extension.
pub fn compile_controller(src: &str, path: &Path) -> Result<ScanMachine, FrontendError> {
    let fname = path.display().to_string();
    let is_st = path
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.eq_ignore_ascii_case("st"))
        .unwrap_or(false);
    if is_st {
        st::compile_st(src, &fname)
    } else {
        compile_python(src, &fname)
    }
}
