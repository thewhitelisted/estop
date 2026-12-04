//! Subprocess SMT-LIB2 driver for Z3 and Bitwuzla with S-expression `get-value` parser.

use std::fmt;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use crate::ir::{Type, Val};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverKind {
    Z3,
    Bitwuzla,
}

impl SolverKind {
    pub fn binary_name(self) -> &'static str {
        match self {
            SolverKind::Z3 => "z3",
            SolverKind::Bitwuzla => "bitwuzla",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckSat {
    Sat,
    Unsat,
    Unknown,
}

#[derive(Debug, Clone)]
pub enum SolverError {
    SpawnFailed(String),
    Io(String),
    Protocol(String),
    Timeout,
    Unsupported(String),
    SoundnessMismatch(String),
}

impl fmt::Display for SolverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SolverError::SpawnFailed(s) => write!(f, "failed to launch SMT solver: {s}"),
            SolverError::Io(s) => write!(f, "SMT solver I/O error: {s}"),
            SolverError::Protocol(s) => write!(f, "SMT-LIB2 protocol error: {s}"),
            SolverError::Timeout => write!(f, "SMT solver timed out"),
            SolverError::Unsupported(s) => write!(f, "{s}"),
            SolverError::SoundnessMismatch(s) => write!(f, "INTERNAL SOUNDNESS ERROR: {s}"),
        }
    }
}

impl std::error::Error for SolverError {}

pub struct SolverSession {
    kind: SolverKind,
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    transcript: Option<String>,
}

impl SolverSession {
    pub fn spawn(
        kind: SolverKind,
        timeout_ms: Option<u64>,
        record_transcript: bool,
    ) -> Result<Self, SolverError> {
        let mut cmd = Command::new(kind.binary_name());
        match kind {
            SolverKind::Z3 => {
                cmd.args(["-in", "-smt2"]);
            }
            SolverKind::Bitwuzla => {
                cmd.args(["--smt2", "--incremental"]);
                if let Some(ms) = timeout_ms {
                    cmd.arg(format!("--time-limit={ms}"));
                }
            }
        }
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());

        let mut child = cmd.spawn().map_err(|e| {
            SolverError::SpawnFailed(format!(
                "could not execute `{}` ({e}); ensure it is installed and on PATH",
                kind.binary_name()
            ))
        })?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| SolverError::Io("failed to capture solver stdin".into()))?;
        let stdout = BufReader::new(
            child
                .stdout
                .take()
                .ok_or_else(|| SolverError::Io("failed to capture solver stdout".into()))?,
        );

        let mut sess = Self {
            kind,
            child,
            stdin,
            stdout,
            transcript: if record_transcript {
                Some(String::new())
            } else {
                None
            },
        };

        sess.send("(set-logic QF_BV)\n(set-option :produce-models true)\n")?;
        if kind == SolverKind::Z3
            && let Some(ms) = timeout_ms
        {
            sess.send(&format!("(set-option :timeout {ms})\n"))?;
        }
        Ok(sess)
    }

    pub fn kind(&self) -> SolverKind {
        self.kind
    }

    pub fn send(&mut self, smt: &str) -> Result<(), SolverError> {
        if let Some(t) = self.transcript.as_mut() {
            t.push_str(smt);
        }
        self.stdin
            .write_all(smt.as_bytes())
            .map_err(|e| SolverError::Io(e.to_string()))?;
        Ok(())
    }

    pub fn flush(&mut self) -> Result<(), SolverError> {
        self.stdin
            .flush()
            .map_err(|e| SolverError::Io(e.to_string()))
    }

    pub fn check_sat(&mut self) -> Result<CheckSat, SolverError> {
        self.send("(check-sat)\n")?;
        self.flush()?;
        let resp = self.read_sexp()?;
        let trimmed = resp.trim();
        match trimmed {
            "sat" => Ok(CheckSat::Sat),
            "unsat" => Ok(CheckSat::Unsat),
            "unknown" => Ok(CheckSat::Unknown),
            other => Err(SolverError::Protocol(format!(
                "unexpected check-sat response: `{other}`"
            ))),
        }
    }

    /// Query `(get-value (sym1 sym2 ...))` and return the raw SMT literal string for each symbol in order.
    pub fn get_values(&mut self, syms: &[String]) -> Result<Vec<String>, SolverError> {
        if syms.is_empty() {
            return Ok(Vec::new());
        }
        let mut cmd = String::from("(get-value (");
        for (i, s) in syms.iter().enumerate() {
            if i > 0 {
                cmd.push(' ');
            }
            cmd.push_str(s);
        }
        cmd.push_str("))\n");
        self.send(&cmd)?;
        self.flush()?;

        let raw = self.read_sexp()?;
        parse_get_value_response(&raw, syms.len())
    }

    pub fn dump_transcript(&self, path: &Path) -> Result<(), SolverError> {
        if let Some(t) = &self.transcript {
            std::fs::write(path, t).map_err(|e| SolverError::Io(e.to_string()))?;
        }
        Ok(())
    }

    pub fn transcript(&self) -> Option<&str> {
        self.transcript.as_deref()
    }

    fn read_sexp(&mut self) -> Result<String, SolverError> {
        let mut buf = String::new();
        let mut depth: i32 = 0;
        let mut started = false;

        loop {
            let mut line = String::new();
            let n = self
                .stdout
                .read_line(&mut line)
                .map_err(|e| SolverError::Io(e.to_string()))?;
            if n == 0 {
                return Err(SolverError::Protocol(format!(
                    "unexpected EOF from solver (partial: `{}`)",
                    buf.trim()
                )));
            }
            for ch in line.chars() {
                if ch == '(' {
                    depth += 1;
                    started = true;
                } else if ch == ')' {
                    depth -= 1;
                } else if !ch.is_whitespace() && !started {
                    started = true;
                }
            }
            buf.push_str(&line);
            if started && depth <= 0 {
                break;
            }
        }
        Ok(buf)
    }
}

impl Drop for SolverSession {
    fn drop(&mut self) {
        let _ = self.stdin.write_all(b"(exit)\n");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

/// Parse an SMT-LIB2 `(get-value ...)` response `((sym1 val1) (sym2 val2) ...)`
/// into the ordered list of value strings.
fn parse_get_value_response(raw: &str, expected: usize) -> Result<Vec<String>, SolverError> {
    let bytes = raw.as_bytes();
    let mut i = 0;
    let skip_ws = |idx: &mut usize| {
        while *idx < bytes.len() && bytes[*idx].is_ascii_whitespace() {
            *idx += 1;
        }
    };

    skip_ws(&mut i);
    if i >= bytes.len() || bytes[i] != b'(' {
        return Err(SolverError::Protocol(format!(
            "expected `(` in get-value response, got `{}`",
            raw.trim()
        )));
    }
    i += 1; // outer '('

    let mut out = Vec::with_capacity(expected);
    loop {
        skip_ws(&mut i);
        if i >= bytes.len() {
            return Err(SolverError::Protocol(
                "unterminated get-value response".into(),
            ));
        }
        if bytes[i] == b')' {
            break;
        }
        if bytes[i] != b'(' {
            return Err(SolverError::Protocol(format!(
                "expected pair `(` at offset {i} in `{}`",
                raw.trim()
            )));
        }
        i += 1; // pair '('
        skip_ws(&mut i);
        // Skip symbol name (atom or sexp)
        let _sym = read_sexp_token(raw, &mut i)?;
        skip_ws(&mut i);
        // Read value (atom or sexp like `(_ bv5 32)`)
        let val = read_sexp_token(raw, &mut i)?;
        skip_ws(&mut i);
        if i >= bytes.len() || bytes[i] != b')' {
            return Err(SolverError::Protocol(format!(
                "expected pair `)` at offset {i} in `{}`",
                raw.trim()
            )));
        }
        i += 1; // pair ')'
        out.push(val);
    }

    if out.len() != expected {
        return Err(SolverError::Protocol(format!(
            "get-value count mismatch: expected {expected}, got {}",
            out.len()
        )));
    }
    Ok(out)
}

fn read_sexp_token(s: &str, idx: &mut usize) -> Result<String, SolverError> {
    let bytes = s.as_bytes();
    if *idx >= bytes.len() {
        return Err(SolverError::Protocol("unexpected end of sexp token".into()));
    }
    let start = *idx;
    if bytes[*idx] == b'(' {
        let mut depth = 0;
        while *idx < bytes.len() {
            if bytes[*idx] == b'(' {
                depth += 1;
            } else if bytes[*idx] == b')' {
                depth -= 1;
                if depth == 0 {
                    *idx += 1;
                    return Ok(s[start..*idx].to_string());
                }
            }
            *idx += 1;
        }
        Err(SolverError::Protocol("unbalanced `(` in sexp token".into()))
    } else {
        while *idx < bytes.len()
            && !bytes[*idx].is_ascii_whitespace()
            && bytes[*idx] != b')'
            && bytes[*idx] != b'('
        {
            *idx += 1;
        }
        Ok(s[start..*idx].to_string())
    }
}

/// Parse an SMT-LIB2 literal (`true`, `false`, `#x...`, `#b...`, `(_ bvN W)`) into a typed `Val`.
pub fn parse_smt_val(raw: &str, ty: Type) -> Result<Val, SolverError> {
    let s = raw.trim();
    if ty == Type::Bool {
        return match s {
            "true" => Ok(Val::Bool(true)),
            "false" => Ok(Val::Bool(false)),
            _ => Err(SolverError::Protocol(format!("invalid Bool literal `{s}`"))),
        };
    }

    let bits: u64 = if let Some(hex) = s.strip_prefix("#x") {
        u64::from_str_radix(hex, 16)
            .map_err(|_| SolverError::Protocol(format!("invalid hex BV literal `{s}`")))?
    } else if let Some(bin) = s.strip_prefix("#b") {
        u64::from_str_radix(bin, 2)
            .map_err(|_| SolverError::Protocol(format!("invalid bin BV literal `{s}`")))?
    } else if let Some(inner) = s.strip_prefix("(_ bv").and_then(|x| x.strip_suffix(')')) {
        let num_str = inner
            .split_whitespace()
            .next()
            .ok_or_else(|| SolverError::Protocol(format!("invalid bv literal `{s}`")))?;
        num_str
            .parse::<u64>()
            .map_err(|_| SolverError::Protocol(format!("invalid bv numeral `{s}`")))?
    } else {
        return Err(SolverError::Protocol(format!(
            "unrecognized BV literal `{s}` for {ty:?}"
        )));
    };

    Ok(match ty {
        Type::I16 => Val::I16(bits as u16 as i16),
        Type::U16 => Val::U16(bits as u16),
        Type::I32 => Val::I32(bits as u32 as i32),
        Type::U32 => Val::U32(bits as u32),
        Type::Enum(id) => Val::Enum(id, bits as u32),
        Type::Bool => unreachable!(),
    })
}
