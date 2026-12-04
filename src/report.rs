//! Readable ASCII waveform renderer (16-scan wrapping, Enum names, TTY/NO_COLOR gating)
//! and self-contained JSON trace formatting for `verify`, `fuzz`, and `equiv`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::io::IsTerminal;

use serde::Serialize;

use crate::ir::{EnumDecl, Expr, NodeId, ObligationId, ScanMachine, Val};
use crate::smt::{Counterexample, EquivCounterexample};

const CHUNK_SIZE: usize = 16;

pub fn should_use_color() -> bool {
    std::io::stdout().is_terminal() && std::env::var_os("NO_COLOR").is_none()
}

fn is_internal_bookkeeping_slot(name: &str, observer: bool) -> bool {
    if observer {
        return true;
    }
    name.ends_with(".was_in")
        || name.ends_with(".armed")
        || name.ends_with(".active")
        || name.ends_with(".prev_in")
        || name.ends_with(".prev")
}

/// Collect input/output/state indices referenced in the cone of influence of violated obligations.
struct ReferencedSignals {
    inputs: BTreeSet<usize>,
    outputs: BTreeSet<usize>,
    states: BTreeSet<usize>,
}

fn collect_referenced_signals(
    machine: &ScanMachine,
    violated: &[ObligationId],
) -> ReferencedSignals {
    let mut visited = BTreeSet::new();
    let mut stack = Vec::new();
    for &id in violated {
        let ob = &machine.obligations[id.0 as usize];
        stack.push(ob.guard);
        stack.push(ob.cond);
    }

    let mut out_by_next: BTreeMap<NodeId, Vec<usize>> = BTreeMap::new();
    for (i, &nid) in machine.next_outputs.iter().enumerate() {
        out_by_next.entry(nid).or_default().push(i);
    }
    let mut state_by_next: BTreeMap<NodeId, Vec<usize>> = BTreeMap::new();
    for (i, &nid) in machine.next_state.iter().enumerate() {
        state_by_next.entry(nid).or_default().push(i);
    }

    let mut refs = ReferencedSignals {
        inputs: BTreeSet::new(),
        outputs: BTreeSet::new(),
        states: BTreeSet::new(),
    };

    while let Some(nid) = stack.pop() {
        if !visited.insert(nid) {
            continue;
        }
        if let Some(oids) = out_by_next.get(&nid) {
            for &oi in oids {
                refs.outputs.insert(oi);
            }
        }
        if let Some(sids) = state_by_next.get(&nid) {
            for &si in sids {
                refs.states.insert(si);
            }
        }
        match machine.nodes[nid.0 as usize] {
            Expr::Input(id) => {
                refs.inputs.insert(id.0 as usize);
            }
            Expr::OutputPrev(id) => {
                refs.outputs.insert(id.0 as usize);
            }
            Expr::State(id) => {
                refs.states.insert(id.0 as usize);
            }
            Expr::Unary { arg, .. } | Expr::Cast { arg, .. } => stack.push(arg),
            Expr::Binary { lhs, rhs, .. } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            Expr::Ite {
                cond,
                then_val,
                else_val,
            } => {
                stack.push(cond);
                stack.push(then_val);
                stack.push(else_val);
            }
            Expr::Const(_) | Expr::Dt | Expr::ScanIndex | Expr::PowerCycled => {}
        }
    }

    refs
}

struct Row {
    label: String,
    values: Vec<String>,
    highlight: bool,
}

/// Render a human-readable ASCII waveform for a `verify` or `fuzz` counterexample.
pub fn render_waveform(
    machine: &ScanMachine,
    cex: &Counterexample,
    all_signals: bool,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let (red, yellow, cyan, bold, reset) = if use_color {
        ("\x1b[31m", "\x1b[33m", "\x1b[36m", "\x1b[1m", "\x1b[0m")
    } else {
        ("", "", "", "", "")
    };

    // 1. Header
    writeln!(
        out,
        "{bold}{red}COUNTEREXAMPLE{reset} at scan {} ({} scan{}):",
        cex.failing_scan,
        cex.steps.len(),
        if cex.steps.len() == 1 { "" } else { "s" }
    )
    .unwrap();
    for &id in &cex.violated {
        let ob = &machine.obligations[id.0 as usize];
        let loc = match ob.span {
            Some(s) => format!(" (line {}:{})", s.line, s.col),
            None => String::new(),
        };
        writeln!(
            out,
            "  {red}✗{reset} {} [{bold}{}{reset}]{loc}: {}",
            ob.name, ob.kind, ob.message
        )
        .unwrap();
    }

    // Active fault summary
    let pwr_scans: Vec<String> = cex
        .steps
        .iter()
        .filter(|s| s.power_cycle)
        .map(|s| s.scan_index.to_string())
        .collect();
    let dt_jittered = cex
        .steps
        .first()
        .map(|f| cex.steps.iter().any(|s| s.dt_ms != f.dt_ms))
        .unwrap_or(false);
    if !pwr_scans.is_empty() || dt_jittered {
        let mut parts = Vec::new();
        if !pwr_scans.is_empty() {
            parts.push(format!("PowerCycle @ scan {}", pwr_scans.join(", ")));
        }
        if dt_jittered {
            let min_dt = cex.steps.iter().map(|s| s.dt_ms).min().unwrap();
            let max_dt = cex.steps.iter().map(|s| s.dt_ms).max().unwrap();
            parts.push(format!("dt_ms jitter {min_dt}..{max_dt}ms"));
        }
        writeln!(out, "  {yellow}Faults:{reset} {}", parts.join(" | ")).unwrap();
    }

    // 2. Build signal rows
    let refs = collect_referenced_signals(machine, &cex.violated);
    let mut input_rows = Vec::new();
    for (i, port) in machine.inputs.iter().enumerate() {
        let changed = cex.steps.iter().any(|s| s.inputs[i] != port.default);
        if all_signals || changed || refs.inputs.contains(&i) {
            input_rows.push(Row {
                label: format!("inp.{}", port.name),
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.inputs[i].format_with_enums(&machine.enums))
                    .collect(),
                highlight: false,
            });
        }
    }

    let mut output_rows = Vec::new();
    for (i, port) in machine.outputs.iter().enumerate() {
        let changed = cex.steps.iter().any(|s| s.outputs[i] != port.default);
        if all_signals || changed || refs.outputs.contains(&i) {
            output_rows.push(Row {
                label: format!("out.{}", port.name),
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.outputs[i].format_with_enums(&machine.enums))
                    .collect(),
                highlight: false,
            });
        }
    }

    let mut state_rows = Vec::new();
    for (i, slot) in machine.state.iter().enumerate() {
        if !all_signals && is_internal_bookkeeping_slot(&slot.name, slot.observer) {
            continue;
        }
        let changed = cex.steps.iter().any(|s| s.state[i] != slot.init);
        if all_signals || changed || refs.states.contains(&i) {
            let label = if slot.retain {
                format!("{} [R]", slot.name)
            } else {
                slot.name.clone()
            };
            state_rows.push(Row {
                label,
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.state[i].format_with_enums(&machine.enums))
                    .collect(),
                highlight: false,
            });
        }
    }

    let sections: Vec<(&str, &[Row])> = vec![
        ("INPUTS", &input_rows),
        ("OUTPUTS", &output_rows),
        ("STATE", &state_rows),
    ];

    let dt_vals: Option<Vec<String>> = if dt_jittered {
        Some(cex.steps.iter().map(|s| format!("{}ms", s.dt_ms)).collect())
    } else {
        None
    };
    let pwr_flags: Vec<bool> = cex.steps.iter().map(|s| s.power_cycle).collect();

    render_chunked_table(
        &mut out,
        cex.steps.len(),
        cex.failing_scan,
        &pwr_flags,
        dt_vals.as_deref(),
        &sections,
        (red, yellow, cyan, bold, reset),
    );

    out
}

/// Render a human-readable ASCII waveform for an `equiv` counterexample (`OUT_A` vs `OUT_B` + `DIFF`).
pub fn render_equiv_waveform(
    ma: &ScanMachine,
    mb: &ScanMachine,
    cex: &EquivCounterexample,
    all_signals: bool,
    use_color: bool,
) -> String {
    let mut out = String::new();
    let (red, yellow, cyan, bold, reset) = if use_color {
        ("\x1b[31m", "\x1b[33m", "\x1b[36m", "\x1b[1m", "\x1b[0m")
    } else {
        ("", "", "", "", "")
    };

    writeln!(
        out,
        "{bold}{red}NOT EQUIVALENT{reset} at scan {} ({} scan{}):",
        cex.failing_scan,
        cex.steps.len(),
        if cex.steps.len() == 1 { "" } else { "s" }
    )
    .unwrap();
    if !cex.mismatching_outputs.is_empty() {
        writeln!(
            out,
            "  {red}✗{reset} Mismatching outputs: {}",
            cex.mismatching_outputs.join(", ")
        )
        .unwrap();
    }
    for &id in &cex.faults_a {
        let ob = &ma.obligations[id.0 as usize];
        writeln!(
            out,
            "  {red}✗{reset} Program A fault: {} [{}]",
            ob.name, ob.kind
        )
        .unwrap();
    }
    for &id in &cex.faults_b {
        let ob = &mb.obligations[id.0 as usize];
        writeln!(
            out,
            "  {red}✗{reset} Program B fault: {} [{}]",
            ob.name, ob.kind
        )
        .unwrap();
    }

    let mismatch_set: BTreeSet<&str> = cex.mismatching_outputs.iter().map(|s| s.as_str()).collect();

    let mut input_rows = Vec::new();
    for (i, port) in ma.inputs.iter().enumerate() {
        let changed = cex.steps.iter().any(|s| s.inputs[i] != port.default);
        if all_signals || changed {
            input_rows.push(Row {
                label: format!("inp.{}", port.name),
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.inputs[i].format_with_enums(&ma.enums))
                    .collect(),
                highlight: false,
            });
        }
    }

    let mut out_rows = Vec::new();
    for (ai, pa) in ma.outputs.iter().enumerate() {
        let bi = mb
            .outputs
            .iter()
            .position(|pb| pb.name == pa.name)
            .or_else(|| {
                mb.outputs
                    .iter()
                    .position(|pb| pb.name.eq_ignore_ascii_case(&pa.name))
            })
            .unwrap_or(0);
        let is_diff = mismatch_set.contains(pa.name.as_str());
        let changed = cex
            .steps
            .iter()
            .any(|s| s.outputs_a[ai] != pa.default || s.outputs_b[bi] != mb.outputs[bi].default);
        if all_signals || is_diff || changed {
            let tag = if is_diff { " [DIFF]" } else { "" };
            out_rows.push(Row {
                label: format!("A.out.{}{tag}", pa.name),
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.outputs_a[ai].format_with_enums(&ma.enums))
                    .collect(),
                highlight: is_diff,
            });
            out_rows.push(Row {
                label: format!("B.out.{}{tag}", pa.name),
                values: cex
                    .steps
                    .iter()
                    .map(|s| s.outputs_b[bi].format_with_enums(&mb.enums))
                    .collect(),
                highlight: is_diff,
            });
        }
    }

    let dt_jittered = cex
        .steps
        .first()
        .map(|f| cex.steps.iter().any(|s| s.dt_ms != f.dt_ms))
        .unwrap_or(false);
    let dt_vals: Option<Vec<String>> = if dt_jittered {
        Some(cex.steps.iter().map(|s| format!("{}ms", s.dt_ms)).collect())
    } else {
        None
    };
    let pwr_flags: Vec<bool> = cex.steps.iter().map(|s| s.power_cycle).collect();
    let sections: Vec<(&str, &[Row])> =
        vec![("INPUTS", &input_rows), ("OUT_A vs OUT_B", &out_rows)];

    render_chunked_table(
        &mut out,
        cex.steps.len(),
        cex.failing_scan,
        &pwr_flags,
        dt_vals.as_deref(),
        &sections,
        (red, yellow, cyan, bold, reset),
    );

    out
}

fn render_chunked_table(
    out: &mut String,
    total_scans: usize,
    failing_scan: usize,
    pwr_flags: &[bool],
    dt_vals: Option<&[String]>,
    sections: &[(&str, &[Row])],
    colors: (&str, &str, &str, &str, &str),
) {
    let (red, yellow, cyan, bold, reset) = colors;
    let label_w = sections
        .iter()
        .flat_map(|(_, rows)| rows.iter().map(|r| r.label.len()))
        .max()
        .unwrap_or(8)
        .max(10);

    let mut start = 0;
    while start < total_scans {
        let end = (start + CHUNK_SIZE).min(total_scans);
        writeln!(out).unwrap();

        // Compute per-chunk column width
        let mut col_w = 4usize;
        for k in start..end {
            col_w = col_w.max(format!("S{k}").len() + 1);
            if pwr_flags[k] {
                col_w = col_w.max(4);
            }
            if let Some(dts) = dt_vals {
                col_w = col_w.max(dts[k].len() + 1);
            }
        }
        for (_, rows) in sections {
            for r in *rows {
                for v in &r.values[start..end] {
                    col_w = col_w.max(v.len() + 1);
                }
            }
        }

        // PowerCycle marker row (if any in this chunk)
        if pwr_flags[start..end].iter().any(|&p| p) {
            write!(out, "{:<width$} |", "", width = label_w).unwrap();
            for &p in &pwr_flags[start..end] {
                if p {
                    write!(out, "{yellow}{:>cw$}{reset}", "PWR", cw = col_w).unwrap();
                } else {
                    write!(out, "{:>cw$}", "", cw = col_w).unwrap();
                }
            }
            writeln!(out).unwrap();
        }

        // Scan header row
        write!(out, "{bold}{:<width$}{reset} |", "SCAN", width = label_w).unwrap();
        for k in start..end {
            let tag = format!("S{k}");
            if k == failing_scan {
                write!(out, "{bold}{red}{:>cw$}{reset}", tag, cw = col_w).unwrap();
            } else {
                write!(out, "{bold}{:>cw$}{reset}", tag, cw = col_w).unwrap();
            }
        }
        writeln!(out).unwrap();

        // Optional dt_ms jitter row
        if let Some(dts) = dt_vals {
            write!(out, "{:<width$} |", "dt_ms", width = label_w).unwrap();
            for dt in &dts[start..end] {
                write!(out, "{cyan}{:>cw$}{reset}", dt, cw = col_w).unwrap();
            }
            writeln!(out).unwrap();
        }

        // Separator
        writeln!(
            out,
            "{}-+-{}",
            "-".repeat(label_w),
            "-".repeat((end - start) * col_w)
        )
        .unwrap();

        // Grouped sections
        for (sec_name, rows) in sections {
            if rows.is_empty() {
                continue;
            }
            writeln!(out, "{cyan}[{sec_name}]{reset}").unwrap();
            for r in *rows {
                if r.highlight {
                    write!(out, "{red}{:<width$}{reset} |", r.label, width = label_w).unwrap();
                } else {
                    write!(out, "{:<width$} |", r.label, width = label_w).unwrap();
                }
                for (offset, v) in r.values[start..end].iter().enumerate() {
                    let k = start + offset;
                    if k == failing_scan {
                        write!(out, "{bold}{red}{:>cw$}{reset}", v, cw = col_w).unwrap();
                    } else {
                        write!(out, "{:>cw$}", v, cw = col_w).unwrap();
                    }
                }
                writeln!(out).unwrap();
            }
        }

        start = end;
    }
}

// ============================================================================
// Structured JSON Trace Serialization (human/LLM-readable enum names & port maps)
// ============================================================================

fn val_to_json(v: Val, enums: &[EnumDecl]) -> serde_json::Value {
    match v {
        Val::Bool(b) => serde_json::Value::Bool(b),
        Val::I16(n) => serde_json::json!(n),
        Val::U16(n) => serde_json::json!(n),
        Val::I32(n) => serde_json::json!(n),
        Val::U32(n) => serde_json::json!(n),
        Val::Enum(_, _) => serde_json::Value::String(v.format_with_enums(enums)),
    }
}

#[derive(Serialize)]
pub struct JsonObligation {
    pub name: String,
    pub kind: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
}

#[derive(Serialize)]
pub struct JsonScanStep {
    pub scan: usize,
    pub dt_ms: i32,
    pub power_cycle: bool,
    pub inputs: BTreeMap<String, serde_json::Value>,
    pub outputs: BTreeMap<String, serde_json::Value>,
    pub state: BTreeMap<String, serde_json::Value>,
}

#[derive(Serialize)]
pub struct JsonCounterexample {
    pub failing_scan: usize,
    pub violated: Vec<JsonObligation>,
    pub trace: Vec<JsonScanStep>,
}

pub fn counterexample_to_json(machine: &ScanMachine, cex: &Counterexample) -> JsonCounterexample {
    let violated = cex
        .violated
        .iter()
        .map(|id| {
            let ob = &machine.obligations[id.0 as usize];
            JsonObligation {
                name: ob.name.clone(),
                kind: ob.kind.to_string(),
                message: ob.message.clone(),
                line: ob.span.map(|s| s.line),
            }
        })
        .collect();

    let trace = cex
        .steps
        .iter()
        .map(|step| {
            let mut inputs = BTreeMap::new();
            for (i, p) in machine.inputs.iter().enumerate() {
                inputs.insert(p.name.clone(), val_to_json(step.inputs[i], &machine.enums));
            }
            let mut outputs = BTreeMap::new();
            for (i, p) in machine.outputs.iter().enumerate() {
                outputs.insert(p.name.clone(), val_to_json(step.outputs[i], &machine.enums));
            }
            let mut state = BTreeMap::new();
            for (i, s) in machine.state.iter().enumerate() {
                if !is_internal_bookkeeping_slot(&s.name, s.observer) {
                    state.insert(s.name.clone(), val_to_json(step.state[i], &machine.enums));
                }
            }
            JsonScanStep {
                scan: step.scan_index,
                dt_ms: step.dt_ms,
                power_cycle: step.power_cycle,
                inputs,
                outputs,
                state,
            }
        })
        .collect();

    JsonCounterexample {
        failing_scan: cex.failing_scan,
        violated,
        trace,
    }
}

#[derive(Serialize)]
pub struct JsonEquivStep {
    pub scan: usize,
    pub dt_ms: i32,
    pub power_cycle: bool,
    pub inputs: BTreeMap<String, serde_json::Value>,
    pub outputs_a: BTreeMap<String, serde_json::Value>,
    pub outputs_b: BTreeMap<String, serde_json::Value>,
}

#[derive(Serialize)]
pub struct JsonEquivCounterexample {
    pub failing_scan: usize,
    pub mismatching_outputs: Vec<String>,
    pub faults_a: Vec<String>,
    pub faults_b: Vec<String>,
    pub trace: Vec<JsonEquivStep>,
}

pub fn equiv_counterexample_to_json(
    ma: &ScanMachine,
    mb: &ScanMachine,
    cex: &EquivCounterexample,
) -> JsonEquivCounterexample {
    let trace = cex
        .steps
        .iter()
        .map(|step| {
            let mut inputs = BTreeMap::new();
            for (i, p) in ma.inputs.iter().enumerate() {
                inputs.insert(p.name.clone(), val_to_json(step.inputs[i], &ma.enums));
            }
            let mut outputs_a = BTreeMap::new();
            for (i, p) in ma.outputs.iter().enumerate() {
                outputs_a.insert(p.name.clone(), val_to_json(step.outputs_a[i], &ma.enums));
            }
            let mut outputs_b = BTreeMap::new();
            for (i, p) in mb.outputs.iter().enumerate() {
                outputs_b.insert(p.name.clone(), val_to_json(step.outputs_b[i], &mb.enums));
            }
            JsonEquivStep {
                scan: step.scan_index,
                dt_ms: step.dt_ms,
                power_cycle: step.power_cycle,
                inputs,
                outputs_a,
                outputs_b,
            }
        })
        .collect();

    JsonEquivCounterexample {
        failing_scan: cex.failing_scan,
        mismatching_outputs: cex.mismatching_outputs.clone(),
        faults_a: cex
            .faults_a
            .iter()
            .map(|id| ma.obligations[id.0 as usize].name.clone())
            .collect(),
        faults_b: cex
            .faults_b
            .iter()
            .map(|id| mb.obligations[id.0 as usize].name.clone())
            .collect(),
        trace,
    }
}
