use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use clap::{Args, Parser, Subcommand, ValueEnum};
use serde::Serialize;

use estop::frontend::compile_python;
use estop::smt::{
    BmcConfig, Counterexample, EquivCounterexample, SolverError, SolverKind, VerifyStatus,
    verify_bmc, verify_equiv,
};
use estop::spec::{SpecFile, attach_assumes_only, attach_spec};

#[derive(Debug, Clone, Copy, ValueEnum)]
enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum SolverArg {
    Z3,
    Bitwuzla,
}

impl From<SolverArg> for SolverKind {
    fn from(s: SolverArg) -> Self {
        match s {
            SolverArg::Z3 => SolverKind::Z3,
            SolverArg::Bitwuzla => SolverKind::Bitwuzla,
        }
    }
}

#[derive(Parser)]
#[command(
    name = "estop",
    version,
    about = "Formal verifier, physical fault fuzzer, and equivalence checker for deterministic Python industrial controllers"
)]
struct Cli {
    /// Output format
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Text)]
    format: OutputFormat,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Args, Debug, Clone)]
struct VerifyOpts {
    /// Optional external spec.toml file
    #[arg(long)]
    spec: Option<PathBuf>,

    /// BMC unrolling depth (number of scans)
    #[arg(long, default_value_t = 30)]
    depth: usize,

    /// Fixed scan period in milliseconds (overrides spec.toml)
    #[arg(long)]
    dt: Option<i32>,

    /// Symbolic scan period jitter range `MIN..MAX` in ms (overrides spec.toml)
    #[arg(long)]
    dt_range: Option<String>,

    /// Maximum number of symbolic PowerCycle faults (overrides spec.toml)
    #[arg(long)]
    power_cycles: Option<usize>,

    /// SMT solver backend
    #[arg(long, value_enum, default_value_t = SolverArg::Z3)]
    solver: SolverArg,

    /// Attempt unbounded k-induction proof after BMC base case passes
    #[arg(long)]
    kinduction: bool,

    /// Dump generated SMT-LIB2 transcript to file
    #[arg(long)]
    dump_smt: Option<PathBuf>,

    /// Per-query SMT solver timeout in milliseconds
    #[arg(long, default_value_t = 30_000)]
    timeout_ms: u64,
}

#[derive(Subcommand)]
enum Commands {
    /// Parse, typecheck, determinism-lint, and lower controller.py (and optional spec.toml)
    Check {
        /// Path to controller.py
        controller: PathBuf,
        /// Optional spec.toml to validate against controller.py
        #[arg(long)]
        spec: Option<PathBuf>,
    },
    /// Formally verify safety invariants, temporal deadlines, and arithmetic obligations via SMT BMC
    Verify {
        /// Path to controller.py
        controller: PathBuf,
        #[command(flatten)]
        opts: VerifyOpts,
    },
    /// Prove bit-for-bit I/O behavioral equivalence between two controllers
    Equiv {
        /// Path to baseline controller (program A)
        prog_a: PathBuf,
        /// Path to candidate controller (program B)
        prog_b: PathBuf,
        /// Match port names case-insensitively (useful for legacy PLC frontends)
        #[arg(long)]
        ignore_case: bool,
        #[command(flatten)]
        opts: VerifyOpts,
    },
}

#[derive(Serialize)]
struct CheckReport {
    status: &'static str,
    controller: String,
    inputs: usize,
    outputs: usize,
    state_slots: usize,
    retained_slots: usize,
    observer_slots: usize,
    dag_nodes: usize,
    assumes: usize,
    obligations: usize,
}

#[derive(Serialize)]
struct VerifyReport {
    status: &'static str,
    controller: String,
    depth: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_k: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<Counterexample>,
}

#[derive(Serialize)]
struct EquivReport {
    status: &'static str,
    prog_a: String,
    prog_b: String,
    depth: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    proved_k: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    warnings: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    counterexample: Option<EquivCounterexample>,
}

#[derive(Serialize)]
struct ErrorReport {
    status: &'static str,
    message: String,
}

fn main() {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { controller, spec } => {
            cmd_check(&controller, spec.as_deref(), cli.format);
        }
        Commands::Verify { controller, opts } => {
            cmd_verify(&controller, &opts, cli.format);
        }
        Commands::Equiv {
            prog_a,
            prog_b,
            ignore_case,
            opts,
        } => {
            cmd_equiv(&prog_a, &prog_b, ignore_case, &opts, cli.format);
        }
    }
}

fn load_controller(path: &Path, format: OutputFormat) -> estop::ir::ScanMachine {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => emit_error(
            format,
            "error",
            format!("failed to read `{}`: {e}", path.display()),
            2,
        ),
    };
    let fname = path.display().to_string();
    match compile_python(&src, &fname) {
        Ok(m) => m,
        Err(e) => emit_error(format, "error", format!("{fname}: {e}"), 2),
    }
}

fn load_spec(path: &Path, format: OutputFormat) -> SpecFile {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => emit_error(
            format,
            "error",
            format!("failed to read `{}`: {e}", path.display()),
            2,
        ),
    };
    match SpecFile::parse_toml(&src) {
        Ok(s) => s,
        Err(e) => emit_error(format, "error", format!("{}: {e}", path.display()), 2),
    }
}

fn parse_dt_range(s: &str) -> Result<(i32, i32), String> {
    let parts: Vec<&str> = if s.contains("..=") {
        s.split("..=").collect()
    } else if s.contains("..") {
        s.split("..").collect()
    } else if s.contains(',') {
        s.split(',').collect()
    } else {
        return Err(format!("invalid --dt-range `{s}` (expected `MIN..MAX`)"));
    };
    if parts.len() != 2 {
        return Err(format!("invalid --dt-range `{s}` (expected `MIN..MAX`)"));
    }
    let lo: i32 = parts[0]
        .trim()
        .parse()
        .map_err(|_| format!("invalid min in --dt-range `{s}`"))?;
    let hi: i32 = parts[1]
        .trim()
        .parse()
        .map_err(|_| format!("invalid max in --dt-range `{s}`"))?;
    if lo < 1 || lo > hi {
        return Err(format!(
            "--dt-range must satisfy 1 <= min <= max, got {lo}..{hi}"
        ));
    }
    Ok((lo, hi))
}

fn resolve_bmc_config(opts: &VerifyOpts, spec: Option<&SpecFile>, format: OutputFormat) -> BmcConfig {
    if opts.dt.is_some() && opts.dt_range.is_some() {
        emit_error(
            format,
            "error",
            "cannot specify both --dt and --dt-range".into(),
            2,
        );
    }

    // Precedence: CLI flags > [faults] in spec.toml > defaults (10ms fixed, 0 power cycles)
    let (dt_min, dt_max) = if let Some(dt) = opts.dt {
        if dt < 1 {
            emit_error(format, "error", format!("--dt must be >= 1, got {dt}"), 2);
        }
        (dt, dt)
    } else if let Some(ref range_s) = opts.dt_range {
        match parse_dt_range(range_s) {
            Ok(r) => r,
            Err(e) => emit_error(format, "error", e, 2),
        }
    } else if let Some(sp) = spec {
        if let Some([lo, hi]) = sp.faults.dt_range {
            (lo, hi)
        } else if let Some(dt) = sp.faults.dt_ms {
            (dt, dt)
        } else {
            (10, 10)
        }
    } else {
        (10, 10)
    };

    let max_power_cycles = opts
        .power_cycles
        .or_else(|| spec.and_then(|s| s.faults.max_power_cycles))
        .unwrap_or(0);

    BmcConfig {
        depth: opts.depth,
        dt_min,
        dt_max,
        max_power_cycles,
        solver: opts.solver.into(),
        timeout_ms: Some(opts.timeout_ms),
        kinduction: opts.kinduction,
        dump_smt: opts.dump_smt.clone(),
    }
}

fn cmd_check(path: &Path, spec_path: Option<&Path>, format: OutputFormat) {
    let mut machine = load_controller(path, format);
    if let Some(sp_path) = spec_path {
        let sp = load_spec(sp_path, format);
        machine = match attach_spec(machine, &sp) {
            Ok(m) => m,
            Err(e) => emit_error(format, "error", format!("{}: {e}", sp_path.display()), 2),
        };
    }

    let observer_slots = machine.state.iter().filter(|s| s.observer).count();
    let report = CheckReport {
        status: "ok",
        controller: path.display().to_string(),
        inputs: machine.inputs.len(),
        outputs: machine.outputs.len(),
        state_slots: machine.controller_state_count(),
        retained_slots: machine.retained_count(),
        observer_slots,
        dag_nodes: machine.nodes.len(),
        assumes: machine.assumes.len(),
        obligations: machine.obligations.len(),
    };

    match format {
        OutputFormat::Json => {
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        }
        OutputFormat::Text => {
            println!("OK {}", report.controller);
            println!(
                "  inputs: {}  outputs: {}  state_slots: {} (retained: {}, observer: {})",
                report.inputs,
                report.outputs,
                report.state_slots,
                report.retained_slots,
                report.observer_slots
            );
            println!(
                "  dag_nodes: {}  assumes: {}  obligations: {}",
                report.dag_nodes, report.assumes, report.obligations
            );
        }
    }
}

fn cmd_verify(path: &Path, opts: &VerifyOpts, format: OutputFormat) {
    let mut machine = load_controller(path, format);
    let mut warnings = Vec::new();
    let spec = opts.spec.as_deref().map(|p| load_spec(p, format));

    if let Some(ref sp) = spec {
        if let Some(max_w) = sp.max_within_scans() {
            if opts.depth <= max_w {
                warnings.push(format!(
                    "BMC --depth ({}) <= [[within]] max_scans ({max_w}); increase --depth to check full deadline",
                    opts.depth
                ));
            }
        }
        machine = match attach_spec(machine, sp) {
            Ok(m) => m,
            Err(e) => emit_error(format, "error", e.to_string(), 2),
        };
    }

    let cfg = resolve_bmc_config(opts, spec.as_ref(), format);
    let res = match verify_bmc(&machine, &cfg) {
        Ok(r) => r,
        Err(SolverError::SoundnessMismatch(msg)) => {
            emit_error(format, "error", format!("INTERNAL SOUNDNESS ERROR: {msg}"), 3)
        }
        Err(e) => emit_error(format, "error", e.to_string(), 2),
    };

    let (status_str, proved_k, exit_code) = match res.status {
        VerifyStatus::Verified { .. } => ("verified", None, 0),
        VerifyStatus::Proved { k } => ("proved", Some(k), 0),
        VerifyStatus::Counterexample => ("counterexample", None, 1),
        VerifyStatus::Vacuous => ("vacuous", None, 2),
        VerifyStatus::Timeout => ("timeout", None, 2),
    };

    match format {
        OutputFormat::Json => {
            let rep = VerifyReport {
                status: status_str,
                controller: path.display().to_string(),
                depth: cfg.depth,
                proved_k,
                warnings,
                counterexample: res.counterexample,
            };
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
        }
        OutputFormat::Text => {
            for w in &warnings {
                eprintln!("warning: {w}");
            }
            match res.status {
                VerifyStatus::Verified { depth } => {
                    println!(
                        "VERIFIED {} (bounded, depth={depth}, dt={}..={}ms, power_cycles={})",
                        path.display(),
                        cfg.dt_min,
                        cfg.dt_max,
                        cfg.max_power_cycles
                    );
                }
                VerifyStatus::Proved { k } => {
                    println!(
                        "PROVED {} (unbounded k-induction, k={k}, dt={}..={}ms, power_cycles={})",
                        path.display(),
                        cfg.dt_min,
                        cfg.dt_max,
                        cfg.max_power_cycles
                    );
                }
                VerifyStatus::Counterexample => {
                    let cex = res.counterexample.as_ref().unwrap();
                    let names: Vec<String> = cex
                        .violated
                        .iter()
                        .map(|id| {
                            let ob = &machine.obligations[id.0 as usize];
                            format!("{} [{}]: {}", ob.name, ob.kind, ob.message)
                        })
                        .collect();
                    println!(
                        "COUNTEREXAMPLE {} at scan {}:",
                        path.display(),
                        cex.failing_scan
                    );
                    for n in names {
                        println!("  - {n}");
                    }
                }
                VerifyStatus::Vacuous => {
                    eprintln!(
                        "VACUOUS SPEC: [[assume]] clauses are unsatisfiable over depth={}",
                        cfg.depth
                    );
                }
                VerifyStatus::Timeout => {
                    eprintln!("TIMEOUT: SMT solver exceeded {}ms", opts.timeout_ms);
                }
            }
        }
    }

    if exit_code != 0 {
        process::exit(exit_code);
    }
}

fn cmd_equiv(
    prog_a: &Path,
    prog_b: &Path,
    ignore_case: bool,
    opts: &VerifyOpts,
    format: OutputFormat,
) {
    let mut ma = load_controller(prog_a, format);
    let mb = load_controller(prog_b, format);
    let mut warnings = Vec::new();
    let spec = opts.spec.as_deref().map(|p| load_spec(p, format));

    if let Some(ref sp) = spec {
        if !sp.invariant.is_empty() || !sp.within.is_empty() {
            warnings.push(
                "spec contains [[invariant]]/[[within]] clauses; `equiv` only applies [[assume]] and [faults]"
                    .to_string(),
            );
        }
        ma = match attach_assumes_only(ma, sp) {
            Ok(m) => m,
            Err(e) => emit_error(format, "error", e.to_string(), 2),
        };
    }

    let cfg = resolve_bmc_config(opts, spec.as_ref(), format);
    let res = match verify_equiv(&ma, &mb, &cfg, ignore_case) {
        Ok(r) => r,
        Err(SolverError::SoundnessMismatch(msg)) => {
            emit_error(format, "error", format!("INTERNAL SOUNDNESS ERROR: {msg}"), 3)
        }
        Err(e) => emit_error(format, "error", e.to_string(), 2),
    };

    let (status_str, proved_k, exit_code) = match res.status {
        VerifyStatus::Verified { .. } => ("verified", None, 0),
        VerifyStatus::Proved { k } => ("proved", Some(k), 0),
        VerifyStatus::Counterexample => ("counterexample", None, 1),
        VerifyStatus::Vacuous => ("vacuous", None, 2),
        VerifyStatus::Timeout => ("timeout", None, 2),
    };

    match format {
        OutputFormat::Json => {
            let rep = EquivReport {
                status: status_str,
                prog_a: prog_a.display().to_string(),
                prog_b: prog_b.display().to_string(),
                depth: cfg.depth,
                proved_k,
                warnings,
                counterexample: res.counterexample,
            };
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
        }
        OutputFormat::Text => {
            for w in &warnings {
                eprintln!("warning: {w}");
            }
            match res.status {
                VerifyStatus::Verified { depth } => {
                    println!(
                        "EQUIVALENT {} == {} (bounded, depth={depth}, dt={}..={}ms, power_cycles={})",
                        prog_a.display(),
                        prog_b.display(),
                        cfg.dt_min,
                        cfg.dt_max,
                        cfg.max_power_cycles
                    );
                }
                VerifyStatus::Proved { k } => {
                    println!(
                        "PROVED EQUIVALENT {} == {} (unbounded k-induction, k={k})",
                        prog_a.display(),
                        prog_b.display()
                    );
                }
                VerifyStatus::Counterexample => {
                    let cex = res.counterexample.as_ref().unwrap();
                    println!(
                        "NOT EQUIVALENT {} != {} at scan {}:",
                        prog_a.display(),
                        prog_b.display(),
                        cex.failing_scan
                    );
                    if !cex.mismatching_outputs.is_empty() {
                        println!(
                            "  mismatching outputs: {}",
                            cex.mismatching_outputs.join(", ")
                        );
                    }
                    if !cex.faults_a.is_empty() {
                        println!("  program A runtime faults: {:?}", cex.faults_a);
                    }
                    if !cex.faults_b.is_empty() {
                        println!("  program B runtime faults: {:?}", cex.faults_b);
                    }
                }
                VerifyStatus::Vacuous => {
                    eprintln!(
                        "VACUOUS SPEC: [[assume]] clauses are unsatisfiable over depth={}",
                        cfg.depth
                    );
                }
                VerifyStatus::Timeout => {
                    eprintln!("TIMEOUT: SMT solver exceeded {}ms", opts.timeout_ms);
                }
            }
        }
    }

    if exit_code != 0 {
        process::exit(exit_code);
    }
}

fn emit_error(format: OutputFormat, status: &'static str, message: String, code: i32) -> ! {
    match format {
        OutputFormat::Json => {
            let rep = ErrorReport { status, message };
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
        }
        OutputFormat::Text => {
            eprintln!("error: {message}");
        }
    }
    process::exit(code);
}
