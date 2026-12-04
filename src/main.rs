use std::fs;
use std::path::PathBuf;
use std::process;

use clap::{Parser, Subcommand, ValueEnum};
use serde::Serialize;

use estop::frontend::compile_python;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum OutputFormat {
    Text,
    Json,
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

#[derive(Subcommand)]
enum Commands {
    /// Parse, typecheck, determinism-lint, and lower controller.py to ScanMachine
    Check {
        /// Path to controller.py
        controller: PathBuf,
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
    dag_nodes: usize,
    obligations: usize,
}

#[derive(Serialize)]
struct ErrorReport {
    status: &'static str,
    message: String,
}

fn main() {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { controller } => cmd_check(&controller, cli.format),
    }
}

fn cmd_check(path: &PathBuf, format: OutputFormat) {
    let src = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => emit_error(
            format,
            format!("failed to read `{}`: {e}", path.display()),
            2,
        ),
    };
    let fname = path.display().to_string();
    let machine = match compile_python(&src, &fname) {
        Ok(m) => m,
        Err(e) => emit_error(format, format!("{fname}: {e}"), 2),
    };

    let report = CheckReport {
        status: "ok",
        controller: fname,
        inputs: machine.inputs.len(),
        outputs: machine.outputs.len(),
        state_slots: machine.controller_state_count(),
        retained_slots: machine.retained_count(),
        dag_nodes: machine.nodes.len(),
        obligations: machine.obligations.len(),
    };

    match format {
        OutputFormat::Json => {
            println!("{}", serde_json::to_string_pretty(&report).unwrap());
        }
        OutputFormat::Text => {
            println!("OK {}", report.controller);
            println!(
                "  inputs: {}  outputs: {}  state_slots: {} (retained: {})",
                report.inputs, report.outputs, report.state_slots, report.retained_slots
            );
            println!(
                "  dag_nodes: {}  obligations: {}",
                report.dag_nodes, report.obligations
            );
        }
    }
}

fn emit_error(format: OutputFormat, message: String, code: i32) -> ! {
    match format {
        OutputFormat::Json => {
            let rep = ErrorReport {
                status: "error",
                message,
            };
            println!("{}", serde_json::to_string_pretty(&rep).unwrap());
        }
        OutputFormat::Text => {
            eprintln!("error: {message}");
        }
    }
    process::exit(code);
}
