use clap::{Parser, Subcommand};

#[derive(Parser)]
#[command(
    name = "estop",
    version,
    about = "Formal verifier, physical fault fuzzer, and equivalence checker for deterministic Python industrial controllers"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Parse, typecheck, determinism-lint, and lower controller.py to ScanMachine
    Check {
        /// Path to controller.py
        controller: String,
    },
}

fn main() {
    let cli = Cli::parse();
    match cli.command {
        Commands::Check { controller } => {
            eprintln!("estop check not yet wired to Python frontend (Phase 2): {controller}");
            std::process::exit(2);
        }
    }
}
