//! Solver-agnostic SMT-LIB2 (`QF_BV`) backend: encoder, subprocess solver, BMC, k-induction, and oracle.

pub mod bmc;
pub mod encode;
pub mod solver;

pub use bmc::{
    BmcConfig, BmcResult, Counterexample, ScanStep, VerifyStatus, verify_bmc,
};
pub use solver::{SolverError, SolverKind};
