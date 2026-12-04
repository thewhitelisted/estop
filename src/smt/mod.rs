//! Solver-agnostic SMT-LIB2 (`QF_BV`) backend: encoder, subprocess solver, BMC, k-induction, equiv miter, and oracle.

pub mod bmc;
pub mod encode;
pub mod equiv;
pub mod solver;

pub use bmc::{BmcConfig, BmcResult, Counterexample, ScanStep, VerifyStatus, verify_bmc};
pub use equiv::{EquivCounterexample, EquivResult, EquivStep, verify_equiv};
pub use solver::{SolverError, SolverKind};
