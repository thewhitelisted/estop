# `estop`

Formal verifier, physical fault fuzzer, and behavioral equivalence checker for real-time industrial control code written in a deterministic Python subset (`controller.py`). Built from scratch in Rust with bit-accurate alignment across CPython (`estop_rt.py`), a zero-allocation concrete evaluator, and SMT-LIB2 `QF_BV` (`z3` / `bitwuzla`), backed by zero-`sorry` Lean 4 kernel proofs.

---

## Architecture

```text
controller.py (deterministic Python subset)
       │
       ▼
 frontend/  (rustpython-parser quarantined; strict determinism & type checks)
       │
       ▼
 HIR + FB Flattening  (TON, TOF, TP, SR, RS, R_TRIG, F_TRIG; Retain[T])
       │
       ▼
 ScanMachine  (flat, hash-consed, guarded-SSA acyclic DAG + obligations)
       ├──► 1. Zero-allocation Concrete Evaluator: Step(s, x, dt) -> s'
       ├──► 2. SMT-LIB2 QF_BV Backend (z3 / bitwuzla):
       │        • Incremental BMC + full-horizon vacuity guard + opt-in k-induction
       │        • Two-program I/O equivalence miter (`estop equiv`)
       │        • Mandatory concrete-evaluator oracle on every SAT result (exit 3 on mismatch)
       └──► 3. Seeded Physical Fault Fuzzer + 3-Pass DDmin Shrinker:
                • stuck_at, contact bounce, dt_ms jitter, PowerCycle Retain reset
                • Bitset coverage corpus + ASCII waveform & JSON reporter
```

---

## Why Unit Tests Miss Real Industrial Bugs (Verbatim Output)

In [`demo/batch_reactor/`](demo/batch_reactor/), `controller_buggy.py` passes **all 9** LLM-written scan-cycle `pytest` tests—yet `estop verify` and `estop fuzz` immediately catch a retained `PowerCycle` auto-restart hazard:

```text
$ estop verify demo/batch_reactor/controller_buggy.py \
    --spec demo/batch_reactor/spec.toml --depth 30 --power-cycles 1 --dt-range 5..20

COUNTEREXAMPLE at scan 1 (2 scans):
  ✗ no_auto_restart_after_power_cycle [SpecInvariant]: spec invariant `no_auto_restart_after_power_cycle` violated
  Faults: PowerCycle @ scan 1

                   |         PWR
SCAN               |    S0    S1
-------------------+-------------
[INPUTS]
inp.estop          |     0     0
inp.start_btn      |     1     0
inp.reset_btn      |     0     0
inp.lid_closed     |     1     1
inp.pressure_kpa   |     0     0
inp.temp_c         |    25    25
[OUTPUTS]
out.intake_valve   |     0     0
out.vent_valve     |     1     1
out.heater_on      |     0     0
[STATE]
st.phase           | PURGE PURGE
st.purge_ton.et    |     0     0
st.purge_ton.q     |     0     0
st.vent_tof.et     |     0     0
st.vent_tof.q      |     0     0
st.run_latch.q [R] |     1     1
st.reset_trig.q    |     0     0
```

`demo/run_demo.sh` also catches two additional bugs whose `pytest` suites pass (`bugs/skipped_purge_timer.py` and `bugs/latch_dominance.py`), then proves `controller_fixed.py` safe (`VERIFIED` at depth 30 with `dt=5..20ms` and `power_cycles=1`, plus `10,000` zero-fault fuzz traces at `158/160` coverage) and proves `controller_refactored.py` bit-for-bit I/O equivalent via `estop equiv`.

---

## Legacy PLC Migration Equivalence (`.st` $\leftrightarrow$ `.py`)

`estop` includes a zero-dependency IEC 61131-3 Structured Text (`.st`) frontend lowering directly into `ScanMachine`. Before cutting over from a legacy PLC to deterministic Python, `estop equiv` proves bit-for-bit I/O behavioral equivalence across scan jitter and `PowerCycle` faults—or catches subtle migration regressions like a dropped `RETAIN` qualifier:

```text
$ estop equiv demo/legacy_migration/legacy_interlock.st \
    demo/legacy_migration/migrated_buggy.py --ignore-case --depth 15 --power-cycles 1 --dt-range 5..20

NOT EQUIVALENT at scan 1 (2 scans):
  ✗ Mismatching outputs: Alarm

                   |     PWR
SCAN               |  S0  S1
-------------------+---------
[INPUTS]
inp.PressureKpa    | 401   0
[OUT_A vs OUT_B]
A.out.Alarm [DIFF] |   1   1
B.out.Alarm [DIFF] |   1   0
```

Once `Retain[RS]` is restored in `migrated_fixed.py`, `estop equiv` proves exact behavioral equivalence across 25 scans with symbolic `dt_ms` jitter and `PowerCycle` faults.

---

## CLI Subcommands & Exit Codes

| Command | Purpose |
| :--- | :--- |
| `estop check <controller.py> [--spec <spec.toml>]` | Parse, typecheck, determinism-lint, and print `ScanMachine` IR stats |
| `estop verify <controller.py> [--spec <spec.toml>]` | Incremental SMT `QF_BV` BMC (`--depth`, `--dt`/`--dt-range`, `--power-cycles`, `--kinduction`, `--solver z3\|bitwuzla`, `--dump-smt`) |
| `estop fuzz <controller.py> [--spec <spec.toml>]` | Seeded physical fault fuzzer (`--seed`, `--traces`, `--seconds`, `--max-scans`, `--no-shrink`) with 3-pass DDmin shrinker |
| `estop equiv <prog_a> <prog_b> [--spec <spec.toml>]` | Two-program behavioral I/O equivalence miter with decoupled internal `State` |

Global flags: `--format text|json`, `--all-signals`.  
Exit codes: `0` = Pass/Verified/Proved/Equivalent, `1` = Counterexample found, `2` = User/parse/vacuous/timeout error, `3` = Internal soundness oracle mismatch.

---

## Verification & Trusted Computing Base (TCB)

| Layer | Assurance Mechanism | Location |
| :--- | :--- | :--- |
| **Core Math & Monitor Laws** | Machine-checked **Lean 4.36.0** proofs (`warningAsError = true`, `autoImplicit = false`, zero `sorry`, zero external deps, standard axioms `[propext, Classical.choice, Quot.sound]` only): checked `BitVec 32`/`16` arithmetic refinement, overflow-free floored `//` & `bvsmod`, `TON`/`TOF`/`TP` bounded-`et` & cold-start invariants, and `[[within]]` 1-counter soundness & completeness | [`formal/EstopKernel.lean`](formal/EstopKernel.lean), [`formal/CheckAxioms.lean`](formal/CheckAxioms.lean) |
| **Bitvector Refinement** | `proptest` (2,560+ randomized edge-biased cases across `i16`/`u16`/`i32`/`u32` and all cast pairs vs. `i128`) | [`tests/proptest_arith.rs`](tests/proptest_arith.rs) |
| **3-Way Semantic Alignment** | Randomized differential harness executing generated controllers across **CPython (`estop_rt.py`) == Rust concrete eval == Z3 SMT-LIB2** (both safe and faulting traces) | [`tests/diff_3way.rs`](tests/diff_3way.rs) |
| **Runtime Soundness Guard** | Mandatory concrete-evaluator oracle replays every SMT `SAT` trace (`verify` and dual-machine `equiv`), aborting with exit `3` on any bit/obligation/minimal-depth discrepancy | [`src/smt/bmc.rs`](src/smt/bmc.rs), [`src/smt/equiv.rs`](src/smt/equiv.rs) |
| **Explicit TCB** | Rust compiler/stdlib, `rustpython-parser`, `z3`/`bitwuzla` SMT solver (mitigated on `SAT` by the concrete oracle; trusted on `UNSAT`), and the Lean 4 kernel | [`SPEC.md`](SPEC.md) |

---

## Quickstart

Requires Rust (`cargo`), `z3` on `PATH`, and Python 3.10+ (`pytest` for the unit-test demo).

```bash
# Run the full offline batch reactor showcase (zero API keys)
./demo/run_demo.sh

# Run the closed-loop repair harness in offline self-test mode
python3 demo/repair_loop.py --mock

# Run all Rust unit, property, and 3-way differential tests
cargo test

# Run CPython runtime shim tests
PYTHONPATH=. pytest tests/test_estop_rt.py

# Verify Lean 4 kernel proofs and print axioms (requires lean/lake)
cd formal && lake build && lake env lean CheckAxioms.lean
```
