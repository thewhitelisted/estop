# `estop` — Frozen Specification (`SPEC.md`)

`estop` is a lean, deterministic, from-scratch Rust CLI tool providing formal verification, physical fault fuzzing, and behavioral equivalence checking for real-time industrial control code written in a deterministic Python subset (`controller.py`).

---

## 1. Architecture & Data Flow

```text
controller.py (or Week-2 stretch .st)
        │
        ▼
  frontend/ (rustpython-parser quarantined)
        │
        ▼
  HIR + FB Flattening + Determinism/Type Checker
        │
        ▼
  Flat Guarded-SSA DAG (ScanMachine)
        ├──► 1. Zero-allocation Concrete Evaluator: Step(s, x, dt) -> s'
        ├──► 2. SMT-LIB2 QF_BV BMC (+ opt-in k-induction) & Equiv Miter
        │        └─ Mandatory concrete-evaluator oracle on every SAT result
        └──► 3. Seeded Physical Fault Fuzzer + 3-Pass DDmin Shrinker
                 └─ ASCII Waveform & JSON Reporter
```

---

## 2. Deterministic Python Subset & Type System

### 2.1 Parser & Import Allowlist
- **Parser:** `rustpython-parser` quarantined strictly inside `frontend/`. Unsupported AST nodes emit crisp `"rejected for determinism"` diagnostics with source spans.
- **Import Allowlist:** Only:
  - `from dataclasses import dataclass, field`
  - `from enum import Enum`
  - `from typing import ...`
  - `from estop_rt import ...`
  - All other imports are hard-rejected.

### 2.2 Program Structure & Runtime Shim
- Explicit `@dataclass` classes:
  - `Inputs`: read-only input image (writes hard-rejected; `Retain` hard-rejected).
  - `Outputs`: persistent PLC output image across scans, reset to defaults on cold start / `PowerCycle` (`Retain` hard-rejected).
  - `State`: internal state; `Retain[T]` allowed on any field (scalars, `Enum`s, and built-in FBs).
- Entry point: `def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:` (`dt_ms` cannot be reassigned).
- Single vendored zero-dependency Python shim `estop_rt.py` (no PyPI packaging) providing:
  - `Retain` via `Generic[T]` (Python 3.10+ compatible).
  - `i16`, `u16`, `i32`, `u32` as range-checking `int` subclasses (raising `OverflowError` on out-of-range casts).
  - Built-in FB classes (`TON`, `TOF`, `TP`, `SR`, `RS`, `R_TRIG`, `F_TRIG`) and `@dataclass`-safe factory helpers (`ton(pt)`, `tof(pt)`, `tp(pt)`, `sr()`, `rs()`, `r_trig()`, `f_trig()`).

### 2.3 Types, Arithmetic & Soundness Rules
- **Allowed Types:** `bool`, `i32` (default for bare `int`), `u32`, `i16`, `u16`, and `Enum` (equality/inequality only; lowered to compact unsigned BV carrying `variant_count`).
- **Literals & Casts:** Untyped integer literals unify with contextual operand/target type (range-checked at compile time; default `i32`). Explicit casts (`i16(x)`, `u16(x)`, `i32(x)`, `u32(x)`) are required across widths/signedness.
- **Checked Obligations (under `path_guard`):**
  - Overflow on `+`, `-`, `*`, signed unary `-x` (`x != MIN`), signed `MIN // -1`, and narrowing/sign-changing explicit casts (`target_min <= x <= target_max`).
  - Div-by-zero on `//` and `%`.
  - Note: `MIN % -1 == 0` is valid and does **not** trigger an `Overflow` obligation.
- **Exact Python Floored `//` and `%`:**
  - Concrete eval and SMT both implement exact Python floored division/modulo.
  - In SMT `QF_BV`, floored `%` uses `bvsmod`; signed floored `//` uses `q = bvsdiv(s, t)`, `r = bvsrem(s, t)`, `ite(r != 0 && ((s < 0) != (t < 0)), bvsub(q, 1), q)` (guaranteed overflow-free for all valid `(s, t)`, avoiding `MIN - 1` underflow).
- **Hard-Rejected Constructs:**
  - `/` (float division), `**`, `<<`, `>>`, bitwise integer operators (`&`, `|`, `^`, `~`), unary `-` on unsigned types.
  - Implicit truthiness (`if x:` where `x` is not `bool`), `bool`-as-`int` arithmetic, implicit mixed-width/signedness ops.
  - `float`, `str`, `list`/`dict`/`set`, `while`, `break`/`continue`, `try`/`except`, comprehensions, recursion, lambdas, global mutation, dynamic attribute access.

### 2.4 Control Flow & Helpers
- Allowed: `if`/`elif`/`else`, short-circuit `and`/`or`/`not` (`bool`-only), ternary `a if c else b`, chained comparisons (`a <= b < c`), `pass`, `+=`/`-=`/`*=`, early `return` (lowered via `returned` path guard), and constant-bound `for i in range(...)` (max 64 iterations, statically unrolled; no loop-index mutation, no `for/else`).
- Short-circuit `and`/`or` and ternary expressions thread `path_guard` into RHS/branch proof obligations.
- Definite assignment enforced across branches for all local variables.
- Pure helper functions (scalar/`Enum` params, single scalar/`Enum` return, early `return`, acyclic call graph) are inlined during HIR lowering. User-defined stateful FB classes are deferred post-MVP.

---

## 3. Scan-Cycle & Control-Primitive Semantics

### 3.1 Scan Period (`dt_ms`)
- `dt_ms: i32` with precondition `1 <= dt_min <= dt_ms <= dt_max` (default fixed `10` ms; symbolic via `--dt-range`).
- Reassigning `dt_ms` inside `scan()` is forbidden.

### 3.2 Timers (`TON`, `TOF`, `TP`)
- `pt_ms` is a compile-time non-negative `i32` constant on the FB instance.
- Invoked via `st.t.step(inp, dt_ms) -> bool`, where the second argument **must be the `dt_ms` scan parameter itself** (guaranteeing `dt_ms >= 1` so `sat_min` is always valid). Exposes read-only `.q` and `.et`.
- Overflow-free saturating accumulate: `sat_min(et + dt_ms, pt) = ite(dt_ms >= pt - et, pt, et + dt_ms)`.
- **Uniform edge-start semantics** (start at `ET = 0` on trigger edge, advance by `dt_ms` on subsequent active scans):
  - **`TON`** (`was_in = False`):
    - `!IN`: `et = 0`, `q = False`, `was_in = False`.
    - `IN && !was_in` (rising edge): `et = 0`, `was_in = True`, `q = (pt == 0)`.
    - `IN && was_in`: `et = sat_min(et + dt_ms, pt)`, `q = (et >= pt)`.
  - **`TOF`** (`armed = False`, `was_in = False`):
    - `IN`: `q = True`, `et = 0`, `armed = True`, `was_in = True`.
    - `!IN && was_in` (falling edge): `was_in = False`, `et = 0`, `q = (pt > 0)`, `armed = (pt > 0)`.
    - `!IN && !was_in && armed`: `et = sat_min(et + dt_ms, pt)`, `q = (et < pt)`, `armed = (et < pt)`.
    - `!IN && !was_in && !armed`: `q = False`, `et` unchanged (`0` on cold start, holds `pt` post-expiry).
  - **`TP`** (`active = False`, `prev_in = False`):
    - Rising edge (`IN && !prev_in`) while `!active`: if `pt > 0` then `active = True, et = 0, q = True` else `q = False, et = 0`.
    - While `active`: `et = sat_min(et + dt_ms, pt)`; if `et >= pt` then `q = False, active = False` else `q = True`.
    - When `!active` (not triggered): `q = False`; if `!IN` then `et = 0`.
    - Always update `prev_in = IN`.

### 3.3 Bistables & Edge Detectors (all expose read-only `.q`)
- `SR.step(s1, r) -> bool`: `q = s1 or (q and not r)` (init `False`).
- `RS.step(s, r1) -> bool`: `q = (not r1) and (s or q)` (init `False`).
- `R_TRIG.step(clk) -> bool`: `q = clk and not prev; prev = clk` (init `prev = False`; fires if `clk == True` on scan 0).
- `F_TRIG.step(clk) -> bool`: `q = (not clk) and prev; prev = clk` (init `prev = False`; no spurious fire on scan 0).

### 3.4 Conditional / Repeated Calls & `PowerCycle`
- Skipped conditional FB calls freeze FB state via `path_guard`. Repeated calls in one scan thread SSA state faithfully.
- On `PowerCycle` at `scan_index >= 1`, all non-retained `State` slots and all `Outputs` reset to their declared defaults immediately before scan `k` runs; `Retain[...]` slots preserve their post-scan-`(k-1)` values.

---

## 4. `ScanMachine` IR, SMT Boundary & Soundness Oracle

- **IR Layout:**
  - `inputs: Vec<PortDecl>`
  - `outputs: Vec<PortDecl>`
  - `state: Vec<StateSlot>` (canonical flattened name, `Type`, init value, `retain: bool`, optional `DomainBound` such as timer `0 <= et <= pt`)
  - `nodes: Vec<Expr>` (topologically ordered SSA DAG; hash-consed and constant-folded)
  - `next_state: Vec<NodeId>`, `next_outputs: Vec<NodeId>`
  - `obligations: Vec<Obligation>` (`Overflow`, `DivByZero`, `InlineAssert`, `SpecInvariant`, `WithinTimeout`, each with `guard`, `cond`, `span`, `msg`; violated iff `guard && !cond`)
- **Totalized Node Semantics:** Every `Expr` evaluates totally in a single unconditional linear pass over a pre-allocated `Vec<Val>` (no panics on dead branches; div-by-zero yields `0`, BV arithmetic wraps). Soundness relies exclusively on `obligations` under `guard && !cond`.
- **SMT-LIB2 Backend:** Pure `QF_BV` over stdin/stdout supporting `--solver z3` (default) and `--solver bitwuzla`, `--dump-smt <path>`, `--timeout-ms`. Emits flat per-step `(define-const ...)` bindings and uses incremental `push`/`pop` across `k = 0..=K`.
- **BMC & Optional k-Induction:** BMC core (`--depth 30` default). Opt-in `--kinduction` proves BMC base case `0..k-1` first, constrains step-case `s_0` with structural domain invariants (`Enum < variant_count`, `0 <= timer.et <= pt`, `[[within]]` `0 <= age <= max_scans`, `pending => age < max_scans`, and `!pending => age == 0`), and rejects specs referencing `scan_index`.
- **Mandatory Soundness Oracle:** Every SMT `SAT` trace is replayed through the concrete evaluator asserting bit-for-bit agreement on every state slot/output, exact triggered obligation at scan `k`, and no obligation fired at any scan `< k` (discrepancy $\Rightarrow$ exit `3` `INTERNAL SOUNDNESS ERROR`).
- **3-Way Differential Test Suite (`cargo test`):** `Rust concrete eval == CPython estop_rt.py == SMT 1-step` across negative `//`/`%`, overflow boundaries, casts, skipped conditional FBs, and timer edges.
- **Equivalence Miter (`estop equiv`):** Matches `Inputs`/`Outputs` by canonical name + exact type (optional `--ignore-case` for ST), decouples `State`, shares `inp_k`/`dt_k`/`PowerCycle`, applies optional `--spec` `[[assume]]`s, and fails on `out_A != out_B` OR `Overflow`/`DivByZero` in either machine.

---

## 5. Specification & Fault DSL (`spec.toml`)

- Parsed via `toml` crate; expressions parsed/typechecked by the Python expression pipeline.
- **Built-in Helpers:** `inp.*`, `out.*`, optional white-box `st.*`, 1-level `prev(...)` (no nested `prev(prev(...))`; scan 0 uses initial default), `rose(x)`, `fell(x)`, `implies(a, b)`, `scan_index`, `power_cycled` (`False` on scan 0).
- **`[[assume]]`:** Pre-scan observables only (`inp`, `dt_ms`, `scan_index`, `power_cycled`, `prev(...)`); hard-reject current-scan `out` or post-scan `st`. Vacuity guard runs before reporting `VERIFIED` (`VACUOUS SPEC` $\Rightarrow$ exit `2`).
- **`[[invariant]]` & `[[within]]`:** Observer-isolated (monitor shadow slots never reset on `PowerCycle`).
  - Exact 1-counter `[[within]]` monitor (`pending = False, age = 0`, evaluated post-scan; violated uniformly iff `pending' && age' >= max_scans`):
    - If `response`: `pending' = False, age' = 0`.
    - Else if `pending`: `pending' = True, age' = age + 1`.
    - Else if `trigger`: `pending' = True, age' = 0`.
    - Else: `pending' = False, age' = 0`.
  - Warn if BMC `--depth <= max_scans`.
- **Faults:** Strictly plant-free. `power_cycle` & `scan_jitter` shared by SMT + fuzzer; `stuck_at` & `bounce` first-class fuzzer schedules. Precedence: CLI flags > `[faults]` in `spec.toml` > defaults.

---

## 6. Fuzzer, Shrinker & CLI/Waveform UX

- **Fuzzer:** Zero-dep SplitMix64/Xoshiro256** (`--seed <u64>`, default `0`, always printed), deterministic `--traces <N>` (default `5000`, optional `--seconds`), run-length holds, `c - 1, c, c + 1` scraped constant pool, `stuck_at`/`bounce`/`dt_range`/`power_cycle` schedules, bitset coverage corpus (cap 256), 16-retry `[[assume]]` rejection sampling (>95% warn, 100% initial abort).
- **Shrinker:** Deterministic 3-pass (prefix truncation $\rightarrow$ DDmin scan deletion $\rightarrow$ Pass 3 signal/fault simplification; cap 2,000 evals) preserving `[[assume]]`, fault budgets, and exact failing obligation ID. Pass 3 also simplifies SMT `SAT` counterexamples under the concrete oracle.
- **CLI:**
  - `estop check <controller.py> [--spec <spec.toml>]`
  - `estop verify <controller.py> [--spec <spec.toml>]`
  - `estop fuzz <controller.py> [--spec <spec.toml>]`
  - `estop equiv <prog_a> <prog_b> [--spec <spec.toml>]`
  - Global `--format text|json` (always includes `"status": "verified"|"proved"|"counterexample"|"timeout"|"vacuous"|"error"`).
  - Exit codes: `0` pass, `1` counterexample, `2` user/parse/vacuous/timeout error, `3` internal soundness error.
- **ASCII Waveform:** Header + grouped `INPUTS`/`OUTPUTS`/`STATE [R]`, `PWR`/`dt_ms`/`DIFF` markers, always shows signals referenced by the violated obligation, 16-scan horizontal wrapping when `k >= 16`, auto-disabled ANSI on non-TTY / `NO_COLOR`.

---

## 7. Demo Scope & v1 Non-Goals

- **Primary Demo (`demo/batch_reactor/`):** Pressurized Chemical Batch Reactor (~90 lines: `Phase` Enum, `pressure_kpa`/`temp_c`, `TON`/`TOF`/`Retain[SR]`/`R_TRIG`), LLM-written passing `test_controller.py`, `controller_buggy.py` + `bugs/` variants (retained auto-restart, skipped conditional `TON`, latch dominance/overpressure race), `controller_fixed.py`, offline `demo/run_demo.sh`, and stdlib-only `demo/repair_loop.py` requiring both `pytest` AND `estop verify` + `estop fuzz`.
- **Week-2 Stretch (Gated):** Minimal IEC 61131-3 `.st` frontend (`BOOL`, `DINT` without `/`, `IF/ELSIF/ELSE`, `VAR RETAIN`, 7 standard FBs) started only after Python MVP, 3-way diff tests, and `demo/batch_reactor/` are 100% green.
- **v1 Non-Goals:** No `float`/`str`/`list`/`dict`/`set`/`while`/recursion/exceptions/user-defined stateful FBs; no ODE plant simulator or SMT-guided sampler; no LTL/CTL or IC3/PDR; no GUI/LSP; no vendor XML parsers (`.L5X`/TIA); no PyPI packaging for `estop_rt.py`.
