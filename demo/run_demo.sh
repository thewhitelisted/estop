#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DEMO="$ROOT/demo/batch_reactor"
SPEC="$DEMO/spec.toml"

echo "========================================================================"
echo "  estop Demo — Pressurized Chemical Batch Reactor"
echo "========================================================================"
echo ""
echo "[1/7] Building release binary..."
cargo build --release --manifest-path "$ROOT/Cargo.toml" --quiet
ESTOP="$ROOT/target/release/estop"

echo ""
echo "[2/7] Running LLM-written pytest suite on controller_buggy.py (ALL PASS)..."
CONTROLLER_PATH="$DEMO/controller_buggy.py" pytest -q "$DEMO/test_controller.py"

echo ""
echo "[3/7] estop verify + fuzz on controller_buggy.py (PowerCycle Retain[RS] bug)..."
set +e
"$ESTOP" verify "$DEMO/controller_buggy.py" --spec "$SPEC" --depth 30 --power-cycles 1 --dt-range 5..20
RC=$?
set -e
if [ "$RC" -ne 1 ]; then
  echo "ERROR: expected exit code 1 (counterexample), got $RC" >&2
  exit 1
fi

echo ""
echo "--- Fuzzing controller_buggy.py (seed=42, shrunk waveform) ---"
set +e
"$ESTOP" fuzz "$DEMO/controller_buggy.py" --spec "$SPEC" --seed 42 --traces 5000 --power-cycles 1 --dt-range 5..20
RC=$?
set -e
if [ "$RC" -ne 1 ]; then
  echo "ERROR: expected exit code 1 from fuzz, got $RC" >&2
  exit 1
fi

echo ""
echo "[4/7] Catching 2 more LLM bugs whose pytest suites ALSO pass..."
echo "--- Bug 2: bugs/skipped_purge_timer.py ---"
CONTROLLER_PATH="$DEMO/bugs/skipped_purge_timer.py" pytest -q "$DEMO/test_controller.py"
set +e
"$ESTOP" verify "$DEMO/bugs/skipped_purge_timer.py" --spec "$SPEC" --depth 20 --power-cycles 0 --dt 10
RC=$?
set -e
if [ "$RC" -ne 1 ]; then
  echo "ERROR: expected exit code 1 on skipped_purge_timer.py, got $RC" >&2
  exit 1
fi

echo ""
echo "--- Bug 3: bugs/latch_dominance.py ---"
CONTROLLER_PATH="$DEMO/bugs/latch_dominance.py" pytest -q "$DEMO/test_controller.py"
set +e
"$ESTOP" verify "$DEMO/bugs/latch_dominance.py" --spec "$SPEC" --depth 20 --power-cycles 0 --dt 10
RC=$?
set -e
if [ "$RC" -ne 1 ]; then
  echo "ERROR: expected exit code 1 on latch_dominance.py, got $RC" >&2
  exit 1
fi

echo ""
echo "[5/7] Verifying repaired controller_fixed.py (pytest + SMT BMC + 10,000-trace fuzz)..."
CONTROLLER_PATH="$DEMO/controller_fixed.py" pytest -q "$DEMO/test_controller.py"
"$ESTOP" verify "$DEMO/controller_fixed.py" --spec "$SPEC" --depth 30 --power-cycles 1 --dt-range 5..20
"$ESTOP" fuzz "$DEMO/controller_fixed.py" --spec "$SPEC" --seed 42 --traces 10000 --power-cycles 1 --dt-range 5..20

echo ""
echo "[6/7] Proving refactored controller_refactored.py matches controller_fixed.py bit-for-bit..."
"$ESTOP" equiv "$DEMO/controller_fixed.py" "$DEMO/controller_refactored.py" --spec "$SPEC" --depth 20 --power-cycles 1

echo ""
echo "[7/7] Legacy PLC (.st) -> Python migration equivalence (catching dropped Retain bug, then proving fix)..."
MIG="$ROOT/demo/legacy_migration"
set +e
"$ESTOP" equiv "$MIG/legacy_interlock.st" "$MIG/migrated_buggy.py" --ignore-case --depth 15 --power-cycles 1 --dt-range 5..20
RC=$?
set -e
if [ "$RC" -ne 1 ]; then
  echo "ERROR: expected exit code 1 on legacy_interlock.st vs migrated_buggy.py, got $RC" >&2
  exit 1
fi
"$ESTOP" equiv "$MIG/legacy_interlock.st" "$MIG/migrated_fixed.py" --ignore-case --depth 25 --power-cycles 1 --dt-range 5..20

echo ""
echo "========================================================================"
echo "  ALL DEMO CHECKS PASSED!"
echo "========================================================================"
