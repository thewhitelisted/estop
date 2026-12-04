#!/usr/bin/env python3
"""Closed-loop LLM repair harness for `estop` (Python stdlib only).

Feeds structured `estop verify --format json` / `estop fuzz --format json`
counterexamples back to an LLM API (OpenAI-compatible or Anthropic) until
a candidate patch passes ALL THREE gates:
  1. `pytest` (prevents trivial all-False actuator cheating)
  2. `estop verify` (bounded SMT proof, non-vacuous)
  3. `estop fuzz` (zero-fault seeded physical fault fuzzing)

Use `--mock` for a zero-API-key end-to-end self-test.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / "demo" / "batch_reactor"


def run_cmd(cmd: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    merged = os.environ.copy()
    if env:
        merged.update(env)
    return subprocess.run(cmd, text=True, capture_output=True, env=merged)


def evaluate_candidate(
    estop_bin: str,
    candidate: Path,
    spec: Path,
    test_file: Path,
    depth: int,
    traces: int,
) -> tuple[bool, str]:
    # Gate 1: pytest functional suite
    py = run_cmd(
        [sys.executable, "-m", "pytest", "-q", str(test_file)],
        env={"CONTROLLER_PATH": str(candidate), "PYTHONPATH": str(ROOT)},
    )
    if py.returncode != 0:
        return False, f"pytest failed:\n{py.stdout}\n{py.stderr}"

    # Gate 2: SMT bounded model check
    ver = run_cmd([
        estop_bin,
        "--format",
        "json",
        "verify",
        str(candidate),
        "--spec",
        str(spec),
        "--depth",
        str(depth),
        "--power-cycles",
        "1",
        "--dt-range",
        "5..20",
    ])
    if ver.returncode != 0:
        return False, f"estop verify failed (exit {ver.returncode}):\n{ver.stdout}\n{ver.stderr}"

    # Gate 3: Seeded physical fault fuzzer
    fz = run_cmd([
        estop_bin,
        "--format",
        "json",
        "fuzz",
        str(candidate),
        "--spec",
        str(spec),
        "--seed",
        "42",
        "--traces",
        str(traces),
        "--power-cycles",
        "1",
        "--dt-range",
        "5..20",
    ])
    if fz.returncode != 0:
        return False, f"estop fuzz failed (exit {fz.returncode}):\n{fz.stdout}\n{fz.stderr}"

    return True, "ALL GATES PASSED (pytest + estop verify + estop fuzz)"


def call_llm(prompt: str) -> str:
    if api_key := os.environ.get("OPENAI_API_KEY"):
        url = os.environ.get("OPENAI_BASE_URL", "https://api.openai.com/v1/chat/completions")
        model = os.environ.get("OPENAI_MODEL", "gpt-4o-mini")
        body = json.dumps({
            "model": model,
            "temperature": 0,
            "messages": [{"role": "user", "content": prompt}],
        }).encode()
        req = urllib.request.Request(
            url,
            data=body,
            headers={"Authorization": f"Bearer {api_key}", "Content-Type": "application/json"},
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            data = json.loads(resp.read().decode())
        return data["choices"][0]["message"]["content"]

    if api_key := os.environ.get("ANTHROPIC_API_KEY"):
        model = os.environ.get("ANTHROPIC_MODEL", "claude-3-5-sonnet-latest")
        body = json.dumps({
            "model": model,
            "max_tokens": 4096,
            "messages": [{"role": "user", "content": prompt}],
        }).encode()
        req = urllib.request.Request(
            "https://api.anthropic.com/v1/messages",
            data=body,
            headers={
                "x-api-key": api_key,
                "anthropic-version": "2023-06-01",
                "Content-Type": "application/json",
            },
        )
        with urllib.request.urlopen(req, timeout=60) as resp:
            data = json.loads(resp.read().decode())
        return data["content"][0]["text"]

    raise RuntimeError("Set OPENAI_API_KEY or ANTHROPIC_API_KEY, or pass --mock")


def extract_python_block(text: str) -> str:
    m = re.search(r"```(?:python)?\s*\n(.*?)```", text, re.DOTALL)
    return m.group(1) if m else text


def main() -> int:
    ap = argparse.ArgumentParser(description="Closed-loop formal repair harness for estop")
    ap.add_argument("--controller", type=Path, default=DEMO / "controller_buggy.py")
    ap.add_argument("--spec", type=Path, default=DEMO / "spec.toml")
    ap.add_argument("--tests", type=Path, default=DEMO / "test_controller.py")
    ap.add_argument("--max-iters", type=int, default=3)
    ap.add_argument("--depth", type=int, default=30)
    ap.add_argument("--traces", type=int, default=5000)
    ap.add_argument("--mock", action="store_true", help="Zero-API-key self-test using controller_fixed.py")
    args = ap.parse_args()

    estop_bin = str(ROOT / "target" / "release" / "estop")
    if not Path(estop_bin).exists():
        estop_bin = str(ROOT / "target" / "debug" / "estop")
    if not Path(estop_bin).exists():
        subprocess.run(["cargo", "build", "--manifest-path", str(ROOT / "Cargo.toml")], check=True)
        estop_bin = str(ROOT / "target" / "debug" / "estop")

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "candidate.py"
        shutil.copyfile(args.controller, work)

        for it in range(1, args.max_iters + 1):
            ok, feedback = evaluate_candidate(
                estop_bin, work, args.spec, args.tests, args.depth, args.traces
            )
            if ok:
                print(f"[iter {it}] SUCCESS: {feedback}")
                return 0

            print(f"[iter {it}] FAILED — feeding structured counterexample back for repair...")
            if args.mock:
                # Deterministic offline self-test: apply verified patch from controller_fixed.py
                shutil.copyfile(DEMO / "controller_fixed.py", work)
                continue

            prompt = (
                "Fix the following deterministic Python industrial controller so it passes "
                "all pytest unit tests AND satisfies the estop safety specification.\n\n"
                f"=== spec.toml ===\n{args.spec.read_text()}\n\n"
                f"=== controller.py ===\n{work.read_text()}\n\n"
                f"=== estop failure report ===\n{feedback}\n\n"
                "Return ONLY the complete repaired Python file inside a ```python``` block."
            )
            patched = extract_python_block(call_llm(prompt))
            work.write_text(patched)

    print("FAILED: max repair iterations exhausted", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
