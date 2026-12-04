use estop::eval::{EvalWorkspace, MachineState};
use estop::frontend::compile_python;
use estop::ir::Val;

#[test]
fn compile_and_eval_short_circuit_stateful_fb_and_guarded_div() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import TON, ton

@dataclass
class Inputs:
    auto: bool = False
    run: bool = False
    a: int = 0
    b: int = 0

@dataclass
class Outputs:
    ready: bool = False
    high_ratio: bool = False

@dataclass
class State:
    t1: TON = ton(20)

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    if inp.auto and st.t1.step(inp.run, dt_ms):
        out.ready = True
    else:
        out.ready = False

    if inp.b != 0 and (inp.a // inp.b > 5):
        out.high_ratio = True
    else:
        out.high_ratio = False
"#;

    let m = compile_python(src, "short_circuit.py").expect("should compile");
    let mut st = MachineState::cold_start(&m);
    let mut ws = EvalWorkspace::new(&m);

    // Scan 0: auto=True, run=True, b=0 => t1 rising edge (et=0, q=False), NO div-by-zero!
    let v = ws.step(
        &m,
        &mut st,
        &[Val::Bool(true), Val::Bool(true), Val::I32(100), Val::I32(0)],
        10,
        false,
    );
    assert!(v.is_empty(), "guarded div-by-zero must not fire");
    assert_eq!(st.outputs[0], Val::Bool(false));
    assert_eq!(st.outputs[1], Val::Bool(false));

    // Scan 1: auto=False, run=True => short-circuit skips t1.step(), et MUST stay frozen at 0!
    let v = ws.step(
        &m,
        &mut st,
        &[
            Val::Bool(false),
            Val::Bool(true),
            Val::I32(100),
            Val::I32(10),
        ],
        10,
        false,
    );
    assert!(v.is_empty());
    assert_eq!(st.outputs[0], Val::Bool(false));
    assert_eq!(st.outputs[1], Val::Bool(true)); // 100 // 10 == 10 > 5

    // Scan 2: auto=True, run=True => t1 advances to et=10 (still < 20)
    ws.step(
        &m,
        &mut st,
        &[Val::Bool(true), Val::Bool(true), Val::I32(10), Val::I32(10)],
        10,
        false,
    );
    assert_eq!(st.outputs[0], Val::Bool(false));

    // Scan 3: auto=True, run=True => t1 reaches et=20 >= 20 => ready=True
    ws.step(
        &m,
        &mut st,
        &[Val::Bool(true), Val::Bool(true), Val::I32(10), Val::I32(10)],
        10,
        false,
    );
    assert_eq!(st.outputs[0], Val::Bool(true));
}

#[test]
fn compile_and_eval_scoped_helper_return_chained_cmp_and_for_unroll() {
    let src = r#"
from dataclasses import dataclass
from enum import Enum
from estop_rt import Retain, SR, sr, i16, i32

MAX_TEMP = 100

class Phase(Enum):
    IDLE = 0
    RUN = 1

@dataclass
class Inputs:
    temp: int = 0
    set_run: bool = False
    stop: bool = False

@dataclass
class Outputs:
    clamped: int = 0
    in_range: bool = False
    sum_idx: int = 0
    running: bool = False

@dataclass
class State:
    phase: Phase = Phase.IDLE
    latch: Retain[SR] = sr()

def clamp_temp(x: int) -> int:
    if x < 0:
        return 0
    if x > MAX_TEMP:
        return MAX_TEMP
    return x

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    # Early return inside clamp_temp must NOT terminate scan()!
    out.clamped = clamp_temp(inp.temp)
    out.in_range = 0 <= inp.temp < MAX_TEMP

    acc: int = 0
    for i in range(1, 5):
        acc += i
    out.sum_idx = acc

    if inp.stop:
        out.running = False
        return

    out.running = st.latch.step(inp.set_run, False)
    if out.running:
        st.phase = Phase.RUN
"#;

    let m = compile_python(src, "helper_and_loop.py").expect("should compile");
    let mut st = MachineState::cold_start(&m);
    let mut ws = EvalWorkspace::new(&m);

    // temp=-5 triggers early return in clamp_temp; scan() still runs to completion
    let v = ws.step(
        &m,
        &mut st,
        &[Val::I32(-5), Val::Bool(true), Val::Bool(false)],
        10,
        false,
    );
    assert!(v.is_empty());
    assert_eq!(st.outputs[0], Val::I32(0)); // clamped
    assert_eq!(st.outputs[1], Val::Bool(false)); // 0 <= -5 < 100
    assert_eq!(st.outputs[2], Val::I32(10)); // 1+2+3+4
    assert_eq!(st.outputs[3], Val::Bool(true)); // running

    // PowerCycle preserves Retain[SR] latch, resets Phase to IDLE and outputs to defaults
    let v = ws.step(
        &m,
        &mut st,
        &[Val::I32(50), Val::Bool(false), Val::Bool(false)],
        10,
        true,
    );
    assert!(v.is_empty());
    assert_eq!(st.outputs[0], Val::I32(50));
    assert_eq!(st.outputs[1], Val::Bool(true));
    assert_eq!(st.outputs[3], Val::Bool(true)); // Retained SR kept q=True!

    // Early return in scan() when stop=True prevents latch from setting running=True
    ws.step(
        &m,
        &mut st,
        &[Val::I32(200), Val::Bool(true), Val::Bool(true)],
        10,
        false,
    );
    assert_eq!(st.outputs[0], Val::I32(100));
    assert_eq!(st.outputs[3], Val::Bool(false));
}

#[test]
fn chained_comparison_evaluates_middle_operand_once() {
    let src = r#"
from dataclasses import dataclass
from estop_rt import TON, ton

@dataclass
class Inputs:
    x: int = 0

@dataclass
class Outputs:
    ok: bool = False

@dataclass
class State:
    pass

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.ok = 0 < (inp.x + 1) <= 10
"#;
    let m = compile_python(src, "chain.py").expect("should compile");
    // Only 1 add_overflow obligation should exist for `(inp.x + 1)`
    let add_obs = m
        .obligations
        .iter()
        .filter(|o| o.name == "add_overflow")
        .count();
    assert_eq!(add_obs, 1, "middle operand must be evaluated exactly once");
}

#[test]
fn supports_field_default_and_helper_return_inside_for_loop() {
    let src = r#"
from dataclasses import dataclass, field
from estop_rt import Retain

@dataclass
class Inputs:
    x: int = field(default=5)

@dataclass
class Outputs:
    y: int = field(default=0)

@dataclass
class State:
    cnt: Retain[int] = field(default=10)

def first_val(a: int) -> int:
    for i in range(3):
        return a + i

def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    out.y = first_val(inp.x) + st.cnt
"#;
    let m = compile_python(src, "field_and_for_ret.py").expect("should compile");
    let mut st = MachineState::cold_start(&m);
    let mut ws = EvalWorkspace::new(&m);
    let v = ws.step(&m, &mut st, &[Val::I32(5)], 10, false);
    assert!(v.is_empty());
    assert_eq!(st.outputs[0], Val::I32(15));
}

fn assert_rejects(src: &str, expected_substr: &str) {
    let err = compile_python(src, "bad.py").expect_err("expected compilation failure");
    assert!(
        err.message.contains(expected_substr),
        "expected error containing `{expected_substr}`, got: `{err}`"
    );
}

#[test]
fn rejects_forbidden_constructs_with_clean_diagnostics() {
    let base_header = r#"
from dataclasses import dataclass
from estop_rt import TON, ton, u32, i16

@dataclass
class Inputs:
    x: int = 0
    u: u32 = 0
    b: bool = False

@dataclass
class Outputs:
    y: int = 0
    ok: bool = False

@dataclass
class State:
    t1: TON = ton(10)
    a16: i16 = 0
"#;

    // 1. Forbidden import
    assert_rejects(
        &format!(
            "import math\n{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    pass\n"
        ),
        "bare `import` is not allowed",
    );
    assert_rejects(
        &format!(
            "from os import path\n{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    pass\n"
        ),
        "not in allowlist",
    );

    // 2. Retain on Outputs
    assert_rejects(
        r#"
from dataclasses import dataclass
from estop_rt import Retain
@dataclass
class Inputs:
    x: bool = False
@dataclass
class Outputs:
    y: Retain[bool] = False
@dataclass
class State:
    pass
def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    pass
"#,
        "only allowed on `State`",
    );

    // 3. Write to inp.*, dt_ms, loop index (assign and aug-assign)
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    inp.x = 1\n"
        ),
        "read-only input",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    inp.x += 1\n"
        ),
        "read-only input",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    dt_ms += 1\n"
        ),
        "cannot mutate scan parameter `dt_ms`",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    for i in range(4):\n        i += 1\n"
        ),
        "loop index variable `i`",
    );

    // 4. `is` / `is not`
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.ok = inp.b is True\n"
        ),
        "use `==`/`!=`",
    );

    // 5. range step=0 and >64 iters
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    for i in range(0, 10, 0):\n        pass\n"
        ),
        "step argument must not be 0",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    for i in range(65):\n        pass\n"
        ),
        "max unroll limit",
    );

    // 6. Implicit truthiness, bool-as-int, mixed width
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    if inp.x:\n        pass\n"
        ),
        "implicit truthiness",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = inp.b + 1\n"
        ),
        "cannot combine Bool with integer literal",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = st.a16 + inp.x\n"
        ),
        "mixed operand types",
    );

    // 7. Forbidden ops: /, **, <<, &, ~, unsigned unary -
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = inp.x / 2\n"
        ),
        "float division `/` is forbidden",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = inp.x ** 2\n"
        ),
        "exponentiation `**`",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = inp.x << 1\n"
        ),
        "bit-shift",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = inp.x & 1\n"
        ),
        "bitwise",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    z = -inp.u\n"
        ),
        "unary `-` is forbidden on unsigned",
    );

    // 8. Definite assignment across branches
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    if inp.b:\n        z = 1\n    out.y = z\n"
        ),
        "not definitely assigned",
    );

    // 9. Recursion in helper
    assert_rejects(
        &format!(
            "{base_header}\ndef rec(n: int) -> int:\n    return rec(n - 1)\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    out.y = rec(inp.x)\n"
        ),
        "recursion detected",
    );

    // 10. Timer step with literal instead of dt_ms parameter
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    st.t1.step(inp.b, 10)\n"
        ),
        "scan parameter directly",
    );

    // 11. while loop, float, list
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    while inp.b:\n        pass\n"
        ),
        "`while` loops are forbidden",
    );
    assert_rejects(
        &format!(
            "{base_header}\ndef scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:\n    z = 1.5\n"
        ),
        "`float` literals are forbidden",
    );
}
