"""AI-Migrated Python Controller (BUGGY: dropped Retain on FaultLatch)."""

from dataclasses import dataclass
from estop_rt import R_TRIG, RS, TON, r_trig, rs, ton


@dataclass
class Inputs:
    estop: bool = False
    startcmd: bool = False
    resetcmd: bool = False
    pressurekpa: int = 0


@dataclass
class Outputs:
    pumprun: bool = False
    alarm: bool = False


@dataclass
class State:
    prime_timer: TON = ton(30)
    pump_latch: RS = rs()
    reset_edge: R_TRIG = r_trig()
    # BUG: Forgot `Retain[RS]` during PLC-to-Python migration!
    # A PowerCycle silently clears the latched fault alarm.
    fault_latch: RS = rs()


def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    reset_rising = st.reset_edge.step(inp.resetcmd)
    overpressure = inp.pressurekpa > 400
    fault = st.fault_latch.step(
        inp.estop or overpressure,
        reset_rising and (not inp.estop) and (not overpressure),
    )
    primed = st.prime_timer.step(inp.startcmd and (not fault), dt_ms)
    out.pumprun = st.pump_latch.step(primed, fault or inp.estop)
    out.alarm = fault
