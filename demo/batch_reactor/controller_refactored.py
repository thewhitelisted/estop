"""Pressurized Chemical Batch Reactor — Refactored Controller (for `estop equiv`).

Reorganized with pure helper functions and decoupled internal logic;
proven bit-for-bit I/O equivalent to `controller_fixed.py` before cutover.
"""

from dataclasses import dataclass
from enum import Enum
from estop_rt import R_TRIG, RS, TOF, TON, r_trig, rs, tof, ton

MAX_PRESSURE_KPA = 500
FILL_PRESSURE_KPA = 250
TARGET_TEMP_C = 120
PURGE_MS = 30
VENT_TOF_MS = 20


class Phase(Enum):
    IDLE = 0
    PURGE = 1
    FILL = 2
    REACT = 3
    FAULT = 4


@dataclass
class Inputs:
    estop: bool = False
    start_btn: bool = False
    reset_btn: bool = False
    lid_closed: bool = True
    pressure_kpa: int = 0
    temp_c: int = 25


@dataclass
class Outputs:
    intake_valve: bool = False
    vent_valve: bool = False
    heater_on: bool = False
    alarm: bool = False


@dataclass
class State:
    phase: Phase = Phase.IDLE
    purge_ton: TON = ton(PURGE_MS)
    vent_tof: TOF = tof(VENT_TOF_MS)
    run_latch: RS = rs()
    reset_trig: R_TRIG = r_trig()


def is_overpressure(pressure_kpa: int) -> bool:
    return pressure_kpa > MAX_PRESSURE_KPA


def has_fault(estop: bool, lid_closed: bool, pressure_kpa: int) -> bool:
    if estop:
        return True
    if not lid_closed:
        return True
    return is_overpressure(pressure_kpa)


def next_active_phase(
    cur: Phase, purge_complete: bool, pressure_kpa: int, temp_c: int
) -> Phase:
    if cur == Phase.PURGE:
        return Phase.FILL if purge_complete else Phase.PURGE
    if cur == Phase.FILL:
        return Phase.REACT if pressure_kpa >= FILL_PRESSURE_KPA else Phase.FILL
    if cur == Phase.REACT:
        return Phase.IDLE if temp_c >= TARGET_TEMP_C else Phase.REACT
    return cur


def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    overp = is_overpressure(inp.pressure_kpa)
    fault = has_fault(inp.estop, inp.lid_closed, inp.pressure_kpa)
    reset_edge = st.reset_trig.step(inp.reset_btn)
    active = st.run_latch.step(inp.start_btn and not fault, fault)

    if fault:
        st.phase = Phase.FAULT
    elif st.phase == Phase.FAULT and reset_edge:
        st.phase = Phase.IDLE

    if st.phase == Phase.IDLE and active and not fault:
        st.phase = Phase.PURGE

    purge_complete = st.purge_ton.step(st.phase == Phase.PURGE, dt_ms)
    vent_hold = st.vent_tof.step(overp, dt_ms)

    if st.phase == Phase.REACT and inp.temp_c >= TARGET_TEMP_C:
        st.run_latch.step(False, True)
    st.phase = next_active_phase(st.phase, purge_complete, inp.pressure_kpa, inp.temp_c)

    out.alarm = st.phase == Phase.FAULT
    out.heater_on = st.phase == Phase.REACT
    out.intake_valve = (st.phase == Phase.FILL) and (not vent_hold)
    if st.phase == Phase.PURGE:
        out.vent_valve = True
    elif st.phase == Phase.FAULT:
        out.vent_valve = overp or vent_hold
    elif st.phase == Phase.IDLE:
        out.vent_valve = vent_hold
    else:
        out.vent_valve = False
