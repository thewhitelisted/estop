"""Bug Variant 2: Skipped Conditional Timer (`purge_ton` only stepped inside `Phase.PURGE`).

All 9 single-batch pytest unit tests PASS — yet aborting mid-purge leaves `purge_ton.et`
frozen so the next batch skips the full purge duration!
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


def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    overpressure = inp.pressure_kpa > MAX_PRESSURE_KPA
    fault_cond = inp.estop or overpressure or (not inp.lid_closed)
    reset_edge = st.reset_trig.step(inp.reset_btn)
    active = st.run_latch.step(inp.start_btn and not fault_cond, fault_cond)

    if fault_cond:
        st.phase = Phase.FAULT
    elif st.phase == Phase.FAULT:
        if reset_edge and not fault_cond:
            st.phase = Phase.IDLE

    if st.phase == Phase.IDLE and active and not fault_cond:
        st.phase = Phase.PURGE

    vent_hold = st.vent_tof.step(overpressure, dt_ms)

    # BUG: `purge_ton` is only called inside `if st.phase == Phase.PURGE:`!
    # An E-stop mid-purge freezes `et` instead of resetting it to 0.
    if st.phase == Phase.PURGE:
        if st.purge_ton.step(True, dt_ms):
            st.phase = Phase.FILL
    elif st.phase == Phase.FILL:
        if inp.pressure_kpa >= FILL_PRESSURE_KPA:
            st.phase = Phase.REACT
    elif st.phase == Phase.REACT:
        if inp.temp_c >= TARGET_TEMP_C:
            st.run_latch.step(False, True)
            st.phase = Phase.IDLE

    if st.phase == Phase.FAULT:
        out.intake_valve = False
        out.heater_on = False
        out.vent_valve = overpressure or vent_hold
        out.alarm = True
    elif st.phase == Phase.PURGE:
        out.intake_valve = False
        out.heater_on = False
        out.vent_valve = True
        out.alarm = False
    elif st.phase == Phase.FILL:
        out.vent_valve = False
        out.intake_valve = not vent_hold
        out.heater_on = False
        out.alarm = False
    elif st.phase == Phase.REACT:
        out.intake_valve = False
        out.vent_valve = False
        out.heater_on = True
        out.alarm = False
    else:
        out.intake_valve = False
        out.heater_on = False
        out.vent_valve = vent_hold
        out.alarm = False
