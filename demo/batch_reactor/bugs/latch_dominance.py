"""Bug Variant 3: Set-Dominant Latch (`SR`) Race Under Simultaneous `estop` + `start_btn`.

All 9 pytest unit tests PASS (none press `start_btn` and `estop` on the same scan),
yet `SR` gives `start_btn` dominance over `estop`, violating immediate E-stop shutdown!
"""

from dataclasses import dataclass
from enum import Enum
from estop_rt import R_TRIG, SR, TOF, TON, r_trig, sr, tof, ton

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
    # BUG: Set-dominant SR instead of reset-dominant RS!
    run_latch: SR = sr()
    reset_trig: R_TRIG = r_trig()


def scan(inp: Inputs, st: State, out: Outputs, dt_ms: int) -> None:
    overpressure = inp.pressure_kpa > MAX_PRESSURE_KPA
    fault_cond = inp.estop or overpressure or (not inp.lid_closed)
    reset_edge = st.reset_trig.step(inp.reset_btn)

    # BUG: SR gives `inp.start_btn` priority over `fault_cond`!
    active = st.run_latch.step(inp.start_btn, fault_cond)

    if fault_cond and not active:
        st.phase = Phase.FAULT
    elif st.phase == Phase.FAULT:
        if reset_edge and not fault_cond:
            st.phase = Phase.IDLE

    if st.phase == Phase.IDLE and active:
        st.phase = Phase.PURGE

    purge_complete = st.purge_ton.step(st.phase == Phase.PURGE, dt_ms)
    vent_hold = st.vent_tof.step(overpressure, dt_ms)

    if st.phase == Phase.PURGE:
        if purge_complete:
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
