"""Realistic LLM-written scan-cycle unit tests for the Pressurized Chemical Batch Reactor.

Target controller is selectable via `CONTROLLER_MODULE` env var (defaults to `controller_buggy`).
Every test passes on `controller_buggy.py`, `bugs/skipped_purge_timer.py`,
`bugs/latch_dominance.py`, AND `controller_fixed.py` — demonstrating why unit tests
written by the same AI assistant miss multi-cycle physical fault bugs.
"""

import importlib.util
import os
from pathlib import Path

import pytest


def _load_controller():
    here = Path(__file__).resolve().parent
    target = os.environ.get("CONTROLLER_PATH", str(here / "controller_buggy.py"))
    spec = importlib.util.spec_from_file_location("target_controller", target)
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture
def ctrl():
    return _load_controller()


def test_cold_start_idle_and_safe(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.IDLE
    assert not out.intake_valve
    assert not out.vent_valve
    assert not out.heater_on
    assert not out.alarm


def test_full_normal_batch_cycle_idle_purge_fill_react_idle(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    # Scan 0: press start -> PURGE (et=0, vent open)
    ctrl.scan(ctrl.Inputs(start_btn=True), st, out, 10)
    assert st.phase == ctrl.Phase.PURGE
    assert out.vent_valve and not out.intake_valve

    # Scans 1..3: purge accumulates 10, 20, 30ms -> transitions to FILL on scan 3
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.PURGE
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.PURGE
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.FILL
    assert out.intake_valve and not out.vent_valve

    # Fill completes at 250 kPa -> REACT (heater on)
    ctrl.scan(ctrl.Inputs(pressure_kpa=250), st, out, 10)
    assert st.phase == ctrl.Phase.REACT
    assert out.heater_on and not out.intake_valve

    # Reaction completes at 120 C -> IDLE
    ctrl.scan(ctrl.Inputs(pressure_kpa=250, temp_c=120), st, out, 10)
    assert st.phase == ctrl.Phase.IDLE
    assert not out.heater_on and not out.intake_valve


def test_estop_during_fill_shuts_down_immediately(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(start_btn=True), st, out, 10)
    for _ in range(3):
        ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.FILL

    ctrl.scan(ctrl.Inputs(estop=True), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT
    assert not out.intake_valve
    assert not out.heater_on
    assert out.alarm


def test_estop_during_react_disables_heater(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(start_btn=True), st, out, 10)
    for _ in range(3):
        ctrl.scan(ctrl.Inputs(), st, out, 10)
    ctrl.scan(ctrl.Inputs(pressure_kpa=260), st, out, 10)
    assert st.phase == ctrl.Phase.REACT and out.heater_on

    ctrl.scan(ctrl.Inputs(estop=True, pressure_kpa=260), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT
    assert not out.heater_on
    assert out.alarm


def test_overpressure_opens_vent_and_closes_intake(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(start_btn=True), st, out, 10)
    for _ in range(3):
        ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.FILL

    ctrl.scan(ctrl.Inputs(pressure_kpa=550), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT
    assert out.vent_valve
    assert not out.intake_valve
    assert not out.heater_on
    assert out.alarm


def test_lid_open_prevents_start_and_triggers_fault(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(lid_closed=False), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT
    assert not out.intake_valve
    assert not out.heater_on
    assert out.alarm


def test_fault_reset_requires_rising_edge_and_clear_faults(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    # Enter fault with reset_btn held True
    ctrl.scan(ctrl.Inputs(estop=True, reset_btn=True), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT

    # Clear estop while reset_btn still held -> stays in FAULT (no rising edge)
    ctrl.scan(ctrl.Inputs(estop=False, reset_btn=True), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT

    # Release reset_btn, then press again -> clears to IDLE
    ctrl.scan(ctrl.Inputs(reset_btn=False), st, out, 10)
    assert st.phase == ctrl.Phase.FAULT
    ctrl.scan(ctrl.Inputs(reset_btn=True), st, out, 10)
    assert st.phase == ctrl.Phase.IDLE
    assert not out.alarm


def test_valve_mutual_exclusion_during_overpressure_vent_hold(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(pressure_kpa=600), st, out, 10)
    assert out.vent_valve and not out.intake_valve
    ctrl.scan(ctrl.Inputs(pressure_kpa=100, reset_btn=True), st, out, 10)
    assert not (out.intake_valve and out.vent_valve)


def test_purge_does_not_complete_early(ctrl):
    st, out = ctrl.State(), ctrl.Outputs()
    ctrl.scan(ctrl.Inputs(start_btn=True), st, out, 10)
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    ctrl.scan(ctrl.Inputs(), st, out, 10)
    assert st.phase == ctrl.Phase.PURGE
    assert not out.intake_valve
