"""Unit tests for the zero-dependency Python runtime shim `estop_rt.py`."""

from dataclasses import dataclass
import pytest

from estop_rt import (
    F_TRIG,
    R_TRIG,
    RS,
    SR,
    TOF,
    TON,
    TP,
    Retain,
    f_trig,
    i16,
    i32,
    r_trig,
    rs,
    sr,
    tof,
    ton,
    tp,
    u16,
    u32,
)


def test_bounded_int_casts():
    assert i16(-32768) == -32768
    assert i16(32767) == 32767
    with pytest.raises(OverflowError):
        i16(32768)
    with pytest.raises(OverflowError):
        i16(-32769)

    assert u16(0) == 0
    assert u16(65535) == 65535
    with pytest.raises(OverflowError):
        u16(-1)
    with pytest.raises(OverflowError):
        u16(65536)

    assert i32(-2147483648) == -2147483648
    assert i32(2147483647) == 2147483647
    with pytest.raises(OverflowError):
        i32(2147483648)

    assert u32(0) == 0
    assert u32(4294967295) == 4294967295
    with pytest.raises(OverflowError):
        u32(-1)

    with pytest.raises(TypeError):
        i32(True)


def test_dataclass_retain_and_factories():
    @dataclass
    class State:
        cnt: Retain[i32] = 0
        t1: TON = ton(20)
        t2: TOF = tof(20)
        t3: TP = tp(20)
        l1: Retain[SR] = sr()
        l2: RS = rs()
        e1: R_TRIG = r_trig()
        e2: F_TRIG = f_trig()

    s1 = State()
    s2 = State()
    assert s1.t1 is not s2.t1
    assert s1.l1 is not s2.l1


def test_ton_edge_start_and_pt_zero():
    # PT = 0 fires immediately on rising edge
    t0 = TON(0)
    assert t0.step(False, 10) is False
    assert t0.step(True, 10) is True
    assert t0.et == 0

    # PT = 20 with dt = 10: rising edge (et=0, Q=False) -> +10 (et=10, Q=False) -> +10 (et=20, Q=True)
    t = TON(20)
    assert t.step(True, 10) is False
    assert t.et == 0
    assert t.step(True, 10) is False
    assert t.et == 10
    assert t.step(True, 10) is True
    assert t.et == 20
    # Saturates at PT
    assert t.step(True, 10) is True
    assert t.et == 20
    # Drop resets
    assert t.step(False, 10) is False
    assert t.et == 0


def test_tof_cold_start_and_off_delay():
    # Cold start: IN=False must yield Q=False, ET=0
    t = TOF(20)
    assert t.step(False, 10) is False
    assert t.et == 0

    # IN=True arms TOF
    assert t.step(True, 10) is True
    assert t.et == 0

    # Falling edge: ET=0, Q=True (PT > 0)
    assert t.step(False, 10) is True
    assert t.et == 0
    # Next scan: ET=10 < 20 -> Q=True
    assert t.step(False, 10) is True
    assert t.et == 10
    # Next scan: ET=20 >= 20 -> Q=False, disarmed
    assert t.step(False, 10) is False
    assert t.et == 20
    # Post-expiry: Q stays False, ET holds PT
    assert t.step(False, 10) is False
    assert t.et == 20

    # PT=0 drops immediately on falling edge
    t0 = TOF(0)
    assert t0.step(True, 10) is True
    assert t0.step(False, 10) is False
    assert t0.et == 0


def test_tp_non_retriggerable_pulse():
    t = TP(20)
    # Rising edge: Q=True, ET=0
    assert t.step(True, 10) is True
    assert t.et == 0
    # Active scan 1: ET=10 < 20 -> Q=True (even if IN drops)
    assert t.step(False, 10) is True
    assert t.et == 10
    # Active scan 2: ET=20 >= 20 -> Q=False, active=False
    assert t.step(True, 10) is False
    assert t.et == 20
    # Holding IN=True must NOT retrigger a second pulse
    assert t.step(True, 10) is False
    assert t.et == 20
    # Dropping IN resets ET to 0
    assert t.step(False, 10) is False
    assert t.et == 0
    # New rising edge retriggers
    assert t.step(True, 10) is True
    assert t.et == 0

    # PT = 0 emits no pulse
    t0 = TP(0)
    assert t0.step(True, 10) is False
    assert t0.et == 0
    assert t0.step(True, 10) is False
    assert t0.et == 0


def test_bistables_and_edge_detectors():
    l_sr = SR()
    assert l_sr.step(True, True) is True  # Set-dominant
    assert l_sr.q is True
    assert l_sr.step(False, True) is False

    l_rs = RS()
    assert l_rs.step(True, False) is True
    assert l_rs.step(True, True) is False  # Reset-dominant
    assert l_rs.q is False

    # R_TRIG fires on scan 0 if clk starts True
    rt = R_TRIG()
    assert rt.step(True) is True
    assert rt.step(True) is False
    assert rt.step(False) is False
    assert rt.step(True) is True

    # F_TRIG does NOT fire on scan 0 if clk starts False
    ft = F_TRIG()
    assert ft.step(False) is False
    assert ft.step(True) is False
    assert ft.step(False) is True
    assert ft.step(False) is False
