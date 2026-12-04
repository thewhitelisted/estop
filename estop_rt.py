"""Zero-dependency Python runtime shim for `estop` deterministic controllers.

Provides fixed-width integer cast helpers, `Retain[T]` typing marker,
IEC 61131-3 function blocks (TON, TOF, TP, SR, RS, R_TRIG, F_TRIG),
and dataclass-safe factory helpers so `controller.py` executes unmodified
under CPython `pytest`.
"""

from __future__ import annotations

from dataclasses import field
from typing import Any, Generic, TypeVar

T = TypeVar("T")


class Retain(Generic[T]):
    """Type marker for state fields preserved across PowerCycle faults."""


class _BoundedInt(int):
    _MIN: int = 0
    _MAX: int = 0

    def __new__(cls, value: int = 0) -> "_BoundedInt":
        if isinstance(value, bool):
            raise TypeError(f"cannot cast bool to {cls.__name__}")
        iv = int(value)
        if iv < cls._MIN or iv > cls._MAX:
            raise OverflowError(
                f"{iv} out of range for {cls.__name__} [{cls._MIN}, {cls._MAX}]"
            )
        return super().__new__(cls, iv)


class i16(_BoundedInt):
    _MIN = -32768
    _MAX = 32767


class u16(_BoundedInt):
    _MIN = 0
    _MAX = 65535


class i32(_BoundedInt):
    _MIN = -2147483648
    _MAX = 2147483647


class u32(_BoundedInt):
    _MIN = 0
    _MAX = 4294967295


def _check_pt(pt_ms: int) -> int:
    if isinstance(pt_ms, bool) or not isinstance(pt_ms, int):
        raise TypeError("pt_ms must be an int")
    if pt_ms < 0 or pt_ms > i32._MAX:
        raise ValueError(f"pt_ms must be in [0, {i32._MAX}], got {pt_ms}")
    return int(pt_ms)


def _check_dt(dt_ms: int) -> int:
    if isinstance(dt_ms, bool) or not isinstance(dt_ms, int):
        raise TypeError("dt_ms must be an int")
    if dt_ms < 1 or dt_ms > i32._MAX:
        raise ValueError(f"dt_ms must be in [1, {i32._MAX}], got {dt_ms}")
    return int(dt_ms)


def _sat_add_min(et: int, dt_ms: int, pt: int) -> int:
    return pt if dt_ms >= pt - et else et + dt_ms


class TON:
    """On-delay timer with uniform edge-start discrete-time semantics."""

    def __init__(self, pt_ms: int) -> None:
        self._pt: int = _check_pt(pt_ms)
        self._et: int = 0
        self._q: bool = False
        self._was_in: bool = False

    @property
    def q(self) -> bool:
        return self._q

    @property
    def et(self) -> int:
        return self._et

    def step(self, inp: bool, dt_ms: int) -> bool:
        dt = _check_dt(dt_ms)
        if not inp:
            self._et = 0
            self._q = False
            self._was_in = False
        elif not self._was_in:
            self._et = 0
            self._was_in = True
            self._q = self._pt == 0
        else:
            self._et = _sat_add_min(self._et, dt, self._pt)
            self._q = self._et >= self._pt
        return self._q


class TOF:
    """Off-delay timer with cold-start protection and edge-start semantics."""

    def __init__(self, pt_ms: int) -> None:
        self._pt: int = _check_pt(pt_ms)
        self._et: int = 0
        self._q: bool = False
        self._armed: bool = False
        self._was_in: bool = False

    @property
    def q(self) -> bool:
        return self._q

    @property
    def et(self) -> int:
        return self._et

    def step(self, inp: bool, dt_ms: int) -> bool:
        dt = _check_dt(dt_ms)
        if inp:
            self._q = True
            self._et = 0
            self._armed = True
            self._was_in = True
        elif self._was_in:
            self._was_in = False
            self._et = 0
            self._q = self._pt > 0
            self._armed = self._pt > 0
        elif self._armed:
            self._et = _sat_add_min(self._et, dt, self._pt)
            still = self._et < self._pt
            self._q = still
            self._armed = still
        else:
            self._q = False
        return self._q


class TP:
    """Non-retriggerable pulse timer with edge-start semantics."""

    def __init__(self, pt_ms: int) -> None:
        self._pt: int = _check_pt(pt_ms)
        self._et: int = 0
        self._q: bool = False
        self._active: bool = False
        self._prev_in: bool = False

    @property
    def q(self) -> bool:
        return self._q

    @property
    def et(self) -> int:
        return self._et

    def step(self, inp: bool, dt_ms: int) -> bool:
        dt = _check_dt(dt_ms)
        rising = inp and not self._prev_in
        if not self._active and rising:
            if self._pt > 0:
                self._active = True
                self._et = 0
                self._q = True
            else:
                self._q = False
                self._et = 0
        elif self._active:
            self._et = _sat_add_min(self._et, dt, self._pt)
            if self._et >= self._pt:
                self._q = False
                self._active = False
            else:
                self._q = True
        else:
            self._q = False
            if not inp:
                self._et = 0
        self._prev_in = bool(inp)
        return self._q


class SR:
    """Set-dominant bistable latch."""

    def __init__(self) -> None:
        self._q: bool = False

    @property
    def q(self) -> bool:
        return self._q

    def step(self, s1: bool, r: bool) -> bool:
        self._q = bool(s1) or (self._q and not bool(r))
        return self._q


class RS:
    """Reset-dominant bistable latch."""

    def __init__(self) -> None:
        self._q: bool = False

    @property
    def q(self) -> bool:
        return self._q

    def step(self, s: bool, r1: bool) -> bool:
        self._q = (not bool(r1)) and (bool(s) or self._q)
        return self._q


class R_TRIG:
    """Rising-edge detector (fires on Scan 0 if clk starts True)."""

    def __init__(self) -> None:
        self._prev: bool = False
        self._q: bool = False

    @property
    def q(self) -> bool:
        return self._q

    def step(self, clk: bool) -> bool:
        c = bool(clk)
        self._q = c and not self._prev
        self._prev = c
        return self._q


class F_TRIG:
    """Falling-edge detector (does not fire spuriously on Scan 0 if clk is False)."""

    def __init__(self) -> None:
        self._prev: bool = False
        self._q: bool = False

    @property
    def q(self) -> bool:
        return self._q

    def step(self, clk: bool) -> bool:
        c = bool(clk)
        self._q = (not c) and self._prev
        self._prev = c
        return self._q


def ton(pt_ms: int) -> Any:
    return field(default_factory=lambda: TON(pt_ms))


def tof(pt_ms: int) -> Any:
    return field(default_factory=lambda: TOF(pt_ms))


def tp(pt_ms: int) -> Any:
    return field(default_factory=lambda: TP(pt_ms))


def sr() -> Any:
    return field(default_factory=SR)


def rs() -> Any:
    return field(default_factory=RS)


def r_trig() -> Any:
    return field(default_factory=R_TRIG)


def f_trig() -> Any:
    return field(default_factory=F_TRIG)
