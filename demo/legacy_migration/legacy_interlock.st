(* Legacy IEC 61131-3 Structured Text Pump & Overpressure Interlock *)
PROGRAM LegacyPumpInterlock
VAR_INPUT
    EStop : BOOL := FALSE;
    StartCmd : BOOL := FALSE;
    ResetCmd : BOOL := FALSE;
    PressureKpa : DINT := 0;
END_VAR

VAR_OUTPUT
    PumpRun : BOOL := FALSE;
    Alarm : BOOL := FALSE;
END_VAR

VAR
    PrimeTimer : TON;
    PumpLatch : RS;
    ResetEdge : R_TRIG;
END_VAR

VAR RETAIN
    (* Fault latch survives power loss until explicitly reset *)
    FaultLatch : RS;
END_VAR

ResetEdge(CLK := ResetCmd);
FaultLatch(
    S := EStop OR (PressureKpa > 400),
    R1 := ResetEdge.Q AND NOT EStop AND (PressureKpa <= 400)
);
PrimeTimer(IN := StartCmd AND NOT FaultLatch.Q, PT := T#30ms);
PumpLatch(S := PrimeTimer.Q, R1 := FaultLatch.Q OR EStop);

PumpRun := PumpLatch.Q;
Alarm := FaultLatch.Q;
END_PROGRAM
