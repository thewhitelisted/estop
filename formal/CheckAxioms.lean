import EstopKernel

-- Group 1: Checked BitVec arithmetic (all 4 widths, refinement + iff completeness) & casts
#print axioms EstopKernel.addNoOverflow32_iff
#print axioms EstopKernel.checked_add32_refines_int
#print axioms EstopKernel.subNoOverflow32_iff
#print axioms EstopKernel.checked_sub32_refines_int
#print axioms EstopKernel.negNoOverflow32_iff
#print axioms EstopKernel.checked_neg32_refines_int
#print axioms EstopKernel.mulNoOverflow32_iff
#print axioms EstopKernel.checked_mul32_refines_int
#print axioms EstopKernel.uaddNoOverflow32_iff
#print axioms EstopKernel.checked_uadd32_refines_nat
#print axioms EstopKernel.usubNoOverflow32_iff
#print axioms EstopKernel.checked_usub32_refines_nat
#print axioms EstopKernel.umulNoOverflow32_iff
#print axioms EstopKernel.checked_umul32_refines_nat
#print axioms EstopKernel.checked_add16_refines_int
#print axioms EstopKernel.checked_sub16_refines_int
#print axioms EstopKernel.checked_neg16_refines_int
#print axioms EstopKernel.checked_mul16_refines_int
#print axioms EstopKernel.checked_uadd16_refines_nat
#print axioms EstopKernel.checked_usub16_refines_nat
#print axioms EstopKernel.checked_umul16_refines_nat
#print axioms EstopKernel.cast_i16_to_i32_exact
#print axioms EstopKernel.cast_u16_to_u32_exact
#print axioms EstopKernel.cast_u16_to_i32_exact
#print axioms EstopKernel.cast_i32_to_i16_checked
#print axioms EstopKernel.cast_i32_to_u16_checked
#print axioms EstopKernel.cast_i32_to_u32_checked
#print axioms EstopKernel.cast_u32_to_i32_checked
#print axioms EstopKernel.cast_u32_to_u16_checked
#print axioms EstopKernel.cast_u32_to_i16_checked
#print axioms EstopKernel.cast_i16_to_u16_checked
#print axioms EstopKernel.cast_i16_to_u32_checked
#print axioms EstopKernel.cast_u16_to_i16_checked

-- Group 2: Overflow-free floored division & bvsmod (32-bit, 16-bit, unsigned, identity)
#print axioms EstopKernel.bvFloorDiv32_refines_fdiv
#print axioms EstopKernel.bvFloorDiv16_refines_fdiv
#print axioms EstopKernel.bvSmod32_refines_fmod
#print axioms EstopKernel.bvSmod16_refines_fmod
#print axioms EstopKernel.bvFloorDiv32_mul_add_smod
#print axioms EstopKernel.bvUdiv_refines_nat
#print axioms EstopKernel.bvUrem_refines_nat

-- Group 3: Control primitives (BitVec32 satMin, timers, SR/RS, R_TRIG/F_TRIG, PowerCycle)
#print axioms EstopKernel.satMin32_overflow_free_and_exact
#print axioms EstopKernel.tonStep_preserves_bounds
#print axioms EstopKernel.tofStep_preserves_bounds
#print axioms EstopKernel.tpStep_preserves_bounds
#print axioms EstopKernel.sr_set_dominant
#print axioms EstopKernel.rs_reset_dominant
#print axioms EstopKernel.rTrig_scan0_fires_iff_true
#print axioms EstopKernel.rTrig_no_double_fire
#print axioms EstopKernel.fTrig_scan0_never_fires
#print axioms EstopKernel.powerCycle_preserves_retain
#print axioms EstopKernel.powerCycle_preserves_observer
#print axioms EstopKernel.powerCycle_resets_volatile

-- Group 4: [[within]] monitor, k-induction domain invariant, and vacuity guard exactness
#print axioms EstopKernel.within_monitor_sound_and_complete
#print axioms EstopKernel.withinDomainInv_init
#print axioms EstopKernel.withinDomainInv_step
#print axioms EstopKernel.vacuity_guard_exact
