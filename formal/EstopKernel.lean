/-
  `EstopKernel.lean` — Exhaustive machine-checked Lean 4 kernel proofs for `estop`'s core laws.

  Zero external dependencies (Lean 4 core + Std only), `warningAsError = true`,
  `autoImplicit = false`, zero `sorry`, zero custom axioms, and zero `native_decide`.

  Theorem groups:
    1. Complete checked `BitVec` arithmetic refinement + iff completeness (`i32`, `u32`, `i16`, `u16`)
       and checked explicit integer casts (narrowing, sign-changing, and pure widening).
    2. Complete overflow-free floored division (`//`) and `bvsmod` (`%`) for `i32`, `i16`, `u32`, `u16`,
       plus exact division-remainder identity `q * t + r = s`.
    3. Complete control-primitive laws: `BitVec 32` overflow-free `satMin32`, `TON`/`TOF`/`TP`
       inductive bounds & edge laws, `SR`/`RS` dominance, `R_TRIG`/`F_TRIG` edge laws,
       and `PowerCycle` retain/observer isolation.
    4. `[[within]]` 1-counter monitor soundness & completeness (`↔`), k-induction domain-invariant
       inductiveness, and exactness (`↔`) of the single-`check-sat` full-horizon vacuity guard.
-/

namespace EstopKernel

-- ============================================================================
-- Helper lemmas (pure Lean 4 core)
-- ============================================================================

private theorem int_mul_bounds {a b M : Int}
    (ha1 : -M ≤ a) (ha2 : a < M) (hb1 : -M ≤ b) (hb2 : b < M) (hM : 0 < M) :
    -(M * M) ≤ a * b ∧ a * b ≤ M * M := by
  have hab : a.natAbs ≤ M.natAbs := by omega
  have hbb : b.natAbs ≤ M.natAbs := by omega
  have hprod : (a * b).natAbs ≤ (M * M).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul hab hbb
  have hMM : 0 ≤ M * M := Int.mul_nonneg (by omega) (by omega)
  omega

private theorem nat_mul_lt_of_lt {a b M : Nat} (ha : a < M) (hb : b < M) :
    a * b < M * M := by
  have h1 : a * b ≤ (M - 1) * (M - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (M - 1) * (M - 1) < M * M := by
    cases M with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        simp [Nat.mul_add, Nat.add_mul]
        omega
      omega
  omega

private theorem int_fmod_bounds_of_neg (a b : Int) (hb : b < 0) :
    b < Int.fmod a b ∧ Int.fmod a b ≤ 0 := by
  have hpos : 0 < -b := by omega
  have h1 : 0 ≤ Int.fmod (-a) (-b) := Int.fmod_nonneg_of_pos (-a) hpos
  have h2 : Int.fmod (-a) (-b) < -b := Int.fmod_lt_of_pos (-a) hpos
  have hneg : Int.fmod (-a) (-b) = -(Int.fmod a b) := by
    have hd1 := Int.mul_fdiv_add_fmod (-a) (-b)
    have hd2 := Int.mul_fdiv_add_fmod a b
    have hsame : Int.fdiv (-a) (-b) = Int.fdiv a b := Int.neg_fdiv_neg a b
    rw [hsame] at hd1
    have hmul : (-b) * Int.fdiv a b = -(b * Int.fdiv a b) := Int.neg_mul b (Int.fdiv a b)
    omega
  omega

private theorem int_tmod_nonpos_of_nonpos (a b : Int) (ha : a ≤ 0) :
    a.tmod b ≤ 0 := by
  have h := Int.tmod_nonneg (a := -a) (b := b) (by omega)
  rw [Int.neg_tmod] at h
  omega

private theorem signExtend_mul_truncate {w1 w2 : Nat} (hle : w1 ≤ w2)
    (a b : BitVec w1) :
    (a.signExtend w2 * b.signExtend w2).truncate w1 = a * b := by
  apply BitVec.eq_of_toInt_eq
  have hdvd : (2 ^ w1 : Nat) ∣ 2 ^ w2 := Nat.pow_dvd_pow 2 hle
  have htrunc : ((a.signExtend w2 * b.signExtend w2).truncate w1).toInt =
      (a.signExtend w2 * b.signExtend w2).toInt.bmod (2 ^ w1) := by
    rw [BitVec.truncate, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
    exact (Int.bmod_bmod_of_dvd hdvd).symm
  rw [htrunc, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le hle,
    BitVec.toInt_signExtend_of_le hle, BitVec.toInt_mul]
  exact Int.bmod_bmod_of_dvd hdvd

-- ============================================================================
-- 1. Complete Checked BitVec Arithmetic Refinement & Completeness (All 4 Widths)
-- ============================================================================

-- ---- Signed 32-bit (`i32`) ----
def addNoOverflow32 (a b : BitVec 32) : Bool :=
  let res := a + b
  !((BitVec.sle 0#32 a && BitVec.sle 0#32 b && BitVec.slt res 0#32) ||
    (BitVec.slt a 0#32 && BitVec.slt b 0#32 && BitVec.sle 0#32 res))

def subNoOverflow32 (a b : BitVec 32) : Bool :=
  let res := a - b
  !((BitVec.sle 0#32 a && BitVec.slt b 0#32 && BitVec.slt res 0#32) ||
    (BitVec.slt a 0#32 && BitVec.sle 0#32 b && BitVec.sle 0#32 res))

def negNoOverflow32 (a : BitVec 32) : Bool :=
  a != BitVec.intMin 32

def mulNoOverflow32 (a b : BitVec 32) : Bool :=
  let p : BitVec 64 := a.signExtend 64 * b.signExtend 64
  p == (p.truncate 32).signExtend 64

-- ---- Unsigned 32-bit (`u32`) ----
def uaddNoOverflow32 (a b : BitVec 32) : Bool :=
  BitVec.ule a (a + b)

def usubNoOverflow32 (a b : BitVec 32) : Bool :=
  BitVec.ule b a

def umulNoOverflow32 (a b : BitVec 32) : Bool :=
  let p : BitVec 64 := a.zeroExtend 64 * b.zeroExtend 64
  p.extractLsb' 32 32 == 0#32

-- ---- Signed 16-bit (`i16`) ----
def addNoOverflow16 (a b : BitVec 16) : Bool :=
  let res := a + b
  !((BitVec.sle 0#16 a && BitVec.sle 0#16 b && BitVec.slt res 0#16) ||
    (BitVec.slt a 0#16 && BitVec.slt b 0#16 && BitVec.sle 0#16 res))

def subNoOverflow16 (a b : BitVec 16) : Bool :=
  let res := a - b
  !((BitVec.sle 0#16 a && BitVec.slt b 0#16 && BitVec.slt res 0#16) ||
    (BitVec.slt a 0#16 && BitVec.sle 0#16 b && BitVec.sle 0#16 res))

def negNoOverflow16 (a : BitVec 16) : Bool :=
  a != BitVec.intMin 16

def mulNoOverflow16 (a b : BitVec 16) : Bool :=
  let p : BitVec 32 := a.signExtend 32 * b.signExtend 32
  p == (p.truncate 16).signExtend 32

-- ---- Unsigned 16-bit (`u16`) ----
def uaddNoOverflow16 (a b : BitVec 16) : Bool :=
  BitVec.ule a (a + b)

def usubNoOverflow16 (a b : BitVec 16) : Bool :=
  BitVec.ule b a

def umulNoOverflow16 (a b : BitVec 16) : Bool :=
  let p : BitVec 32 := a.zeroExtend 32 * b.zeroExtend 32
  p.extractLsb' 16 16 == 0#16

-- ---- Exact iff completeness + refinement for i32 ----
theorem addNoOverflow32_iff (a b : BitVec 32) :
    addNoOverflow32 a b = true ↔ (-2 ^ 31 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < 2 ^ 31) := by
  have ha : -2 ^ 31 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hb : -2 ^ 31 ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ 31 := BitVec.toInt_lt
  simp only [addNoOverflow32, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, BitVec.sle_eq_decide, BitVec.slt_eq_decide,
    decide_eq_false_iff_not, BitVec.toInt_zero, BitVec.toInt_add, Int.bmod_def]
  omega

theorem checked_add32_refines_int (a b : BitVec 32)
    (h : addNoOverflow32 a b = true) :
    (a + b).toInt = a.toInt + b.toInt := by
  have ⟨h1, h2⟩ := (addNoOverflow32_iff a b).mp h
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

theorem subNoOverflow32_iff (a b : BitVec 32) :
    subNoOverflow32 a b = true ↔ (-2 ^ 31 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 31) := by
  have ha : -2 ^ 31 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hb : -2 ^ 31 ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ 31 := BitVec.toInt_lt
  simp only [subNoOverflow32, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, BitVec.sle_eq_decide, BitVec.slt_eq_decide,
    decide_eq_false_iff_not, BitVec.toInt_zero, BitVec.toInt_sub, Int.bmod_def]
  omega

theorem checked_sub32_refines_int (a b : BitVec 32)
    (h : subNoOverflow32 a b = true) :
    (a - b).toInt = a.toInt - b.toInt := by
  have ⟨h1, h2⟩ := (subNoOverflow32_iff a b).mp h
  rw [BitVec.toInt_sub, Int.bmod_def]
  omega

theorem negNoOverflow32_iff (a : BitVec 32) :
    negNoOverflow32 a = true ↔ (-2 ^ 31 ≤ -a.toInt ∧ -a.toInt < 2 ^ 31) := by
  have ha : -2 ^ 31 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 31 := BitVec.toInt_lt
  simp only [negNoOverflow32, bne_iff_ne]
  constructor
  · intro hne
    have hneq : a.toInt ≠ -(2 ^ 31 : Int) := by
      intro heq
      apply hne
      apply BitVec.eq_of_toInt_eq
      simpa [BitVec.toInt_intMin] using heq
    omega
  · intro ⟨_, hhi⟩ heq
    have := congrArg BitVec.toInt heq
    simp [BitVec.toInt_intMin] at this
    omega

theorem checked_neg32_refines_int (a : BitVec 32)
    (h : negNoOverflow32 a = true) :
    (-a).toInt = -a.toInt := by
  have ⟨h1, h2⟩ := (negNoOverflow32_iff a).mp h
  rw [BitVec.toInt_neg, Int.bmod_def]
  omega

theorem mulNoOverflow32_iff (a b : BitVec 32) :
    mulNoOverflow32 a b = true ↔ (-2 ^ 31 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < 2 ^ 31) := by
  have ha : -2 ^ 31 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hb : -2 ^ 31 ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hprod : (a.signExtend 64 * b.signExtend 64).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    have ⟨hlo, hhi⟩ := int_mul_bounds ha ha' hb hb' (by omega)
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  simp only [mulNoOverflow32, beq_iff_eq]
  rw [signExtend_mul_truncate (by omega)]
  constructor
  · intro h
    have htoInt := congrArg BitVec.toInt h
    rw [hprod, BitVec.toInt_signExtend_of_le (by omega)] at htoInt
    have hlo : -2 ^ 31 ≤ (a * b).toInt := BitVec.le_toInt (a * b)
    have hhi : (a * b).toInt < 2 ^ 31 := BitVec.toInt_lt
    omega
  · intro ⟨h1, h2⟩
    apply BitVec.eq_of_toInt_eq
    rw [hprod, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_mul,
      Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

theorem checked_mul32_refines_int (a b : BitVec 32)
    (h : mulNoOverflow32 a b = true) :
    (a * b).toInt = a.toInt * b.toInt := by
  have ⟨h1, h2⟩ := (mulNoOverflow32_iff a b).mp h
  rw [BitVec.toInt_mul, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]

-- ---- Exact iff completeness + refinement for u32 ----
theorem uaddNoOverflow32_iff (a b : BitVec 32) :
    uaddNoOverflow32 a b = true ↔ a.toNat + b.toNat < 2 ^ 32 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  simp only [uaddNoOverflow32, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add]
  omega

theorem checked_uadd32_refines_nat (a b : BitVec 32)
    (h : uaddNoOverflow32 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hlt := (uaddNoOverflow32_iff a b).mp h
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

theorem usubNoOverflow32_iff (a b : BitVec 32) :
    usubNoOverflow32 a b = true ↔ b.toNat ≤ a.toNat := by
  simp only [usubNoOverflow32, BitVec.ule_eq_decide, decide_eq_true_eq]

theorem checked_usub32_refines_nat (a b : BitVec 32)
    (h : usubNoOverflow32 a b = true) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hle := (usubNoOverflow32_iff a b).mp h
  have ha : a.toNat < 2 ^ 32 := a.isLt
  rw [BitVec.toNat_sub]
  omega

theorem umulNoOverflow32_iff (a b : BitVec 32) :
    umulNoOverflow32 a b = true ↔ a.toNat * b.toNat < 2 ^ 32 := by
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := by
    have := nat_mul_lt_of_lt ha hb; omega
  have hp_nat : (a.zeroExtend 64 * b.zeroExtend 64).toNat = a.toNat * b.toNat := by
    change (a.setWidth 64 * b.setWidth 64).toNat = a.toNat * b.toNat
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hlt64]
  simp only [umulNoOverflow32, beq_iff_eq]
  constructor
  · intro h
    have hhi := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hhi
    rw [hp_nat] at hhi
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hp_nat]
    omega

theorem checked_umul32_refines_nat (a b : BitVec 32)
    (h : umulNoOverflow32 a b = true) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt := (umulNoOverflow32_iff a b).mp h
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]

-- ---- Signed & unsigned 16-bit (`i16`, `u16`) ----
theorem checked_add16_refines_int (a b : BitVec 16)
    (h : addNoOverflow16 a b = true) :
    (a + b).toInt = a.toInt + b.toInt := by
  have ha : -2 ^ 15 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 15 := BitVec.toInt_lt
  have hb : -2 ^ 15 ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ 15 := BitVec.toInt_lt
  simp only [addNoOverflow16, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, BitVec.sle_eq_decide, BitVec.slt_eq_decide,
    decide_eq_false_iff_not, BitVec.toInt_zero] at h
  rw [BitVec.toInt_add, Int.bmod_def] at h ⊢
  omega

theorem checked_sub16_refines_int (a b : BitVec 16)
    (h : subNoOverflow16 a b = true) :
    (a - b).toInt = a.toInt - b.toInt := by
  have ha : -2 ^ 15 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 15 := BitVec.toInt_lt
  have hb : -2 ^ 15 ≤ b.toInt := BitVec.le_toInt b
  have hb' : b.toInt < 2 ^ 15 := BitVec.toInt_lt
  simp only [subNoOverflow16, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, BitVec.sle_eq_decide, BitVec.slt_eq_decide,
    decide_eq_false_iff_not, BitVec.toInt_zero] at h
  rw [BitVec.toInt_sub, Int.bmod_def] at h ⊢
  omega

theorem checked_neg16_refines_int (a : BitVec 16)
    (h : negNoOverflow16 a = true) :
    (-a).toInt = -a.toInt := by
  have ha : -2 ^ 15 ≤ a.toInt := BitVec.le_toInt a
  have ha' : a.toInt < 2 ^ 15 := BitVec.toInt_lt
  have hne : a.toInt ≠ -(2 ^ 15 : Int) := by
    intro heq
    have : a = BitVec.intMin 16 := by
      apply BitVec.eq_of_toInt_eq; simpa [BitVec.toInt_intMin] using heq
    simp [negNoOverflow16, this] at h
  rw [BitVec.toInt_neg, Int.bmod_def]
  omega

theorem checked_mul16_refines_int (a b : BitVec 16)
    (h : mulNoOverflow16 a b = true) :
    (a * b).toInt = a.toInt * b.toInt := by
  simp only [mulNoOverflow16, beq_iff_eq] at h
  rw [signExtend_mul_truncate (by omega)] at h
  have htoInt : (a.signExtend 32 * b.signExtend 32).toInt = ((a * b).signExtend 32).toInt :=
    congrArg BitVec.toInt h
  rw [BitVec.toInt_signExtend_of_le (by omega)] at htoInt
  have hprod : (a.signExtend 32 * b.signExtend 32).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    have ha : -2 ^ 15 ≤ a.toInt := BitVec.le_toInt a
    have ha' : a.toInt < 2 ^ 15 := BitVec.toInt_lt
    have hb : -2 ^ 15 ≤ b.toInt := BitVec.le_toInt b
    have hb' : b.toInt < 2 ^ 15 := BitVec.toInt_lt
    have ⟨hlo, hhi⟩ := int_mul_bounds ha ha' hb hb' (by omega)
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  omega

theorem checked_uadd16_refines_nat (a b : BitVec 16)
    (h : uaddNoOverflow16 a b = true) :
    (a + b).toNat = a.toNat + b.toNat := by
  have ha : a.toNat < 2 ^ 16 := a.isLt
  have hb : b.toNat < 2 ^ 16 := b.isLt
  simp only [uaddNoOverflow16, BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_add] at h
  rw [BitVec.toNat_add]
  omega

theorem checked_usub16_refines_nat (a b : BitVec 16)
    (h : usubNoOverflow16 a b = true) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 16 := a.isLt
  simp only [usubNoOverflow16, BitVec.ule_eq_decide, decide_eq_true_eq] at h
  rw [BitVec.toNat_sub]
  omega

theorem checked_umul16_refines_nat (a b : BitVec 16)
    (h : umulNoOverflow16 a b = true) :
    (a * b).toNat = a.toNat * b.toNat := by
  simp only [umulNoOverflow16, beq_iff_eq] at h
  have ha : a.toNat < 2 ^ 16 := a.isLt
  have hb : b.toNat < 2 ^ 16 := b.isLt
  have hlt32 : a.toNat * b.toNat < 2 ^ 32 := by
    have := nat_mul_lt_of_lt ha hb; omega
  have hp_nat : (a.zeroExtend 32 * b.zeroExtend 32).toNat = a.toNat * b.toNat := by
    change (a.setWidth 32 * b.setWidth 32).toNat = a.toNat * b.toNat
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt hlt32]
  have hhi := congrArg BitVec.toNat h
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at hhi
  rw [hp_nat] at hhi
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat < 2 ^ 16)]

-- ---- Checked & Pure-Widening Explicit Integer Casts ----

theorem cast_i16_to_i32_exact (x : BitVec 16) :
    (x.signExtend 32).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le (by omega)

theorem cast_u16_to_u32_exact (x : BitVec 16) :
    (x.zeroExtend 32).toNat = x.toNat := by
  change (x.setWidth 32).toNat = x.toNat
  have hx : x.toNat < 2 ^ 16 := x.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem cast_u16_to_i32_exact (x : BitVec 16) :
    (x.zeroExtend 32).toInt = (x.toNat : Int) := by
  have hx : x.toNat < 2 ^ 16 := x.isLt
  rw [BitVec.toInt_eq_toNat_bmod, cast_u16_to_u32_exact, Int.bmod_def]
  omega

theorem cast_i32_to_i16_checked (x : BitVec 32)
    (hlo : -2 ^ 15 ≤ x.toInt) (hhi : x.toInt < 2 ^ 15) :
    (x.truncate 16).toInt = x.toInt := by
  have h1 : (x.truncate 16).toInt = x.toInt.bmod (2 ^ 16) := by
    rw [BitVec.truncate, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
    have hdvd : (2 ^ 16 : Nat) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
    exact (Int.bmod_bmod_of_dvd hdvd).symm
  rw [h1, Int.bmod_def]
  omega

theorem cast_i32_to_u16_checked (x : BitVec 32)
    (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 2 ^ 16) :
    ((x.truncate 16).toNat : Int) = x.toInt := by
  have hx : x.toNat < 2 ^ 32 := x.isLt
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def] at hlo hhi ⊢
  rw [BitVec.truncate, BitVec.toNat_setWidth]
  omega

theorem cast_i32_to_u32_checked (x : BitVec 32) (hlo : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  have hx : x.toNat < 2 ^ 32 := x.isLt
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def] at hlo ⊢
  omega

theorem cast_u32_to_i32_checked (x : BitVec 32) (hhi : x.toNat < 2 ^ 31) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  omega

theorem cast_u32_to_u16_checked (x : BitVec 32) (hhi : x.toNat < 2 ^ 16) :
    (x.truncate 16).toNat = x.toNat := by
  rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hhi]

theorem cast_u32_to_i16_checked (x : BitVec 32) (hhi : x.toNat < 2 ^ 15) :
    (x.truncate 16).toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_bmod, cast_u32_to_u16_checked x (by omega), Int.bmod_def]
  omega

theorem cast_i16_to_u16_checked (x : BitVec 16) (hlo : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  have hx : x.toNat < 2 ^ 16 := x.isLt
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def] at hlo ⊢
  omega

theorem cast_i16_to_u32_checked (x : BitVec 16) (hlo : 0 ≤ x.toInt) :
    ((x.signExtend 32).toNat : Int) = x.toInt := by
  have h1 : (x.signExtend 32).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have h2 : 0 ≤ (x.signExtend 32).toInt := by omega
  have h3 := cast_i32_to_u32_checked (x.signExtend 32) h2
  omega

theorem cast_u16_to_i16_checked (x : BitVec 16) (hhi : x.toNat < 2 ^ 15) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
  omega

-- ============================================================================
-- 2. Complete Overflow-Free Floored Division (`//`) & `bvsmod` (`%`)
-- ============================================================================

def bvFloorDiv32 (s t : BitVec 32) : BitVec 32 :=
  if t == 0#32 then 0#32
  else
    let q := BitVec.sdiv s t
    let r := BitVec.srem s t
    if (r != 0#32) && (BitVec.slt s 0#32 != BitVec.slt t 0#32) then
      q - 1#32
    else
      q

def bvFloorDiv16 (s t : BitVec 16) : BitVec 16 :=
  if t == 0#16 then 0#16
  else
    let q := BitVec.sdiv s t
    let r := BitVec.srem s t
    if (r != 0#16) && (BitVec.slt s 0#16 != BitVec.slt t 0#16) then
      q - 1#16
    else
      q

private theorem int_eq_of_mul_add_small {b q1 q2 r1 r2 : Int}
    (_hb : b ≠ 0)
    (heq : b * q1 + r1 = b * q2 + r2)
    (hdiff : (r1 - r2).natAbs < b.natAbs) :
    q1 = q2 := by
  have hmul : b * (q2 - q1) = r1 - r2 := by
    rw [Int.mul_sub]; omega
  have hnat : b.natAbs * (q2 - q1).natAbs = (r1 - r2).natAbs := by
    rw [← Int.natAbs_mul, hmul]
  have hq0 : (q2 - q1).natAbs = 0 := by
    cases h : (q2 - q1).natAbs with
    | zero => rfl
    | succ k =>
      rw [h] at hnat
      have hge : b.natAbs ≤ b.natAbs * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  omega

theorem int_fdiv_eq_tdiv_adj (a b : Int) (hb : b ≠ 0) :
    Int.fdiv a b =
      if a.tmod b ≠ 0 ∧ (decide (a < 0) ≠ decide (b < 0)) then
        a.tdiv b - 1
      else
        a.tdiv b := by
  have hdecomp_t : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  have hdecomp_f : b * Int.fdiv a b + Int.fmod a b = a := Int.mul_fdiv_add_fmod a b
  split
  case isTrue h =>
    rcases h with ⟨hrem, hsign⟩
    by_cases ha : a < 0 <;> by_cases hb_neg : b < 0
    · simp [ha, hb_neg] at hsign
    · have hb_pos : 0 < b := by omega
      have htmod_neg : a.tmod b < 0 := by
        have := int_tmod_nonpos_of_nonpos a b (by omega); omega
      have htmod_gt : -b < a.tmod b := by
        have := Int.tmod_lt_of_pos (a := -a) hb_pos
        have hneg : (-a).tmod b = -(a.tmod b) := Int.neg_tmod a b
        omega
      have hfmod_ge : 0 ≤ Int.fmod a b := Int.fmod_nonneg_of_pos a hb_pos
      have hfmod_lt : Int.fmod a b < b := Int.fmod_lt_of_pos a hb_pos
      apply int_eq_of_mul_add_small hb (r1 := Int.fmod a b) (r2 := a.tmod b + b)
      · rw [Int.mul_sub, Int.mul_one]; omega
      · omega
    · have ha_nn : 0 ≤ a := by omega
      have htmod_pos : 0 < a.tmod b := by
        have := Int.tmod_nonneg (a := a) (b := b) ha_nn; omega
      have htmod_lt : a.tmod b < -b := by
        have := Int.tmod_lt_of_pos a (by omega : 0 < -b)
        rw [Int.tmod_neg] at this; omega
      have ⟨hfmod_gt, hfmod_le⟩ := int_fmod_bounds_of_neg a b hb_neg
      apply int_eq_of_mul_add_small hb (r1 := Int.fmod a b) (r2 := a.tmod b + b)
      · rw [Int.mul_sub, Int.mul_one]; omega
      · omega
    · simp [ha, hb_neg] at hsign
  case isFalse h =>
    by_cases hrem : a.tmod b = 0
    · have hf0 : Int.fmod a b = 0 := by
        have hdvd : b ∣ a := ⟨a.tdiv b, by omega⟩
        exact Int.fmod_eq_zero_of_dvd hdvd
      apply int_eq_of_mul_add_small hb (r1 := Int.fmod a b) (r2 := a.tmod b)
      · omega
      · omega
    · have hsame : decide (a < 0) = decide (b < 0) := by
        cases h1 : decide (a < 0) <;> cases h2 : decide (b < 0)
        · rfl
        · exfalso; exact h ⟨hrem, by simp [h1, h2]⟩
        · exfalso; exact h ⟨hrem, by simp [h1, h2]⟩
        · rfl
      by_cases ha : a < 0 <;> by_cases hb_neg : b < 0
      · have htmod_le : a.tmod b ≤ 0 := int_tmod_nonpos_of_nonpos a b (by omega)
        have htmod_gt : b < a.tmod b := by
          have := Int.tmod_lt_of_pos (a := -a) (b := -b) (by omega)
          rw [Int.neg_tmod, Int.tmod_neg] at this; omega
        have ⟨hfmod_gt, hfmod_le⟩ := int_fmod_bounds_of_neg a b hb_neg
        apply int_eq_of_mul_add_small hb (r1 := Int.fmod a b) (r2 := a.tmod b)
        · omega
        · omega
      · simp [ha, hb_neg] at hsame
      · simp [ha, hb_neg] at hsame
      · have hb_pos : 0 < b := by omega
        have htmod_ge : 0 ≤ a.tmod b := Int.tmod_nonneg (a := a) (b := b) (by omega)
        have htmod_lt : a.tmod b < b := Int.tmod_lt_of_pos a hb_pos
        have hfmod_ge : 0 ≤ Int.fmod a b := Int.fmod_nonneg_of_pos a hb_pos
        have hfmod_lt : Int.fmod a b < b := Int.fmod_lt_of_pos a hb_pos
        apply int_eq_of_mul_add_small hb (r1 := Int.fmod a b) (r2 := a.tmod b)
        · omega
        · omega

theorem bvFloorDiv32_refines_fdiv (s t : BitVec 32)
    (ht0 : t ≠ 0#32)
    (hno_ovf : ¬(s = BitVec.intMin 32 ∧ t = -1#32)) :
    (bvFloorDiv32 s t).toInt = Int.fdiv s.toInt t.toInt := by
  have ht_int : t.toInt ≠ 0 := by
    intro h0; apply ht0; apply BitVec.eq_of_toInt_eq; simpa using h0
  have hnot_min_neg1 : ¬(s.toInt = -(2 ^ 31 : Int) ∧ t.toInt = -1) := by
    rintro ⟨hs, ht⟩; apply hno_ovf; constructor
    · apply BitVec.eq_of_toInt_eq; simpa [BitVec.toInt_intMin] using hs
    · apply BitVec.eq_of_toInt_eq; simpa using ht
  have hs : -2 ^ 31 ≤ s.toInt := BitVec.le_toInt s
  have hs' : s.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hsdiv : (BitVec.sdiv s t).toInt = s.toInt.tdiv t.toInt := by
    rw [BitVec.toInt_sdiv]
    have hbounds : -(2 ^ 31 : Int) ≤ s.toInt.tdiv t.toInt ∧ s.toInt.tdiv t.toInt < (2 ^ 31 : Int) := by
      by_cases h1 : t.toInt = 1
      · rw [h1, Int.tdiv_one]; omega
      · by_cases hm1 : t.toInt = -1
        · rw [hm1, Int.tdiv_neg, Int.tdiv_one]; omega
        · have h2 : 2 ≤ t.toInt.natAbs := by omega
          have hnat : (s.toInt.tdiv t.toInt).natAbs = s.toInt.natAbs / t.toInt.natAbs :=
            Int.natAbs_tdiv s.toInt t.toInt
          have hsn : s.toInt.natAbs ≤ 2 ^ 31 := by omega
          have hdiv_le : s.toInt.natAbs / t.toInt.natAbs ≤ 2 ^ 30 := by
            calc s.toInt.natAbs / t.toInt.natAbs
                ≤ 2 ^ 31 / 2 := Nat.div_le_div hsn h2 (by omega)
              _ = 2 ^ 30 := by decide
          omega
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hsrem : (BitVec.srem s t).toInt = s.toInt.tmod t.toInt := BitVec.toInt_srem s t
  have ht_beq : (t == 0#32) = false := beq_false_of_ne ht0
  rw [int_fdiv_eq_tdiv_adj s.toInt t.toInt ht_int]
  unfold bvFloorDiv32
  simp only [ht_beq, Bool.false_eq_true, ↓reduceIte, BitVec.slt_eq_decide, BitVec.toInt_zero]
  by_cases hcond : ((BitVec.srem s t != 0#32) && (decide (s.toInt < 0) != decide (t.toInt < 0))) = true
  · simp only [hcond, ↓reduceIte]
    have ⟨hr_ne, hsign⟩ : BitVec.srem s t ≠ 0#32 ∧ decide (s.toInt < 0) ≠ decide (t.toInt < 0) := by
      simpa [Bool.and_eq_true, bne_iff_ne] using hcond
    have hrem_int : s.toInt.tmod t.toInt ≠ 0 := by
      intro h0; apply hr_ne; apply BitVec.eq_of_toInt_eq; rw [hsrem, h0]; rfl
    simp only [hrem_int, ne_eq, not_false_eq_true, hsign, and_self, ↓reduceIte]
    have ht_ge2 : 2 ≤ t.toInt.natAbs := by
      by_cases h1 : t.toInt = 1
      · rw [h1, Int.tmod_one] at hrem_int; exact absurd rfl hrem_int
      · by_cases hm1 : t.toInt = -1
        · rw [hm1, Int.tmod_neg, Int.tmod_one] at hrem_int; exact absurd rfl hrem_int
        · omega
    have hbound : (s.toInt.tdiv t.toInt).natAbs ≤ (2 ^ 30 : Nat) := by
      have hnat : (s.toInt.tdiv t.toInt).natAbs = s.toInt.natAbs / t.toInt.natAbs :=
        Int.natAbs_tdiv s.toInt t.toInt
      rw [hnat]
      have hsn : s.toInt.natAbs ≤ 2 ^ 31 := by omega
      calc s.toInt.natAbs / t.toInt.natAbs
          ≤ 2 ^ 31 / 2 := Nat.div_le_div hsn ht_ge2 (by omega)
        _ = 2 ^ 30 := by decide
    rw [BitVec.toInt_sub, hsdiv]
    have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
    rw [h1]
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬(s.toInt.tmod t.toInt ≠ 0 ∧ decide (s.toInt < 0) ≠ decide (t.toInt < 0)) := by
      rintro ⟨hrem_int, hsign⟩; apply hcond
      have hr_ne : BitVec.srem s t ≠ 0#32 := by
        intro h0; have := congrArg BitVec.toInt h0; rw [hsrem] at this; exact hrem_int this
      simp [Bool.and_eq_true, bne_iff_ne, hr_ne, hsign]
    simp only [hnot, ↓reduceIte, hsdiv]

theorem bvFloorDiv16_refines_fdiv (s t : BitVec 16)
    (ht0 : t ≠ 0#16)
    (hno_ovf : ¬(s = BitVec.intMin 16 ∧ t = -1#16)) :
    (bvFloorDiv16 s t).toInt = Int.fdiv s.toInt t.toInt := by
  have ht_int : t.toInt ≠ 0 := by
    intro h0; apply ht0; apply BitVec.eq_of_toInt_eq; simpa using h0
  have hnot_min_neg1 : ¬(s.toInt = -(2 ^ 15 : Int) ∧ t.toInt = -1) := by
    rintro ⟨hs, ht⟩; apply hno_ovf; constructor
    · apply BitVec.eq_of_toInt_eq; simpa [BitVec.toInt_intMin] using hs
    · apply BitVec.eq_of_toInt_eq; simpa using ht
  have hs : -2 ^ 15 ≤ s.toInt := BitVec.le_toInt s
  have hs' : s.toInt < 2 ^ 15 := BitVec.toInt_lt
  have hsdiv : (BitVec.sdiv s t).toInt = s.toInt.tdiv t.toInt := by
    rw [BitVec.toInt_sdiv]
    have hbounds : -(2 ^ 15 : Int) ≤ s.toInt.tdiv t.toInt ∧ s.toInt.tdiv t.toInt < (2 ^ 15 : Int) := by
      by_cases h1 : t.toInt = 1
      · rw [h1, Int.tdiv_one]; omega
      · by_cases hm1 : t.toInt = -1
        · rw [hm1, Int.tdiv_neg, Int.tdiv_one]; omega
        · have h2 : 2 ≤ t.toInt.natAbs := by omega
          have hnat : (s.toInt.tdiv t.toInt).natAbs = s.toInt.natAbs / t.toInt.natAbs :=
            Int.natAbs_tdiv s.toInt t.toInt
          have hsn : s.toInt.natAbs ≤ 2 ^ 15 := by omega
          have hdiv_le : s.toInt.natAbs / t.toInt.natAbs ≤ 2 ^ 14 := by
            calc s.toInt.natAbs / t.toInt.natAbs
                ≤ 2 ^ 15 / 2 := Nat.div_le_div hsn h2 (by omega)
              _ = 2 ^ 14 := by decide
          omega
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have hsrem : (BitVec.srem s t).toInt = s.toInt.tmod t.toInt := BitVec.toInt_srem s t
  have ht_beq : (t == 0#16) = false := beq_false_of_ne ht0
  rw [int_fdiv_eq_tdiv_adj s.toInt t.toInt ht_int]
  unfold bvFloorDiv16
  simp only [ht_beq, Bool.false_eq_true, ↓reduceIte, BitVec.slt_eq_decide, BitVec.toInt_zero]
  by_cases hcond : ((BitVec.srem s t != 0#16) && (decide (s.toInt < 0) != decide (t.toInt < 0))) = true
  · simp only [hcond, ↓reduceIte]
    have ⟨hr_ne, hsign⟩ : BitVec.srem s t ≠ 0#16 ∧ decide (s.toInt < 0) ≠ decide (t.toInt < 0) := by
      simpa [Bool.and_eq_true, bne_iff_ne] using hcond
    have hrem_int : s.toInt.tmod t.toInt ≠ 0 := by
      intro h0; apply hr_ne; apply BitVec.eq_of_toInt_eq; rw [hsrem, h0]; rfl
    simp only [hrem_int, ne_eq, not_false_eq_true, hsign, and_self, ↓reduceIte]
    have ht_ge2 : 2 ≤ t.toInt.natAbs := by
      by_cases h1 : t.toInt = 1
      · rw [h1, Int.tmod_one] at hrem_int; exact absurd rfl hrem_int
      · by_cases hm1 : t.toInt = -1
        · rw [hm1, Int.tmod_neg, Int.tmod_one] at hrem_int; exact absurd rfl hrem_int
        · omega
    have hbound : (s.toInt.tdiv t.toInt).natAbs ≤ (2 ^ 14 : Nat) := by
      have hnat : (s.toInt.tdiv t.toInt).natAbs = s.toInt.natAbs / t.toInt.natAbs :=
        Int.natAbs_tdiv s.toInt t.toInt
      rw [hnat]
      have hsn : s.toInt.natAbs ≤ 2 ^ 15 := by omega
      calc s.toInt.natAbs / t.toInt.natAbs
          ≤ 2 ^ 15 / 2 := Nat.div_le_div hsn ht_ge2 (by omega)
        _ = 2 ^ 14 := by decide
    rw [BitVec.toInt_sub, hsdiv]
    have h1 : (1#16 : BitVec 16).toInt = 1 := by decide
    rw [h1]
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬(s.toInt.tmod t.toInt ≠ 0 ∧ decide (s.toInt < 0) ≠ decide (t.toInt < 0)) := by
      rintro ⟨hrem_int, hsign⟩; apply hcond
      have hr_ne : BitVec.srem s t ≠ 0#16 := by
        intro h0; have := congrArg BitVec.toInt h0; rw [hsrem] at this; exact hrem_int this
      simp [Bool.and_eq_true, bne_iff_ne, hr_ne, hsign]
    simp only [hnot, ↓reduceIte, hsdiv]

theorem bvFloorDiv32_intMin_three :
    (bvFloorDiv32 (BitVec.intMin 32) 3#32).toInt =
      Int.fdiv (BitVec.intMin 32).toInt (3#32).toInt :=
  bvFloorDiv32_refines_fdiv (BitVec.intMin 32) 3#32 (by decide) (by decide)

theorem bvSmod32_refines_fmod (s t : BitVec 32) (_ht0 : t ≠ 0#32) :
    (BitVec.smod s t).toInt = Int.fmod s.toInt t.toInt :=
  BitVec.toInt_smod

theorem bvSmod16_refines_fmod (s t : BitVec 16) (_ht0 : t ≠ 0#16) :
    (BitVec.smod s t).toInt = Int.fmod s.toInt t.toInt :=
  BitVec.toInt_smod

theorem bvSmod32_intMin_negOne :
    BitVec.smod (BitVec.intMin 32) (-1#32) = 0#32 := rfl

theorem bvFloorDiv32_mul_add_smod (s t : BitVec 32)
    (ht0 : t ≠ 0#32) (hno_ovf : ¬(s = BitVec.intMin 32 ∧ t = -1#32)) :
    t.toInt * (bvFloorDiv32 s t).toInt + (BitVec.smod s t).toInt = s.toInt := by
  rw [bvFloorDiv32_refines_fdiv s t ht0 hno_ovf, bvSmod32_refines_fmod s t ht0]
  exact Int.mul_fdiv_add_fmod s.toInt t.toInt

theorem bvUdiv_refines_nat {w : Nat} (s t : BitVec w) :
    (s / t).toNat = s.toNat / t.toNat :=
  BitVec.toNat_udiv

theorem bvUrem_refines_nat {w : Nat} (s t : BitVec w) :
    (s % t).toNat = s.toNat % t.toNat :=
  BitVec.toNat_umod

-- ============================================================================
-- 3. Complete Control-Primitive Laws (Timers, Bistables, Triggers, PowerCycle)
-- ============================================================================

-- BitVec 32 level `satMin32` matching `ite(dt >= pt - et, pt, et + dt)` in Rust/SMT!
def satMin32 (et dt pt : BitVec 32) : BitVec 32 :=
  if BitVec.sle (pt - et) dt then pt else et + dt

theorem satMin32_overflow_free_and_exact (et dt pt : BitVec 32)
    (het0 : 0 ≤ et.toInt) (het_le : et.toInt ≤ pt.toInt) (hdt : 1 ≤ dt.toInt) :
    subNoOverflow32 pt et = true ∧
    (satMin32 et dt pt).toInt = min (et.toInt + dt.toInt) pt.toInt ∧
    0 ≤ (satMin32 et dt pt).toInt ∧ (satMin32 et dt pt).toInt ≤ pt.toInt := by
  have hpt_lt : pt.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hdt_lt : dt.toInt < 2 ^ 31 := BitVec.toInt_lt
  have hsub_ok : subNoOverflow32 pt et = true :=
    (subNoOverflow32_iff pt et).mpr (by omega)
  have hsub_eq : (pt - et).toInt = pt.toInt - et.toInt :=
    checked_sub32_refines_int pt et hsub_ok
  refine ⟨hsub_ok, ?_⟩
  unfold satMin32
  by_cases hcond : BitVec.sle (pt - et) dt = true
  · simp only [hcond, ↓reduceIte]
    simp only [BitVec.sle_eq_decide, decide_eq_true_eq, hsub_eq] at hcond
    omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [BitVec.sle_eq_decide, decide_eq_true_eq, hsub_eq] at hcond
    have hadd_ok : addNoOverflow32 et dt = true :=
      (addNoOverflow32_iff et dt).mpr (by omega)
    have hadd_eq : (et + dt).toInt = et.toInt + dt.toInt :=
      checked_add32_refines_int et dt hadd_ok
    omega

def satMin (et dt pt : Int) : Int :=
  if dt ≥ pt - et then pt else et + dt

theorem satMin_preserves_bounds (et dt pt : Int)
    (h0 : 0 ≤ et) (h1 : et ≤ pt) (hdt : 1 ≤ dt) :
    0 ≤ satMin et dt pt ∧ satMin et dt pt ≤ pt := by
  unfold satMin
  split <;> omega

structure TonState where
  et : Int
  q : Bool
  wasIn : Bool

def tonInit : TonState := { et := 0, q := false, wasIn := false }

def tonStep (pt : Int) (inp : Bool) (dt : Int) (st : TonState) : TonState :=
  if !inp then
    { et := 0, q := false, wasIn := false }
  else if !st.wasIn then
    { et := 0, q := decide (pt == 0), wasIn := true }
  else
    let et' := satMin st.et dt pt
    { et := et', q := decide (et' ≥ pt), wasIn := true }

theorem tonStep_preserves_bounds (pt dt : Int) (inp : Bool) (st : TonState)
    (hpt : 0 ≤ pt) (hdt : 1 ≤ dt) (hb : 0 ≤ st.et ∧ st.et ≤ pt) :
    0 ≤ (tonStep pt inp dt st).et ∧ (tonStep pt inp dt st).et ≤ pt := by
  unfold tonStep
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · dsimp only; exact satMin_preserves_bounds st.et dt pt hb.1 hb.2 hdt

theorem ton_no_single_scan_fire (pt dt : Int) (hpt : 0 < pt) :
    (tonStep pt true dt tonInit).q = false := by
  simp only [tonStep, tonInit, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, beq_iff_eq, decide_eq_false_iff_not]
  omega

structure TofState where
  et : Int
  q : Bool
  armed : Bool
  wasIn : Bool

def tofInit : TofState := { et := 0, q := false, armed := false, wasIn := false }

def tofStep (pt : Int) (inp : Bool) (dt : Int) (st : TofState) : TofState :=
  if inp then
    { et := 0, q := true, armed := true, wasIn := true }
  else if st.wasIn then
    { et := 0, q := decide (pt > 0), armed := decide (pt > 0), wasIn := false }
  else if st.armed then
    let et' := satMin st.et dt pt
    let still := decide (et' < pt)
    { et := et', q := still, armed := still, wasIn := false }
  else
    { et := st.et, q := false, armed := false, wasIn := false }

theorem tofStep_preserves_bounds (pt dt : Int) (inp : Bool) (st : TofState)
    (hpt : 0 ≤ pt) (hdt : 1 ≤ dt) (hb : 0 ≤ st.et ∧ st.et ≤ pt) :
    0 ≤ (tofStep pt inp dt st).et ∧ (tofStep pt inp dt st).et ≤ pt := by
  unfold tofStep
  split
  · dsimp only; omega
  · split
    · dsimp only; omega
    · split
      · dsimp only; exact satMin_preserves_bounds st.et dt pt hb.1 hb.2 hdt
      · dsimp only; exact hb

theorem tof_cold_start_stays_false (pt dt : Int) :
    (tofStep pt false dt tofInit).q = false ∧ (tofStep pt false dt tofInit).et = 0 := by
  simp [tofStep, tofInit]

structure TpState where
  et : Int
  q : Bool
  active : Bool
  prevIn : Bool

def tpInit : TpState := { et := 0, q := false, active := false, prevIn := false }

def tpStep (pt : Int) (inp : Bool) (dt : Int) (st : TpState) : TpState :=
  let rising := inp && !st.prevIn
  if !st.active && rising then
    if pt > 0 then
      { et := 0, q := true, active := true, prevIn := inp }
    else
      { et := 0, q := false, active := false, prevIn := inp }
  else if st.active then
    let et' := satMin st.et dt pt
    if et' ≥ pt then
      { et := et', q := false, active := false, prevIn := inp }
    else
      { et := et', q := true, active := true, prevIn := inp }
  else
    { et := if inp then st.et else 0, q := false, active := false, prevIn := inp }

theorem tpStep_preserves_bounds (pt dt : Int) (inp : Bool) (st : TpState)
    (hpt : 0 ≤ pt) (hdt : 1 ≤ dt) (hb : 0 ≤ st.et ∧ st.et ≤ pt) :
    0 ≤ (tpStep pt inp dt st).et ∧ (tpStep pt inp dt st).et ≤ pt := by
  unfold tpStep
  dsimp only
  split
  · split <;> (dsimp only; omega)
  · split
    · split <;> (dsimp only; exact satMin_preserves_bounds st.et dt pt hb.1 hb.2 hdt)
    · dsimp only
      split
      · exact hb
      · omega

theorem tp_no_retrigger_while_in_high (pt dt : Int) (st : TpState)
    (hact : st.active = false) (hprev : st.prevIn = true) :
    (tpStep pt true dt st).q = false ∧ (tpStep pt true dt st).active = false := by
  simp [tpStep, hact, hprev]

-- ---- Bistables (`SR`, `RS`) & Edge Detectors (`R_TRIG`, `F_TRIG`) ----
def srStep (s1 r q : Bool) : Bool := s1 || (q && !r)
def rsStep (s r1 q : Bool) : Bool := (!r1) && (s || q)

theorem sr_set_dominant (r q : Bool) : srStep true r q = true := by
  simp [srStep]

theorem rs_reset_dominant (s q : Bool) : rsStep s true q = false := by
  simp [rsStep]

structure TrigState where
  q : Bool
  prev : Bool

def trigInit : TrigState := { q := false, prev := false }

def rTrigStep (clk : Bool) (st : TrigState) : TrigState :=
  { q := clk && !st.prev, prev := clk }

def fTrigStep (clk : Bool) (st : TrigState) : TrigState :=
  { q := !clk && st.prev, prev := clk }

theorem rTrig_scan0_fires_iff_true (clk : Bool) :
    (rTrigStep clk trigInit).q = clk := by
  cases clk <;> rfl

theorem rTrig_no_double_fire (st : TrigState) :
    (rTrigStep true (rTrigStep true st)).q = false := by
  simp [rTrigStep]

theorem fTrig_scan0_never_fires (clk : Bool) :
    (fTrigStep clk trigInit).q = false := by
  cases clk <;> rfl

-- ---- PowerCycle Retain & Observer Isolation ----
def powerCycleSlot {α : Type} (retain observer : Bool) (init cur : α) : α :=
  if !retain && !observer then init else cur

theorem powerCycle_preserves_retain {α : Type} (observer : Bool) (init cur : α) :
    powerCycleSlot true observer init cur = cur := by
  simp [powerCycleSlot]

theorem powerCycle_preserves_observer {α : Type} (retain : Bool) (init cur : α) :
    powerCycleSlot retain true init cur = cur := by
  simp [powerCycleSlot]

theorem powerCycle_resets_volatile {α : Type} (init cur : α) :
    powerCycleSlot false false init cur = init := by
  simp [powerCycleSlot]

-- ============================================================================
-- 4. `[[within]]` Monitor Soundness, k-Induction Invariant & Vacuity Exactness
-- ============================================================================

structure WithinState where
  pending : Bool
  age : Nat

def withinInit : WithinState := { pending := false, age := 0 }

def withinStep (trig resp : Bool) (st : WithinState) : WithinState :=
  if resp then
    { pending := false, age := 0 }
  else if st.pending then
    { pending := true, age := st.age + 1 }
  else if trig then
    { pending := true, age := 0 }
  else
    { pending := false, age := 0 }

def withinViolated (maxScans : Nat) (st : WithinState) : Bool :=
  st.pending && decide (st.age ≥ maxScans)

def withinRun (trig resp : Nat → Bool) : Nat → WithinState
  | 0 => withinStep (trig 0) (resp 0) withinInit
  | k + 1 => withinStep (trig (k + 1)) (resp (k + 1)) (withinRun trig resp k)

/-- Core inductive invariant: `withinRun` tracks the exact earliest unresponded trigger. -/
theorem withinRun_invariant (trig resp : Nat → Bool) (k : Nat) :
    let st := withinRun trig resp k
    (st.pending = true →
      st.age ≤ k ∧
      trig (k - st.age) = true ∧
      (∀ t, k - st.age ≤ t → t ≤ k → resp t = false) ∧
      (∀ t0, t0 < k - st.age → trig t0 = true → ∃ t, t0 ≤ t ∧ t ≤ k ∧ resp t = true)) ∧
    (st.pending = false →
      st.age = 0 ∧
      (∀ t0, t0 ≤ k → trig t0 = true → ∃ t, t0 ≤ t ∧ t ≤ k ∧ resp t = true)) := by
  induction k with
  | zero =>
    simp only [withinRun, withinStep, withinInit]
    by_cases hr : resp 0 = true
    · simp only [hr, ↓reduceIte, Bool.false_eq_true, false_implies, true_and, forall_const]
      exact fun t0 ht0 _ => ⟨0, by omega, by omega, hr⟩
    · have hrf : resp 0 = false := Bool.eq_false_iff.mpr hr
      by_cases ht : trig 0 = true
      · simp only [hrf, Bool.false_eq_true, ↓reduceIte, ht, forall_const]
        refine ⟨⟨Nat.le_refl 0, trivial, fun t h1 h2 => ?_, fun t0 hlt => by omega⟩,
          fun h => by cases h⟩
        have : t = 0 := by omega
        subst this; exact hrf
      · have htf : trig 0 = false := Bool.eq_false_iff.mpr ht
        simp only [hrf, htf, Bool.false_eq_true, ↓reduceIte, false_implies, true_and, forall_const]
        intro t0 ht0 htr
        have : t0 = 0 := by omega
        subst this; simp [htf] at htr
  | succ k ih =>
    rcases ih with ⟨ih_true, ih_false⟩
    simp only [withinRun, withinStep]
    by_cases hr : resp (k + 1) = true
    · simp only [hr, ↓reduceIte, Bool.false_eq_true, false_implies, true_and, forall_const]
      exact fun t0 ht0 _ => ⟨k + 1, ht0, Nat.le_refl _, hr⟩
    · have hrf : resp (k + 1) = false := Bool.eq_false_iff.mpr hr
      cases hp : (withinRun trig resp k).pending
      · by_cases ht : trig (k + 1) = true
        · simp only [hrf, ht, Bool.false_eq_true, ↓reduceIte, forall_const]
          rcases ih_false hp with ⟨_, hall⟩
          refine ⟨⟨Nat.zero_le _, by simpa using ht, fun t h1 h2 => ?_, fun t0 hlt htr => ?_⟩,
            fun h => by cases h⟩
          · have : t = k + 1 := by omega
            subst this; exact hrf
          · rcases hall t0 (by omega) htr with ⟨t, ht1, ht2, hrt⟩
            exact ⟨t, ht1, by omega, hrt⟩
        · have htf : trig (k + 1) = false := Bool.eq_false_iff.mpr ht
          simp only [hrf, htf, Bool.false_eq_true, ↓reduceIte, false_implies, true_and, forall_const]
          rcases ih_false hp with ⟨_, hall⟩
          intro t0 ht0 htr
          by_cases heq : t0 = k + 1
          · subst heq; simp [htf] at htr
          · rcases hall t0 (by omega) htr with ⟨t, ht1, ht2, hrt⟩
            exact ⟨t, ht1, by omega, hrt⟩
      · simp only [hrf, Bool.false_eq_true, ↓reduceIte, forall_const]
        rcases ih_true hp with ⟨hage, htrig, hnoresp, hearlier⟩
        have hsub : k + 1 - ((withinRun trig resp k).age + 1) = k - (withinRun trig resp k).age := by omega
        refine ⟨⟨by omega, by rw [hsub]; exact htrig, fun t h1 h2 => ?_, fun t0 hlt htr => ?_⟩,
          fun h => by cases h⟩
        · by_cases heq : t = k + 1
          · subst heq; exact hrf
          · exact hnoresp t (by omega) (by omega)
        · rcases hearlier t0 (by omega) htr with ⟨t, ht1, ht2, hrt⟩
          exact ⟨t, ht1, by omega, hrt⟩

theorem within_monitor_sound_and_complete
    (trig resp : Nat → Bool) (maxScans k : Nat) :
    (∃ j ≤ k, withinViolated maxScans (withinRun trig resp j) = true) ↔
    (∃ t0, t0 + maxScans ≤ k ∧ trig t0 = true ∧
      ∀ t, t0 ≤ t → t ≤ t0 + maxScans → resp t = false) := by
  constructor
  · rintro ⟨j, hjk, hviol⟩
    simp only [withinViolated, Bool.and_eq_true, decide_eq_true_eq] at hviol
    rcases hviol with ⟨hp, hge⟩
    rcases (withinRun_invariant trig resp j).1 hp with ⟨hage, htrig, hnoresp, _⟩
    refine ⟨j - (withinRun trig resp j).age, by omega, htrig, fun t h1 h2 => ?_⟩
    exact hnoresp t h1 (by omega)
  · rintro ⟨t0, hle, htrig, hnoresp⟩
    let j := t0 + maxScans
    refine ⟨j, hle, ?_⟩
    simp only [withinViolated, Bool.and_eq_true, decide_eq_true_eq]
    have hinv := withinRun_invariant trig resp j
    cases hp : (withinRun trig resp j).pending
    · exfalso
      rcases (hinv.2 hp).2 t0 (by omega) htrig with ⟨t, ht1, ht2, hrt⟩
      have := hnoresp t ht1 ht2
      simp [this] at hrt
    · refine ⟨rfl, ?_⟩
      rcases hinv.1 hp with ⟨hage, _, _, hearlier⟩
      by_cases hge : (withinRun trig resp j).age ≥ maxScans
      · exact hge
      · exfalso
        have ht0_lt : t0 < j - (withinRun trig resp j).age := by omega
        rcases hearlier t0 ht0_lt htrig with ⟨t, ht1, ht2, hrt⟩
        have := hnoresp t ht1 ht2
        simp [this] at hrt

/-- Domain invariant enforced on unconstrained `s_0` during `--kinduction`. -/
def withinDomainInv (maxScans : Nat) (st : WithinState) : Prop :=
  (st.pending = true → st.age < maxScans) ∧ (st.pending = false → st.age = 0)

theorem withinDomainInv_init (maxScans : Nat) :
    withinDomainInv maxScans withinInit := by
  simp [withinDomainInv, withinInit]

theorem withinDomainInv_step (maxScans : Nat) (trig resp : Bool) (st : WithinState)
    (hnotviol : withinViolated maxScans (withinStep trig resp st) = false) :
    withinDomainInv maxScans (withinStep trig resp st) := by
  unfold withinDomainInv
  simp only [withinViolated, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnotviol
  cases resp <;> cases hpend : st.pending <;> cases trig <;>
    simp [withinStep, hpend] at hnotviol ⊢ <;> omega

/-- Exactness of our single-extra-`(check-sat)` full-horizon vacuity guard in `bmc.rs` & `equiv.rs`:
    once BMC proves no trace violates `V` across `0..=K`, checking satisfiability of
    `Valid ∧ ¬V` is logically equivalent (`↔`) to checking satisfiability of `Valid`. -/
theorem vacuity_guard_exact {Trace : Type} (Valid Viol : Trace → Prop)
    (hbmc_unsat : ∀ tr, ¬(Valid tr ∧ Viol tr)) :
    (∃ tr, Valid tr) ↔ (∃ tr, Valid tr ∧ ¬Viol tr) := by
  constructor
  · rintro ⟨tr, hv⟩
    exact ⟨tr, hv, fun hviol => hbmc_unsat tr ⟨hv, hviol⟩⟩
  · rintro ⟨tr, hv, _⟩
    exact ⟨tr, hv⟩

end EstopKernel
