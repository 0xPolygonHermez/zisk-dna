import Zisk.RiscV.Sail.Exec
import Zisk.RiscV.Sail.Jumps
import Zisk.RiscV.Transpiler.Translate
import Zisk.ISA.Operations

/-!
# ZisK's Operations and RISC-V's

The value a ZisK operation computes and the value
RISC-V computes for the instruction it is the transpilation of are the same (`opResult_sailRFun`).
This is where the transpiler's choice of operation
is checked against RISC-V, operation by operation.
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail

namespace Zisk.RiscV

/-- The shift amount of a 64-bit shift. -/
lemma shamt_toNat (y : BitVec 64) :
    (Sail.BitVec.extractLsb y (LeanRV64D.Functions.log2_xlen -i 1) 0).toNat = y.toNat % 64 := by
  simp [Sail.BitVec.extractLsb, LeanRV64D.Functions.log2_xlen, BitVec.extractLsb,
    BitVec.extractLsb']

/-- ZisK's arithmetic shift right of a 64-bit value is RISC-V's. -/
lemma sraBits_eq (a s : ℕ) (ha : a < 2 ^ 64) (hs : s < 64) :
    sraBits 64 a s = if 2 ^ 63 ≤ a then 2 ^ 64 - 1 - (2 ^ 64 - 1 - a) / 2 ^ s else a / 2 ^ s := by
  unfold sraBits
  have hk : 0 < 2 ^ s := Nat.two_pow_pos s
  have hmk : 2 ^ (64 - s) * 2 ^ s = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hm1 : 2 ^ (64 - s) ≥ 2 := by
    calc 2 ^ (64 - s) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
  by_cases h : 2 ^ 63 ≤ a
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    -- `a = q 2ˢ + r`, and its complement shifted is `2^(64-s) - 1 - q`
    set q := a / 2 ^ s
    set r := a % 2 ^ s
    have hqr : a = q * 2 ^ s + r := (Nat.div_add_mod' a (2 ^ s)).symm
    have hr : r < 2 ^ s := Nat.mod_lt _ hk
    have hq : q < 2 ^ (64 - s) := by
      rw [Nat.div_lt_iff_lt_mul hk, hmk]; exact ha
    have hd : (2 ^ 64 - 1 - a) / 2 ^ s = 2 ^ (64 - s) - 1 - q := by
      have e : 2 ^ 64 - 1 - a = (2 ^ (64 - s) - 1 - q) * 2 ^ s + (2 ^ s - 1 - r) := by
        have : (2 ^ (64 - s) - 1 - q) * 2 ^ s + q * 2 ^ s + 2 ^ s = 2 ^ 64 := by
          rw [← hmk, ← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
        omega
      rw [e, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hd]
    have hM : 2 ^ (64 - s) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (64 - s) = M at *
    clear_value q r
    omega
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]; simp

/-- ZisK's signed reading of a 64-bit value is the two's complement one. -/
lemma toSignedW_eq_toInt (x : BitVec 64) : PilLean.Utils.toSignedW 64 x.toNat = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold PilLean.Utils.toSignedW
  by_cases h : x.toNat < 2 ^ (64 - 1)
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; push_cast; rfl

/-- The base register operations, those riscv-lean's `rtype` computes: on 64-bit values, the
operation ZisK's transpiler gives each computes what riscv-lean says RISC-V computes. -/
lemma opResult_rtype (r : rop) (x y : BitVec 64) :
    opResult (ofRop r).zop x.toNat y.toNat = (SailRV64.rtype r y x).toNat := by
  have hx := x.isLt
  cases r <;> simp only [ofRop, ROp.zop]
  -- ADD: modulo 2⁶⁴
  · rw [(opResult_of_alu (by decide)).1]
    simp (config := {decide := true}) only [aluResult, ↓reduceIte]
    simp [SailRV64.rtype]
  -- SUB: modulo 2⁶⁴
  · rw [(opResult_of_alu (by decide)).1]
    simp (config := {decide := true}) only [aluResult, ↓reduceIte]
    simp [SailRV64.rtype]
    omega
  -- SLL: by the low 6 bits of `rs2`
  · rw [(opResult_of_ext (by decide)).1]
    simp (config := {decide := true}) only [extResult, ↓reduceIte]
    simp [SailRV64.rtype, Sail.shift_bits_left, shamt_toNat, Nat.shiftLeft_eq]
  -- SLT: signed
  · rw [(opResult_of_alu (by decide)).1]
    show (if PilLean.Utils.toSignedW 64 x.toNat < PilLean.Utils.toSignedW 64 y.toNat then 1
      else 0) = _
    simp only [toSignedW_eq_toInt]
    by_cases h : x.toInt < y.toInt <;> simp [h, SailRV64.rtype, zopz0zI_s, bool_to_bit,
      bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend]
  -- SLTU: unsigned
  · rw [(opResult_of_alu (by decide)).1]
    show (if x.toNat < y.toNat then 1 else 0) = _
    by_cases h : x.toNat < y.toNat <;> simp [h, SailRV64.rtype, zopz0zI_u, BitVec.toNatInt,
      bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend]
  -- XOR
  · rw [(opResult_of_alu (by decide)).1]
    show x.toNat ^^^ y.toNat = _
    simp [SailRV64.rtype]
  -- SRL: by the low 6 bits of `rs2`
  · rw [(opResult_of_ext (by decide)).1]
    show x.toNat / 2 ^ (y.toNat % 64) = _
    simp [SailRV64.rtype, Sail.shift_bits_right, shamt_toNat, Nat.shiftRight_eq_div_pow]
  -- SRA: by the low 6 bits of `rs2`
  · rw [(opResult_of_ext (by decide)).1]
    simp (config := {decide := true}) only [extResult, ↓reduceIte]
    simp only [SailRV64.rtype, shift_bits_right_arith, shamt_toNat, BitVec.toNatInt,
      BitVec.toNat_sshiftRight]
    have hm : (Int.ofNat (y.toNat % 64)).toNat = y.toNat % 64 := rfl
    rw [hm, sraBits_eq _ _ hx (Nat.mod_lt _ (by decide)), BitVec.msb_eq_decide]
    simp [Nat.shiftRight_eq_div_pow]
  -- OR
  · rw [(opResult_of_alu (by decide)).1]
    show x.toNat ||| y.toNat = _
    simp [SailRV64.rtype]
  -- AND
  · rw [(opResult_of_alu (by decide)).1]
    show x.toNat &&& y.toNat = _
    simp [SailRV64.rtype]


/-! ## Integers as Bit Vectors -/


/-- An integer truncated to `l` bits, as a number. -/
lemma to_bits_truncate_toNat (l : ℕ) (z : ℤ) :
    (to_bits_truncate (l := l) z).toNat = (z % 2 ^ l).toNat := by
  simp only [to_bits_truncate, get_slice_int, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt]
  have h2 : (0 : ℤ) < 2 ^ l := by positivity
  have hd : (2 : ℤ) ^ l ∣ 2 ^ (0 + l + 1) := pow_dvd_pow 2 (by omega)
  have e := Int.emod_emod_of_dvd z hd
  have h0 : 0 ≤ z % 2 ^ (0 + l + 1) := Int.emod_nonneg _ (by positivity)
  rw [← e, Int.toNat_emod h0 h2.le]
  simp only [zero_add]
  congr 1

/-- The signed reading of a 64-bit value is its unsigned one, modulo `2⁶⁴`. -/
lemma toInt_emod (x : BitVec 64) : x.toInt % 2 ^ 64 = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

/-- ZisK's signed reading of a 64-bit value is the two's complement one. -/
lemma toSigned64_eq_toInt (x : BitVec 64) : PilLean.Utils.toSigned64 x.toNat = x.toInt := by
  rw [← PilLean.Utils.toSignedW_64]; exact toSignedW_eq_toInt x


/-- Sail's slice of a bit vector, as a number. -/
lemma sail_extract_toNat {n : ℕ} (v : BitVec n) (hi lo : ℕ) :
    (Sail.BitVec.extractLsb v hi lo).toNat = v.toNat / 2 ^ lo % 2 ^ (hi - lo + 1) := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- The index arithmetic of Sail's slices of a 128-bit value. -/
theorem index_arith : ((2 : ℤ) * ((64 : ℕ) : ℤ)).toNat = 128 ∧ (((64 : ℕ) : ℤ) - 1).toNat = 63 ∧
    ((2 : ℤ) * ((64 : ℕ) : ℤ) - 1).toNat = 127 ∧ (((64 : ℕ) : ℤ)).toNat = 64 := by decide

/-- The low 64 bits of a 128-bit truncation. -/
lemma low_emod (z : ℤ) : (z % 2 ^ 128).toNat % 2 ^ 64 = (z % 2 ^ 64).toNat := by
  have h2 : (0 : ℤ) < 2 ^ 64 := by norm_num
  have hd : (2 : ℤ) ^ 64 ∣ 2 ^ 128 := pow_dvd_pow 2 (by omega)
  rw [← Int.emod_emod_of_dvd z hd, Int.toNat_emod (Int.emod_nonneg _ (by norm_num)) h2.le]
  rfl

/-- The high 64 bits of a 128-bit product. -/
lemma high_emod (z : ℤ) : (z % 2 ^ 128 / 2 ^ 64) = z / 2 ^ 64 % 2 ^ 64 := by
  have h := Int.mul_ediv_add_emod z (2 ^ 128)
  generalize z / 2 ^ 128 = q at h
  generalize hr : z % 2 ^ 128 = r at h ⊢
  subst h
  have hr0 : 0 ≤ r := hr ▸ Int.emod_nonneg _ (by norm_num)
  have hr1 : r < 2 ^ 128 := hr ▸ Int.emod_lt_of_pos _ (by norm_num)
  have e : (2 ^ 128 * q + r) / 2 ^ 64 = r / 2 ^ 64 + q * 2 ^ 64 := by
    rw [show (2 : ℤ) ^ 128 * q + r = r + q * 2 ^ 64 * 2 ^ 64 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.ediv_nonneg hr0 (by norm_num))]
  exact Int.ediv_lt_of_lt_mul (by norm_num) (by norm_num; omega)

/-- `mul`: ZisK's operation is RISC-V's. -/
lemma opResult_mul (x y : BitVec 64) :
    opResult OP_MUL x.toNat y.toNat = (SailRV64.mul y x ⟨.Low, .Signed, .Signed⟩).toNat := by
  rw [(opResult_of_mul (by decide)).1]
  simp (config := {decide := true}) only [mulResult, ↓reduceIte]
  simp only [SailRV64.mul, mult_to_bits_half, BitVec.toNat_setWidth, sail_extract_toNat,
    to_bits_truncate_toNat]
  simp only [index_arith, Nat.reduceSub, Nat.reduceAdd, pow_zero, Nat.div_one, Nat.mod_mod]
  rw [low_emod, Int.mul_emod, toInt_emod, toInt_emod]
  norm_cast

/-- The high 64 bits of a 128-bit truncation, as a natural number. -/
lemma high_toNat (z : ℤ) : (z % 2 ^ 128).toNat / 2 ^ 64 % 2 ^ 64 = (z / 2 ^ 64 % 2 ^ 64).toNat := by
  rw [← high_emod]
  have h0 : 0 ≤ z % 2 ^ 128 := Int.emod_nonneg _ (by norm_num)
  have h1 : z % 2 ^ 128 < 2 ^ 128 := Int.emod_lt_of_pos _ (by norm_num)
  have e : (z % 2 ^ 128).toNat / 2 ^ 64 = (z % 2 ^ 128 / 2 ^ 64).toNat := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn, show ((2 : ℤ) ^ 64) = ((2 ^ 64 : ℕ) : ℤ) by norm_num, ← Int.natCast_ediv]
    simp only [Int.toNat_natCast]
  rw [e, Nat.mod_eq_of_lt]
  have : z % 2 ^ 128 / 2 ^ 64 < 2 ^ 64 := Int.ediv_lt_of_lt_mul (by norm_num) (by norm_num; omega)
  omega

/-- `mulh`: ZisK's operation is RISC-V's. -/
lemma opResult_mulh (x y : BitVec 64) :
    opResult OP_MULH x.toNat y.toNat = (SailRV64.mul y x ⟨.High, .Signed, .Signed⟩).toNat := by
  rw [(opResult_of_mul (by decide)).1]
  simp (config := {decide := true}) only [mulResult, ↓reduceIte]
  simp only [SailRV64.mul, mult_to_bits_half, BitVec.toNat_setWidth, sail_extract_toNat,
    to_bits_truncate_toNat, index_arith, high64, toSigned64_eq_toInt, Nat.reduceSub,
    Nat.reduceAdd, Nat.mod_mod]
  exact (high_toNat _).symm

/-- `mulhsu`: ZisK's operation is RISC-V's. -/
lemma opResult_mulhsu (x y : BitVec 64) :
    opResult OP_MULSUH x.toNat y.toNat = (SailRV64.mul y x ⟨.High, .Signed, .Unsigned⟩).toNat := by
  rw [(opResult_of_mul (by decide)).1]
  simp (config := {decide := true}) only [mulResult, ↓reduceIte]
  simp only [SailRV64.mul, mult_to_bits_half, BitVec.toNat_setWidth, sail_extract_toNat,
    to_bits_truncate_toNat, index_arith, high64, toSigned64_eq_toInt, BitVec.toNatInt,
    Nat.reduceSub, Nat.reduceAdd, Nat.mod_mod]
  exact (high_toNat _).symm

/-- `mulhu`: ZisK's operation is RISC-V's. -/
lemma opResult_mulhu (x y : BitVec 64) :
    opResult OP_MULUH x.toNat y.toNat = (SailRV64.mul y x ⟨.High, .Unsigned, .Unsigned⟩).toNat := by
  rw [(opResult_of_mul (by decide)).1]
  simp (config := {decide := true}) only [mulResult, ↓reduceIte]
  simp only [SailRV64.mul, mult_to_bits_half, BitVec.toNat_setWidth, sail_extract_toNat,
    to_bits_truncate_toNat, index_arith, BitVec.toNatInt, Nat.reduceSub, Nat.reduceAdd,
    Nat.mod_mod]
  have hx := x.isLt
  have hy := y.isLt
  have hxy : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  rw [show Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : ℕ) : ℤ) by push_cast; rfl,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hxy), Int.toNat_natCast,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]

/-- A 64-bit value is 0, signed, when it is 0. -/
lemma toInt_eq_zero_iff (y : BitVec 64) : y.toInt = 0 ↔ y.toNat = 0 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := y.isLt; split <;> omega

/-- A signed 64-bit value is at most `2⁶³` in absolute value. -/
lemma toInt_natAbs_le (x : BitVec 64) : x.toInt.natAbs ≤ 2 ^ 63 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega

/-- `div`: ZisK's operation is RISC-V's. -/
lemma opResult_div (x y : BitVec 64) :
    opResult OP_DIV x.toNat y.toNat = (SailRV64.div y x false).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.div, to_bits_truncate_toNat, toSigned64_eq_toInt, toUnsignedW,
    Functions.xlen, LeanRV64D.not, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  by_cases hy : y.toNat = 0
  · have : y.toInt = 0 := (toInt_eq_zero_iff y).2 hy
    simp only [hy, this, ↓reduceIte, beq_self_eq_true]
    decide
  · have : y.toInt ≠ 0 := fun h => hy ((toInt_eq_zero_iff y).1 h)
    simp only [hy, this, ↓reduceIte, beq_iff_eq]
    have hb : (x.toInt.tdiv y.toInt).natAbs ≤ 2 ^ 63 :=
      (Int.natAbs_tdiv_le_natAbs _ _).trans (toInt_natAbs_le x)
    generalize x.toInt.tdiv y.toInt = q at hb ⊢
    by_cases hq : 2 ^ 63 ≤ q
    · have : q = 2 ^ 63 := by omega
      subst this; decide
    · split
      · rename_i h; simp at h; omega
      · rfl

/-- `divu`: ZisK's operation is RISC-V's. -/
lemma opResult_divu (x y : BitVec 64) :
    opResult OP_DIVU x.toNat y.toNat = (SailRV64.div y x true).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.div, to_bits_truncate_toNat, LeanRV64D.not, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hy : y.toNat = 0
  · simp [hy]
  · have hx := x.isLt
    simp only [hy, ↓reduceIte, beq_iff_eq, Int.natCast_eq_zero]
    have hd := Nat.div_le_self x.toNat y.toNat
    rw [← Int.ofNat_tdiv, Int.emod_eq_of_lt (by positivity) (by omega)]
    rfl

/-- `rem`: ZisK's operation is RISC-V's. -/
lemma opResult_rem (x y : BitVec 64) :
    opResult OP_REM x.toNat y.toNat = (SailRV64.rem false y x).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.rem, to_bits_truncate_toNat, toSigned64_eq_toInt, toUnsignedW,
    Bool.false_eq_true, ↓reduceIte]
  by_cases hy : y.toNat = 0
  · have : y.toInt = 0 := (toInt_eq_zero_iff y).2 hy
    simp only [hy, this, ↓reduceIte, beq_self_eq_true, toInt_emod]
    rfl
  · have : y.toInt ≠ 0 := fun h => hy ((toInt_eq_zero_iff y).1 h)
    simp only [hy, this, ↓reduceIte, beq_iff_eq]

/-- `remu`: ZisK's operation is RISC-V's. -/
lemma opResult_remu (x y : BitVec 64) :
    opResult OP_REMU x.toNat y.toNat = (SailRV64.rem true y x).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.rem, to_bits_truncate_toNat, ↓reduceIte]
  have hx := x.isLt
  by_cases hy : y.toNat = 0
  · simp only [hy, ↓reduceIte, Int.natCast_zero, beq_self_eq_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  · simp only [hy, ↓reduceIte, beq_iff_eq, Int.natCast_eq_zero]
    rw [← Int.ofNat_tmod, Int.emod_eq_of_lt (by omega) (by
      have := Nat.mod_le x.toNat y.toNat; omega)]
    rfl

/-! ## The Bit-Manipulation Operations -/


/-- Complementing a 64-bit value is xoring it with all ones. -/
lemma xor_allOnes (y : BitVec 64) : y.toNat ^^^ (2 ^ 64 - 1) = (~~~y).toNat := by
  rw [show (2 : ℕ) ^ 64 - 1 = (BitVec.allOnes 64).toNat by rw [BitVec.toNat_allOnes],
    ← BitVec.toNat_xor, BitVec.xor_allOnes]

/-- `andn`: ZisK's operation is RISC-V's. -/
lemma opResult_andn (x y : BitVec 64) :
    opResult OP_ANDN x.toNat y.toNat = (SailRV64.zbb_rtype y x .ANDN).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  rw [xor_allOnes, ← BitVec.toNat_and]; rfl

/-- `orn`: ZisK's operation is RISC-V's. -/
lemma opResult_orn (x y : BitVec 64) :
    opResult OP_ORN x.toNat y.toNat = (SailRV64.zbb_rtype y x .ORN).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  rw [xor_allOnes, ← BitVec.toNat_or]; rfl

/-- `xnor`: ZisK's operation is RISC-V's. -/
lemma opResult_xnor (x y : BitVec 64) :
    opResult OP_XNOR x.toNat y.toNat = (SailRV64.zbb_rtype y x .XNOR).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  rw [← BitVec.toNat_xor, xor_allOnes]
  simp [SailRV64.zbb_rtype]

/-- `max`: ZisK's operation is RISC-V's. -/
lemma opResult_max (x y : BitVec 64) :
    opResult OP_MAX x.toNat y.toNat = (SailRV64.zbb_rtype y x .MAX).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte, toSignedW_eq_toInt]
  by_cases h : y.toInt < x.toInt <;> simp [h, SailRV64.zbb_rtype, zopz0zK_s]

/-- `maxu`: ZisK's operation is RISC-V's. -/
lemma opResult_maxu (x y : BitVec 64) :
    opResult OP_MAXU x.toNat y.toNat = (SailRV64.zbb_rtype y x .MAXU).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  by_cases h : y.toNat < x.toNat <;> simp [h, SailRV64.zbb_rtype, zopz0zK_u, BitVec.toNatInt]

/-- `min`: ZisK's operation is RISC-V's. -/
lemma opResult_min (x y : BitVec 64) :
    opResult OP_MIN x.toNat y.toNat = (SailRV64.zbb_rtype y x .MIN).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte, toSignedW_eq_toInt]
  by_cases h : x.toInt < y.toInt <;> simp [h, SailRV64.zbb_rtype, zopz0zI_s]

/-- `minu`: ZisK's operation is RISC-V's. -/
lemma opResult_minu (x y : BitVec 64) :
    opResult OP_MINU x.toNat y.toNat = (SailRV64.zbb_rtype y x .MINU).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  by_cases h : x.toNat < y.toNat <;> simp [h, SailRV64.zbb_rtype, zopz0zI_u, BitVec.toNatInt]

/-- ZisK's rotation left of a 64-bit value is the rotation left. -/
lemma rolBits_eq (x : BitVec 64) {s : ℕ} (hs : s < 64) :
    rolBits 64 x.toNat s = (x.rotateLeft s).toNat := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    rolBits]
  have hx := x.isLt
  have hm : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ (64 - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm]; exact hx
  rw [hm, Nat.mul_mod_mul_right, Nat.mul_comm (x.toNat % 2 ^ (64 - s)),
    Nat.two_pow_add_eq_or_of_lt hq]

/-- Sail's shift right by a positive integer is the shift right by it. -/
lemma ushiftRight_int (x : BitVec 64) (n : ℕ) : x >>> ((n + 1 : ℕ) : ℤ) = x >>> (n + 1) := rfl

/-- Sail's shift left by a positive integer is the shift left by it. -/
lemma shiftLeft_int (x : BitVec 64) (n : ℕ) : x <<< ((n : ℕ) : ℤ) = x <<< n := rfl

/-- The shift amount of a 64-bit rotation: the low 6 bits of `rs2`. -/
lemma shamt6 (y : BitVec 64) :
    (BitVec.toNatInt (Sail.BitVec.extractLsb y 5 0)).toNat = y.toNat % 64 := by
  simp [BitVec.toNatInt, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  omega

/-- `rol`: ZisK's operation is RISC-V's. -/
lemma opResult_rol (x y : BitVec 64) :
    opResult OP_ROL x.toNat y.toNat = (SailRV64.zbb_rtype y x .ROL).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [rolBits_eq x (Nat.mod_lt _ (by decide))]
  simp only [SailRV64.zbb_rtype, rotate_bits_left, rotatel, shamt6, Sail.BitVec.length]
  have hs := Nat.mod_lt y.toNat (show 64 > 0 by decide)
  obtain ⟨n, hn⟩ : ∃ n, 64 - y.toNat % 64 = n + 1 := ⟨64 - y.toNat % 64 - 1, by omega⟩
  rw [show ((64 : ℕ) : ℤ) - ((y.toNat % 64 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega, ushiftRight_int,
    ← hn, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hs]


/-- ZisK's rotation right of a 64-bit value is the rotation right. -/
lemma rorBits_eq (x : BitVec 64) {s : ℕ} (hs : s < 64) :
    rorBits 64 x.toNat s = (x.rotateRight s).toNat := by
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    rorBits]
  have hx := x.isLt
  have hm : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm]; exact hx
  rw [hm, Nat.mul_mod_mul_right, Nat.mul_comm (x.toNat % 2 ^ s), Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hq, Nat.add_comm]

/-- `ror`: ZisK's operation is RISC-V's. -/
lemma opResult_ror (x y : BitVec 64) :
    opResult OP_ROR x.toNat y.toNat = (SailRV64.zbb_rtype y x .ROR).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [rorBits_eq x (Nat.mod_lt _ (by decide))]
  simp only [SailRV64.zbb_rtype, rotate_bits_right, rotater, shamt6, Sail.BitVec.length]
  have hs := Nat.mod_lt y.toNat (show 64 > 0 by decide)
  rw [show ((64 : ℕ) : ℤ) - ((y.toNat % 64 : ℕ) : ℤ) = ((64 - y.toNat % 64 : ℕ) : ℤ) by omega,
    shiftLeft_int, BitVec.rotateRight_def, Nat.mod_eq_of_lt hs]

/-- `sh2add`: ZisK's operation is RISC-V's. -/
lemma opResult_sh2add (x y : BitVec 64) :
    opResult OP_SH2ADD x.toNat y.toNat = (SailRV64.zba_rtype y x 2).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  simp [SailRV64.zba_rtype, Sail.shift_bits_left, Nat.shiftLeft_eq]

/-- `sh3add`: ZisK's operation is RISC-V's. -/
lemma opResult_sh3add (x y : BitVec 64) :
    opResult OP_SH3ADD x.toNat y.toNat = (SailRV64.zba_rtype y x 3).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  simp [SailRV64.zba_rtype, Sail.shift_bits_left, Nat.shiftLeft_eq]

/-- `sh1add`: ZisK's operation is RISC-V's. -/
lemma opResult_sh1add (x y : BitVec 64) :
    opResult OP_SH1ADD x.toNat y.toNat = (SailRV64.zba_rtype y x 1).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  simp [SailRV64.zba_rtype, Sail.shift_bits_left, Nat.shiftLeft_eq]

/-- `pack`: ZisK's operation is RISC-V's. -/
lemma opResult_pack (x y : BitVec 64) :
    opResult OP_PACK x.toNat y.toNat = (SailRV64.zbkb_rtype y x .PACK).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbkb_rtype]
  show _ = ((Sail.BitVec.extractLsb y 31 0 : BitVec 32) ++
    (Sail.BitVec.extractLsb x 31 0 : BitVec 32)).toNat
  rw [BitVec.toNat_append, sail_extract_toNat, sail_extract_toNat]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_zero, Nat.div_one, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.add_comm,
    Nat.mul_comm]

/-- `packh`: ZisK's operation is RISC-V's. -/
lemma opResult_packh (x y : BitVec 64) :
    opResult OP_PACK_H x.toNat y.toNat = (SailRV64.zbkb_rtype y x .PACKH).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbkb_rtype, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_append, sail_extract_toNat, Nat.reduceSub, Nat.reduceAdd, pow_zero, Nat.div_one,
    Nat.shiftLeft_eq]
  have h1 := Nat.mod_lt x.toNat (show 2 ^ 8 > 0 by decide)
  have h2 := Nat.mod_lt y.toNat (show 2 ^ 8 > 0 by decide)
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h1]
  generalize x.toNat % 2 ^ 8 = A at *
  generalize y.toNat % 2 ^ 8 = B at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The bit mask of a single-bit operation, `1 <<< (rs2 mod 64)`. -/
def bitMask (y : BitVec 64) : BitVec 64 := 1#64 <<< (y &&& 63#64)

lemma bitMask_toNat (y : BitVec 64) : (bitMask y).toNat = 2 ^ (y.toNat % 64) := by
  have h : (y &&& 63#64).toNat = y.toNat % 64 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hs := Nat.mod_lt y.toNat (show 64 > 0 by decide)
  rw [bitMask, BitVec.shiftLeft_eq', h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)]

/-- The low 6 bits of a 64-bit value, as a number. -/
lemma and63 (y : BitVec 64) : (y &&& 63#64).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

/-- Bit `rs2 mod 64` of `rs1` is set when `rs1` and the mask share a bit. -/
lemma testBit_bitMask (x y : BitVec 64) :
    x.toNat.testBit (y.toNat % 64) = (x &&& bitMask y != 0#64) := by
  rw [BitVec.testBit_toNat, ← and63, show x.getLsbD (y &&& 63#64).toNat =
    (x >>> (y &&& 63#64)).getLsbD 0 by
      rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, Nat.add_zero]]
  unfold bitMask
  bv_decide

/-- Sail's mask of a single-bit operation. -/
lemma sail_mask (y : BitVec 64) :
    shift_bits_left (zero_extend (m := 64) (0b1 : BitVec 1)) (Sail.BitVec.extractLsb y 5 0) =
      bitMask y := by
  have h : (Sail.BitVec.extractLsb y 5 0).toNat = (y &&& 63#64).toNat := by
    rw [and63]; simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  rw [bitMask, Sail.shift_bits_left, BitVec.shiftLeft_eq', h, ← BitVec.shiftLeft_eq']
  rfl

/-- `bset`: ZisK's operation is RISC-V's. -/
lemma opResult_bset (x y : BitVec 64) :
    opResult OP_BSET x.toNat y.toNat = (SailRV64.zbs_rtype y x .BSET).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbs_rtype]
  rw [sail_mask, testBit_bitMask, ← bitMask_toNat]
  split
  · rename_i h; exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)
  · rename_i h
    rw [← BitVec.toNat_add_of_not_uaddOverflow (by revert h; unfold bitMask; bv_decide)]
    exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)

/-- `bclr`: ZisK's operation is RISC-V's. -/
lemma opResult_bclr (x y : BitVec 64) :
    opResult OP_BCLR x.toNat y.toNat = (SailRV64.zbs_rtype y x .BCLR).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbs_rtype]
  rw [sail_mask, testBit_bitMask, ← bitMask_toNat]
  split
  · rename_i h
    rw [← BitVec.toNat_sub_of_le (by revert h; unfold bitMask; bv_decide)]
    exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)
  · rename_i h; exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)

/-- `binv`: ZisK's operation is RISC-V's. -/
lemma opResult_binv (x y : BitVec 64) :
    opResult OP_BINV x.toNat y.toNat = (SailRV64.zbs_rtype y x .BINV).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbs_rtype]
  rw [sail_mask, testBit_bitMask, ← bitMask_toNat]
  split
  · rename_i h
    rw [← BitVec.toNat_sub_of_le (by revert h; unfold bitMask; bv_decide)]
    exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)
  · rename_i h
    rw [← BitVec.toNat_add_of_not_uaddOverflow (by revert h; unfold bitMask; bv_decide)]
    exact congrArg BitVec.toNat (by revert h; unfold bitMask; bv_decide)

/-- `bext`: ZisK's operation is RISC-V's. -/
lemma opResult_bext (x y : BitVec 64) :
    opResult OP_BEXT x.toNat y.toNat = (SailRV64.zbs_rtype y x .BEXT).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbs_rtype]
  rw [sail_mask]
  have hb := testBit_bitMask x y
  rw [Nat.testBit_eq_decide_div_mod_eq] at hb
  rcases Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ (y.toNat % 64)) with h | h <;>
    rw [h] at hb ⊢ <;> simp at hb <;> simp only [bool_to_bit, bool_bit_forwards, zero_extend,
      Sail.BitVec.zeroExtend, zeros, BitVec.zero_eq]
  · simp [hb]
  · have : (x &&& bitMask y != 0#64) = true := by simpa using hb
    rw [this]; rfl

/-! ## The 32-Bit Operations -/

/-- ZisK's sign extension of a 32-bit value is Sail's. -/
lemma sext32_eq (v : BitVec 32) : sext32 v.toNat = (sign_extend (m := 64) v).toNat := by
  simp only [sign_extend, Sail.BitVec.signExtend, sext32]
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide]
  have := v.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> simp only [decide_eq_true_eq] <;> split <;> omega

/-- The low 32 bits of a 64-bit value, as a number. -/
lemma low32 (x : BitVec 64) : (Sail.BitVec.extractLsb x 31 0).toNat = x.toNat % 2 ^ 32 := by
  simp [sail_extract_toNat]

/-- ZisK's arithmetic shift right of a 32-bit value, as complement, shift, complement. -/
lemma sraBits_eq32 (a s : ℕ) (ha : a < 2 ^ 32) (hs : s < 32) :
    sraBits 32 a s = if 2 ^ 31 ≤ a then 2 ^ 32 - 1 - (2 ^ 32 - 1 - a) / 2 ^ s else a / 2 ^ s := by
  unfold sraBits
  have hk : 0 < 2 ^ s := Nat.two_pow_pos s
  have hmk : 2 ^ (32 - s) * 2 ^ s = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
  have hm1 : 2 ^ (32 - s) ≥ 2 := by
    calc 2 ^ (32 - s) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := by norm_num
  by_cases h : 2 ^ 31 ≤ a
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    -- `a = q 2ˢ + r`, and its complement shifted is `2^(64-s) - 1 - q`
    set q := a / 2 ^ s
    set r := a % 2 ^ s
    have hqr : a = q * 2 ^ s + r := (Nat.div_add_mod' a (2 ^ s)).symm
    have hr : r < 2 ^ s := Nat.mod_lt _ hk
    have hq : q < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul hk, hmk]; exact ha
    have hd : (2 ^ 32 - 1 - a) / 2 ^ s = 2 ^ (32 - s) - 1 - q := by
      have e : 2 ^ 32 - 1 - a = (2 ^ (32 - s) - 1 - q) * 2 ^ s + (2 ^ s - 1 - r) := by
        have : (2 ^ (32 - s) - 1 - q) * 2 ^ s + q * 2 ^ s + 2 ^ s = 2 ^ 32 := by
          rw [← hmk, ← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
        omega
      rw [e, Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hd]
    have hM : 2 ^ (32 - s) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
    generalize 2 ^ (32 - s) = M at *
    clear_value q r
    omega
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]; simp

/-- ZisK's signed reading of a 32-bit value is the two's complement one. -/
lemma toSignedW_eq_toInt32 (x : BitVec 32) : PilLean.Utils.toSignedW 32 x.toNat = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold PilLean.Utils.toSignedW
  by_cases h : x.toNat < 2 ^ (32 - 1)
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; push_cast; rfl

/-- ZisK's rotation left of a 32-bit value is the rotation left. -/
lemma rolBits_eq32 (x : BitVec 32) {s : ℕ} (hs : s < 32) :
    rolBits 32 x.toNat s = (x.rotateLeft s).toNat := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    rolBits]
  have hx := x.isLt
  have hm : 2 ^ 32 = 2 ^ (32 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ (32 - s) < 2 ^ s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm]; exact hx
  rw [hm, Nat.mul_mod_mul_right, Nat.mul_comm (x.toNat % 2 ^ (32 - s)),
    Nat.two_pow_add_eq_or_of_lt hq]

/-- ZisK's rotation right of a 32-bit value is the rotation right. -/
lemma rorBits_eq32 (x : BitVec 32) {s : ℕ} (hs : s < 32) :
    rorBits 32 x.toNat s = (x.rotateRight s).toNat := by
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    rorBits]
  have hx := x.isLt
  have hm : 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hm]; exact hx
  rw [hm, Nat.mul_mod_mul_right, Nat.mul_comm (x.toNat % 2 ^ s), Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt hq, Nat.add_comm]

/-- `addw`: ZisK's operation is RISC-V's. -/
lemma opResult_addw (x y : BitVec 64) :
    opResult OP_ADD_W x.toNat y.toNat = (SailRV64.rtypew .ADDW y x).toNat := by
  rw [show OP_ADD_W = OP_ADD + 0x10 from rfl, (opResult_of_w (by decide)).1]
  simp (config := {decide := true}) only [wResult, aluResult, ↓reduceIte]
  simp only [SailRV64.rtypew, ← sext32_eq, BitVec.toNat_add, low32]

/-- The signed reading of a 32-bit value is its unsigned one, modulo `2³²`. -/
lemma toInt_emod32 (x : BitVec 32) : x.toInt % 2 ^ 32 = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

/-- The shift amount of a 32-bit shift: the low 5 bits of `rs2`. -/
lemma shamt5 (y : BitVec 64) :
    (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb y 31 0) 4 0).toNat = y.toNat % 32 := by
  rw [sail_extract_toNat, low32]; omega

/-- `subw`: ZisK's operation is RISC-V's. -/
lemma opResult_subw (x y : BitVec 64) :
    opResult OP_SUB_W x.toNat y.toNat = (SailRV64.rtypew .SUBW y x).toNat := by
  rw [show OP_SUB_W = OP_SUB + 0x10 from rfl, (opResult_of_w (by decide)).1]
  simp (config := {decide := true}) only [wResult, aluResult, ↓reduceIte]
  simp only [SailRV64.rtypew, ← sext32_eq, BitVec.toNat_sub, low32]
  congr 1; omega

/-- `sllw`: ZisK's operation is RISC-V's. -/
lemma opResult_sllw (x y : BitVec 64) :
    opResult OP_SLL_W x.toNat y.toNat = (SailRV64.rtypew .SLLW y x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.rtypew, ← sext32_eq, Sail.shift_bits_left, BitVec.shiftLeft_eq',
    BitVec.toNat_shiftLeft, shamt5, low32, Nat.shiftLeft_eq]

/-- `srlw`: ZisK's operation is RISC-V's. -/
lemma opResult_srlw (x y : BitVec 64) :
    opResult OP_SRL_W x.toNat y.toNat = (SailRV64.rtypew .SRLW y x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.rtypew, ← sext32_eq, Sail.shift_bits_right, BitVec.ushiftRight_eq',
    BitVec.toNat_ushiftRight, shamt5, low32, Nat.shiftRight_eq_div_pow]

/-- `sraw`: ZisK's operation is RISC-V's. -/
lemma opResult_sraw (x y : BitVec 64) :
    opResult OP_SRA_W x.toNat y.toNat = (SailRV64.rtypew .SRAW y x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.rtypew, ← sext32_eq, shift_bits_right_arith, BitVec.toNatInt, shamt5,
    BitVec.toNat_sshiftRight]
  have hm : (Int.ofNat (y.toNat % 32)).toNat = y.toNat % 32 := rfl
  have hx := (Sail.BitVec.extractLsb x 31 0).isLt
  rw [hm, ← low32, sraBits_eq32 _ _ hx (Nat.mod_lt _ (by decide)), BitVec.msb_eq_decide]
  simp [Nat.shiftRight_eq_div_pow]

/-- `mulw`: ZisK's operation is RISC-V's. -/
lemma opResult_mulw (x y : BitVec 64) :
    opResult OP_MUL_W x.toNat y.toNat = (SailRV64.mulw y x).toNat := by
  rw [(opResult_of_mul (by decide)).1]
  simp (config := {decide := true}) only [mulResult, ↓reduceIte]
  simp only [SailRV64.mulw, ← sext32_eq, to_bits_truncate_toNat]
  congr 1
  rw [Int.mul_emod, toInt_emod32, toInt_emod32, low32, low32]
  norm_cast
  rw [← Nat.mul_mod]
  omega

/-- A 32-bit value is 0, signed, when it is 0. -/
lemma toInt_eq_zero_iff32 (y : BitVec 32) : y.toInt = 0 ↔ y.toNat = 0 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := y.isLt; split <;> omega

/-- A signed 32-bit value is at most `2³¹` in absolute value. -/
lemma toInt_natAbs_le32 (x : BitVec 32) : x.toInt.natAbs ≤ 2 ^ 31 := by
  rw [BitVec.toInt_eq_toNat_cond]; have := x.isLt; split <;> omega

/-- `divw`: ZisK's operation is RISC-V's. -/
lemma opResult_divw (x y : BitVec 64) :
    opResult OP_DIV_W x.toNat y.toNat = (SailRV64.divw y x false).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.divw, ← sext32_eq, to_bits_truncate_toNat, toUnsignedW, LeanRV64D.not,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  rw [← low32 x, ← low32 y, toSignedW_eq_toInt32, toSignedW_eq_toInt32]
  generalize Sail.BitVec.extractLsb x 31 0 = X
  generalize Sail.BitVec.extractLsb y 31 0 = Y
  by_cases hy : Y.toNat = 0
  · have : Y.toInt = 0 := (toInt_eq_zero_iff32 Y).2 hy
    simp only [hy, this, ↓reduceIte, beq_self_eq_true]
    decide
  · have : Y.toInt ≠ 0 := fun h => hy ((toInt_eq_zero_iff32 Y).1 h)
    simp only [hy, this, ↓reduceIte, beq_iff_eq]
    have hb : (X.toInt.tdiv Y.toInt).natAbs ≤ 2 ^ 31 :=
      (Int.natAbs_tdiv_le_natAbs _ _).trans (toInt_natAbs_le32 X)
    generalize X.toInt.tdiv Y.toInt = q at hb ⊢
    by_cases hq : 2 ^ 31 ≤ q
    · have : q = 2 ^ 31 := by omega
      subst this; decide
    · split
      · rename_i h; simp at h; omega
      · rfl

/-- `divuw`: ZisK's operation is RISC-V's. -/
lemma opResult_divuw (x y : BitVec 64) :
    opResult OP_DIVU_W x.toNat y.toNat = (SailRV64.divw y x true).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.divw, ← sext32_eq, to_bits_truncate_toNat, LeanRV64D.not, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← low32 x, ← low32 y]
  generalize Sail.BitVec.extractLsb x 31 0 = X
  generalize Sail.BitVec.extractLsb y 31 0 = Y
  by_cases hy : Y.toNat = 0
  · simp only [hy, ↓reduceIte, beq_self_eq_true, Int.natCast_zero]; decide
  · have hx := X.isLt
    simp only [hy, ↓reduceIte, beq_iff_eq, Int.natCast_eq_zero]
    have hd := Nat.div_le_self X.toNat Y.toNat
    rw [← Int.ofNat_tdiv, Int.emod_eq_of_lt (by positivity) (by omega)]
    rfl

/-- `remw`: ZisK's operation is RISC-V's. -/
lemma opResult_remw (x y : BitVec 64) :
    opResult OP_REM_W x.toNat y.toNat = (SailRV64.remw false y x).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.remw, ← sext32_eq, to_bits_truncate_toNat, toUnsignedW,
    Bool.false_eq_true, ↓reduceIte]
  rw [← low32 x, ← low32 y, toSignedW_eq_toInt32, toSignedW_eq_toInt32]
  generalize Sail.BitVec.extractLsb x 31 0 = X
  generalize Sail.BitVec.extractLsb y 31 0 = Y
  by_cases hy : Y.toNat = 0
  · have : Y.toInt = 0 := (toInt_eq_zero_iff32 Y).2 hy
    simp only [hy, this, ↓reduceIte, beq_self_eq_true, toInt_emod32]
    rfl
  · have : Y.toInt ≠ 0 := fun h => hy ((toInt_eq_zero_iff32 Y).1 h)
    simp only [hy, this, ↓reduceIte, beq_iff_eq]

/-- `remuw`: ZisK's operation is RISC-V's. -/
lemma opResult_remuw (x y : BitVec 64) :
    opResult OP_REMU_W x.toNat y.toNat = (SailRV64.remw true y x).toNat := by
  rw [(opResult_of_div (by decide)).1]
  simp (config := {decide := true}) only [divResult, ↓reduceIte]
  simp only [SailRV64.remw, ← sext32_eq, to_bits_truncate_toNat, ↓reduceIte]
  rw [← low32 x, ← low32 y]
  generalize Sail.BitVec.extractLsb x 31 0 = X
  generalize Sail.BitVec.extractLsb y 31 0 = Y
  have hx := X.isLt
  by_cases hy : Y.toNat = 0
  · simp only [hy, ↓reduceIte, Int.natCast_zero, beq_self_eq_true]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  · simp only [hy, ↓reduceIte, beq_iff_eq, Int.natCast_eq_zero]
    rw [← Int.ofNat_tmod, Int.emod_eq_of_lt (by omega) (by
      have := Nat.mod_le X.toNat Y.toNat; omega)]
    rfl

/-- The shift amount of a 32-bit rotation: the low 5 bits of `rs2`. -/
lemma shamtw (y : BitVec 64) :
    (BitVec.toNatInt (Sail.BitVec.extractLsb y 4 0)).toNat = y.toNat % 32 := by
  simp [BitVec.toNatInt, Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb']
  omega

/-- The low 32 bits of a 64-bit value, as a number. -/
lemma setWidth32 (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := by simp

/-- `rolw`: ZisK's operation is RISC-V's. -/
lemma opResult_rolw (x y : BitVec 64) :
    opResult OP_ROL_W x.toNat y.toNat = (SailRV64.zbb_rtypew y x .ROLW).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbb_rtypew, ← sext32_eq]
  rw [← setWidth32, rolBits_eq32 _ (Nat.mod_lt _ (by decide))]
  simp only [rotate_bits_left, rotatel, shamtw, Sail.BitVec.length]
  have hs := Nat.mod_lt y.toNat (show 32 > 0 by decide)
  obtain ⟨n, hn⟩ : ∃ n, 32 - y.toNat % 32 = n + 1 := ⟨32 - y.toNat % 32 - 1, by omega⟩
  rw [show ((32 : ℕ) : ℤ) - ((y.toNat % 32 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
    show BitVec.setWidth 32 x >>> ((n + 1 : ℕ) : ℤ) = BitVec.setWidth 32 x >>> (n + 1) from rfl,
    ← hn, BitVec.rotateLeft_def, Nat.mod_eq_of_lt hs]

/-- `packw`: ZisK's operation is RISC-V's. -/
lemma opResult_packw (x y : BitVec 64) :
    opResult OP_PACK_W x.toNat y.toNat = (SailRV64.zbkb_packw y x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbkb_packw]
  show _ = (sign_extend (m := 64) ((Sail.BitVec.extractLsb y 15 0 : BitVec 16) ++
    (Sail.BitVec.extractLsb x 15 0 : BitVec 16) : BitVec 32)).toNat
  rw [← sext32_eq, BitVec.toNat_append, sail_extract_toNat, sail_extract_toNat]
  simp only [Nat.reduceSub, Nat.reduceAdd, pow_zero, Nat.div_one, Nat.shiftLeft_eq]
  have h1 := Nat.mod_lt x.toNat (show 2 ^ 16 > 0 by decide)
  have h2 := Nat.mod_lt y.toNat (show 2 ^ 16 > 0 by decide)
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h1]
  generalize x.toNat % 2 ^ 16 = A at *
  generalize y.toNat % 2 ^ 16 = B at *
  unfold sextBits sext32
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> split <;> omega

/-- `rorw`: ZisK's operation is RISC-V's. -/
lemma opResult_rorw (x y : BitVec 64) :
    opResult OP_ROR_W x.toNat y.toNat = (SailRV64.zbb_rtypew y x .RORW).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbb_rtypew, ← sext32_eq]
  rw [← setWidth32, rorBits_eq32 _ (Nat.mod_lt _ (by decide))]
  simp only [rotate_bits_right, rotater, shamtw, Sail.BitVec.length]
  have hs := Nat.mod_lt y.toNat (show 32 > 0 by decide)
  rw [show ((32 : ℕ) : ℤ) - ((y.toNat % 32 : ℕ) : ℤ) = ((32 - y.toNat % 32 : ℕ) : ℤ) by omega,
    show BitVec.setWidth 32 x <<< ((32 - y.toNat % 32 : ℕ) : ℤ) =
      BitVec.setWidth 32 x <<< (32 - y.toNat % 32) from rfl,
    BitVec.rotateRight_def, Nat.mod_eq_of_lt hs]

/-! ## Every Register Operation of `OP` and `OP-32` -/

/-- **ZisK's register operations are RISC-V's.** On 64-bit values, the operation ZisK's transpiler
gives a register operation of `OP` or `OP-32` computes what riscv-lean says RISC-V computes. -/
theorem opResult_sailRFun (op : ROp) (hop : op ∈ regOps) (x y : BitVec 64) :
    opResult op.zop x.toNat y.toNat = (sailRFun op x y).toNat := by
  cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;> simp only [ROp.zop, sailRFun]
  -- I Base Integer Instructions (64-bit)
  · exact opResult_rtype .ADD x y
  · exact opResult_rtype .SUB x y
  · exact opResult_rtype .SLL x y
  · exact opResult_rtype .SLT x y
  · exact opResult_rtype .SLTU x y
  · exact opResult_rtype .XOR x y
  · exact opResult_rtype .SRL x y
  · exact opResult_rtype .SRA x y
  · exact opResult_rtype .OR x y
  · exact opResult_rtype .AND x y
  -- I Base Integer Instructions (32-bit)
  · exact opResult_addw x y
  · exact opResult_subw x y
  · exact opResult_sllw x y
  · exact opResult_srlw x y
  · exact opResult_sraw x y
  -- M extension
  · exact opResult_mul x y
  · exact opResult_mulh x y
  · exact opResult_mulhsu x y
  · exact opResult_mulhu x y
  · exact opResult_div x y
  · exact opResult_divu x y
  · exact opResult_rem x y
  · exact opResult_remu x y
  · exact opResult_mulw x y
  · exact opResult_divw x y
  · exact opResult_divuw x y
  · exact opResult_remw x y
  · exact opResult_remuw x y
  -- B extension
  · exact opResult_andn x y
  · exact opResult_orn x y
  · exact opResult_xnor x y
  · exact opResult_min x y
  · exact opResult_minu x y
  · exact opResult_max x y
  · exact opResult_maxu x y
  · exact opResult_rol x y
  · exact opResult_ror x y
  · exact opResult_rolw x y
  · exact opResult_rorw x y
  · exact opResult_bclr x y
  · exact opResult_bext x y
  · exact opResult_binv x y
  · exact opResult_bset x y
  · exact opResult_pack x y
  · exact opResult_packh x y
  · exact opResult_packw x y
  · exact opResult_sh1add x y
  · exact opResult_sh2add x y
  · exact opResult_sh3add x y

/-! ## The Branches -/

/-- The flag of a comparison is its result. -/
lemma opFlag_cmp {op a b : ℕ} (h : op ∈ aluOps) (hc : op ∈ cmpOps) :
    opFlag op a b = aluResult 64 op a b := by
  rw [(opResult_of_alu h).2, ite_eq_left_of_eq_true _ _ (eq_true hc)]

/-- The flag of a branch's comparison is 0 or 1, and ZisK takes the branch when it is 1, or 0 for
the negated branches: when RISC-V does. -/
lemma branch_flag (op : BOp) (x y : BitVec 64) :
    opFlag op.zop.1 x.toNat y.toNat ≤ 1 ∧
      ((decide (opFlag op.zop.1 x.toNat y.toNat = 1)) != op.zop.2) = btaken op.sail x y := by
  cases op <;> simp only [BOp.zop, BOp.sail, btaken] <;>
  first
  | simp only [opFlag_cmp (op := OP_EQ) (by decide) (by decide)]
  | simp only [opFlag_cmp (op := OP_LT) (by decide) (by decide)]
  | simp only [opFlag_cmp (op := OP_LTU) (by decide) (by decide)]
  -- the comparisons, as ZisK and the model make them
  all_goals
    simp only [aluResult, show OP_EQ ≠ OP_MINU by decide, show OP_EQ ≠ OP_MIN by decide,
      show OP_EQ ≠ OP_MAXU by decide, show OP_EQ ≠ OP_MAX by decide,
      show OP_EQ ≠ OP_LTU by decide, show OP_EQ ≠ OP_LT by decide, show OP_EQ ≠ OP_GT by decide,
      show OP_LT ≠ OP_MINU by decide, show OP_LT ≠ OP_MIN by decide,
      show OP_LT ≠ OP_MAXU by decide, show OP_LT ≠ OP_MAX by decide,
      show OP_LT ≠ OP_LTU by decide, show OP_LTU ≠ OP_MINU by decide,
      show OP_LTU ≠ OP_MIN by decide, show OP_LTU ≠ OP_MAXU by decide,
      show OP_LTU ≠ OP_MAX by decide, ↓reduceIte, toSignedW_eq_toInt, zopz0zI_s, zopz0zKzJ_s,
      zopz0zI_u, zopz0zKzJ_u, BitVec.toNatInt]
    split_ifs <;> simp_all [BitVec.toNat_inj]

/-! ## The Operations of `jalr` -/

/-- `AND` never sets its flag. -/
lemma opFlag_and (a b : ℕ) : opFlag OP_AND a b = 0 := by
  unfold opFlag
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- `AND`, by its number, never sets its flag. -/
lemma opFlag_14 (a b : ℕ) : opFlag 14 a b = 0 := opFlag_and a b

/-- ZisK's `AND` with `JALR_MASK` clears bit 0. -/
lemma opResult_and_mask (x : BitVec 64) : opResult OP_AND JALR_MASK x.toNat = x.toNat / 2 * 2 := by
  have := opResult_rtype .AND (BitVec.ofNat 64 JALR_MASK) x
  simp only [ofRop, ROp.zop] at this
  rw [show JALR_MASK = (BitVec.ofNat 64 JALR_MASK).toNat from rfl, this, ← update_zero_toNat]
  congr 1
  simp only [SailRV64.rtype, JALR_MASK, Sail.BitVec.update, Sail.BitVec.updateSubrange']
  bv_decide

/-- ZisK's `ADD` of an offset, as a 64-bit immediate: the sum modulo `2⁶⁴`. -/
lemma opResult_add_u64 (x : BitVec 64) (d : ℤ) :
    opResult OP_ADD (u64 d) x.toNat = u64 (x.toNat + d) := by
  have := opResult_rtype .ADD (BitVec.ofNat 64 (u64 d)) x
  simp only [ofRop, ROp.zop] at this
  rw [show u64 d = (BitVec.ofNat 64 (u64 d)).toNat by
    simp only [BitVec.toNat_ofNat]; unfold u64; omega, this]
  simp only [SailRV64.rtype, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold u64
  omega

end Zisk.RiscV
