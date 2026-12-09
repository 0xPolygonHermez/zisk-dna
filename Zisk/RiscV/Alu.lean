import Zisk.RiscV.SailDecode
import Zisk.RiscV.SailExec
import Zisk.RiscV.Transpile
import Zisk.ISA.Operations

/-!
# ZisK's Operations and RISC-V's

The value a ZisK operation computes (`opResult`, on natural numbers below `2⁶⁴`) and the value
RISC-V computes for the instruction it is the transpilation of (riscv-lean's `SailRV64.rtype`, on
64-bit vectors) are the same (`opResult_rtype`). This is where the transpiler's choice of operation
is checked against RISC-V, operation by operation. So far: the base register operations.
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail

namespace Zisk.RiscV

/-- The shift amount of a 64-bit shift: the low 6 bits of `rs2`. -/
lemma shamt_toNat (y : BitVec 64) :
    (Sail.BitVec.extractLsb y (LeanRV64D.Functions.log2_xlen -i 1) 0).toNat = y.toNat % 64 := by
  simp [Sail.BitVec.extractLsb, LeanRV64D.Functions.log2_xlen, BitVec.extractLsb,
    BitVec.extractLsb']

/-- ZisK's arithmetic shift right of a 64-bit value is RISC-V's: shifting in copies of the sign bit
is complementing, shifting, and complementing again. -/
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

/-- **ZisK's operations are RISC-V's.** On 64-bit values, the operation ZisK's transpiler gives a
base register operation computes what riscv-lean says RISC-V computes. -/
theorem opResult_rtype (r : rop) (x y : BitVec 64) :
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

end Zisk.RiscV
