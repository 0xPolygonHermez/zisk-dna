import Zisk.RiscV.Alu.Unary
import Zisk.RiscV.Sail.ExecImm
import Zisk.RiscV.Sail.Access

/-!
# ZisK's Operations and RISC-V's, on Immediates and One Register

The value ZisK computes for the transpilation of an operation with an immediate, a shift by an
immediate, an operation on one register, `lui` or `auipc`, and the value RISC-V computes for it,
are the same (`opResult_sailIFun`, `opResult_sailShFun`, `opResult_sailUFun`, `utype_lui_toNat`,
`utype_auipc_toNat`).

ZisK's transpiler gives an operation with an immediate the operation of its register form, with the
immediate, sign-extended to 64 bits, as operand `b` (`u64_immI`). So it reuses the proofs for the
register operations (`opResult_rtype`, …): RISC-V's value of the immediate form is the value of the
register form on the immediate. For the shifts, the two forms read their shift amount differently,
the register form from the low bits of `rs2` and the immediate form from the word, but both only
through its value as a number (`shamt_setWidth`, …).
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail

namespace Zisk.RiscV

/-! ## The Operations with an Immediate -/

/-- The I-type immediate as ZisK's 64-bit operand: the word's immediate, sign-extended to 64
bits. -/
lemma u64_immI (w : BitVec 32) :
    u64 (immI w.toNat) = (sign_extend (m := 64) (w.extractLsb 31 20)).toNat := by
  have he : (sign_extend (m := 64) (w.extractLsb 31 20)).toInt = (w.extractLsb 31 20).toInt := by
    simp only [sign_extend, Sail.BitVec.signExtend]
    exact BitVec.toInt_signExtend_of_le (by decide)
  have h := toInt_emod (sign_extend (m := 64) (w.extractLsb 31 20))
  rw [he, sailImmI_toInt] at h
  unfold u64
  omega

/-- **ZisK's operations with an immediate are RISC-V's.** On a 64-bit value, the operation ZisK's
transpiler gives an operation with an immediate, on the immediate, computes what riscv-lean says
RISC-V computes. -/
theorem opResult_sailIFun (op : IOp) (w : BitVec 32) (x : BitVec 64) :
    opResult op.zop x.toNat (u64 (immI w.toNat)) = (sailIFun op (w.extractLsb 31 20) x).toNat := by
  rw [u64_immI]
  cases op
  · rw [show IOp.zop .addi = (ofRop .ADD).zop from rfl, opResult_rtype]; rfl
  · rw [show IOp.zop .slti = (ofRop .SLT).zop from rfl, opResult_rtype]
    simp only [SailRV64.rtype, SailRV64.itype, sailIFun]
  · rw [show IOp.zop .sltiu = (ofRop .SLTU).zop from rfl, opResult_rtype]
    simp only [SailRV64.rtype, SailRV64.itype, sailIFun]
  · rw [show IOp.zop .xori = (ofRop .XOR).zop from rfl, opResult_rtype]; rfl
  · rw [show IOp.zop .ori = (ofRop .OR).zop from rfl, opResult_rtype]; rfl
  · rw [show IOp.zop .andi = (ofRop .AND).zop from rfl, opResult_rtype]; rfl
  · rw [show IOp.zop .addiw = OP_ADD_W from rfl, opResult_addw]
    congr 1
    show sign_extend (m := 64) (Sail.BitVec.extractLsb x 31 0 +
        Sail.BitVec.extractLsb (sign_extend (m := 64) (w.extractLsb 31 20)) 31 0) =
      sign_extend (m := 64)
        (Sail.BitVec.extractLsb (x + sign_extend (m := 64) (w.extractLsb 31 20)) 31 0)
    simp only [Sail.BitVec.extractLsb, sign_extend, Sail.BitVec.signExtend]
    bv_decide

/-! ## The Shifts by an Immediate -/

/-- The shift amount as ZisK's 64-bit operand: the word's 6 bits, zero-extended. -/
lemma u64_shamt (w : BitVec 32) :
    u64 (shamt w.toNat) = (BitVec.setWidth 64 (w.extractLsb 25 20)).toNat := by
  rw [BitVec.toNat_setWidth, extractLsb_toNat]
  unfold u64 shamt
  have := bits_lt w.toNat 20 6
  simp only [Nat.reduceSub, Nat.reduceAdd]
  omega

/-- The amount of a 64-bit register shift by a 6-bit value is the value. -/
lemma shamt_setWidth (sh : BitVec 6) :
    (Sail.BitVec.extractLsb (BitVec.setWidth 64 sh) (LeanRV64D.Functions.log2_xlen -i 1) 0).toNat =
      sh.toNat := by
  rw [shamt_toNat, BitVec.toNat_setWidth]; have := sh.isLt; omega

/-- The low 6 bits of a 6-bit value, zero-extended, are the value. -/
lemma low6_setWidth (sh : BitVec 6) :
    (Sail.BitVec.extractLsb (BitVec.setWidth 64 sh) 5 0).toNat = sh.toNat := by
  rw [sail_extract_toNat, BitVec.toNat_setWidth]; have := sh.isLt; omega

/-- The amount of a 64-bit shift by an immediate is the immediate. -/
lemma shamt_self (sh : BitVec 6) :
    (Sail.BitVec.extractLsb sh (LeanRV64D.Functions.log2_xlen -i 1) 0).toNat = sh.toNat := by
  rw [sail_extract_toNat]; have := sh.isLt; simp [LeanRV64D.Functions.log2_xlen]; omega

/-- The amount of a 32-bit register shift by the word's 6-bit shift amount is its low 5 bits:
the amount of the 32-bit shift by an immediate. -/
lemma shamt5_setWidth (w : BitVec 32) :
    (Sail.BitVec.extractLsb (BitVec.setWidth 32 (BitVec.setWidth 64 (w.extractLsb 25 20))) 4
      0).toNat = (w.extractLsb 24 20).toNat := by
  rw [sail_extract_toNat, BitVec.toNat_setWidth, BitVec.toNat_setWidth, extractLsb_toNat,
    extractLsb_toNat]
  have := bits_lt w.toNat 20 6
  unfold bits at *
  simp only [Nat.reduceSub, Nat.reduceAdd] at *
  omega

/-- The low 5 bits of the word's 6-bit shift amount are its 5-bit one. -/
lemma low5_setWidth (w : BitVec 32) :
    (Sail.BitVec.extractLsb (BitVec.setWidth 64 (w.extractLsb 25 20)) 4 0).toNat =
      (w.extractLsb 24 20).toNat := by
  rw [sail_extract_toNat, BitVec.toNat_setWidth, extractLsb_toNat, extractLsb_toNat]
  have := bits_lt w.toNat 20 6
  unfold bits at *
  simp only [Nat.reduceSub, Nat.reduceAdd] at *
  omega

set_option maxHeartbeats 1000000 in
/-- **ZisK's shifts by an immediate are RISC-V's.** On a 64-bit value, the operation ZisK's
transpiler gives a shift by an immediate, or a bit operation that takes the same immediate, on the
word's shift amount, computes what riscv-lean says RISC-V computes. -/
theorem opResult_sailShFun (op : ShOp) (w : BitVec 32) (x : BitVec 64) :
    opResult op.zop x.toNat (u64 (shamt w.toNat)) = (sailShFun op w x).toNat := by
  rw [u64_shamt]
  cases op
  case slliUw =>
    rw [(opResult_of_ext (by decide)).1]
    simp (config := {decide := true}) only [extResult, ↓reduceIte]
    simp only [sailShFun, SailRV64.zba_slliuw, Sail.shift_bits_left, BitVec.shiftLeft_eq',
      BitVec.toNat_shiftLeft, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNat_setWidth, low32,
      Nat.shiftLeft_eq]
    have := (w.extractLsb 25 20).isLt
    rw [Nat.mod_eq_of_lt (a := (w.extractLsb 25 20).toNat) (by omega),
      Nat.mod_eq_of_lt (a := (w.extractLsb 25 20).toNat) (by omega),
      Nat.mod_eq_of_lt (a := x.toNat % 2 ^ 32) (by omega)]
  all_goals
    simp only [ShOp.zop, sailShFun]
    first
    | rw [show OP_SLL = (ofRop .SLL).zop from rfl, opResult_rtype]
    | rw [show OP_SRL = (ofRop .SRL).zop from rfl, opResult_rtype]
    | rw [show OP_SRA = (ofRop .SRA).zop from rfl, opResult_rtype]
    | rw [opResult_sllw] | rw [opResult_srlw] | rw [opResult_sraw]
    | rw [opResult_ror] | rw [opResult_rorw]
    | rw [opResult_bclr] | rw [opResult_bext] | rw [opResult_binv] | rw [opResult_bset]
    simp only [SailRV64.rtype, SailRV64.shiftiop, SailRV64.rtypew, SailRV64.shiftiwop,
      SailRV64.zbb_rtype, SailRV64.zbb_rori, SailRV64.zbb_rtypew, SailRV64.zbb_roriw,
      SailRV64.zbs_rtype, SailRV64.zbs_iop, Sail.shift_bits_left, Sail.shift_bits_right,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', shift_bits_right_arith, rotate_bits_right,
      BitVec.toNatInt, shamt_setWidth, low6_setWidth, shamt_self, shamt5_setWidth,
      low5_setWidth, extractLsb_31_0]

/-! ## The Operations on One Register -/

/-- **ZisK's operations on one register are RISC-V's.** On a 64-bit value, the operation ZisK's
transpiler gives an operation on one register but `zext.h` (an `AND`, `opResult_zextH`), on 0 and
the value, computes what riscv-lean says RISC-V computes. -/
theorem opResult_sailUFun (op : UOp) (hop : op ≠ .zextH) (x : BitVec 64) :
    opResult op.zop 0 x.toNat = (sailUFun op x).toNat := by
  cases op
  · exact opResult_clz x
  · exact opResult_clzw x
  · exact opResult_ctz x
  · exact opResult_ctzw x
  · exact opResult_cpop x
  · exact opResult_cpopw x
  · exact opResult_orcB x
  · exact opResult_rev8 x
  · exact opResult_brev8 x
  · exact opResult_sextB x
  · exact opResult_sextH x
  · exact absurd rfl hop

/-! ## `lui` and `auipc` -/

/-- The model's U-type immediate, shifted up 12 bits and sign-extended, as a signed integer, is our
decoder's. -/
lemma sailImmU_toInt (w : BitVec 32) :
    (sign_extend (m := 64) (w.extractLsb 31 12 ++ (0x0 : BitVec 12))).toInt = immU w.toNat := by
  have he : (sign_extend (m := 64) (w.extractLsb 31 12 ++ (0x0 : BitVec 12))).toInt =
      (w.extractLsb 31 12 ++ (0x0 : BitVec 12)).toInt := by
    simp only [sign_extend, Sail.BitVec.signExtend]
    exact BitVec.toInt_signExtend_of_le (by decide)
  rw [he, BitVec.toInt_eq_toNat_cond, append_toNat, extractLsb_toNat]
  simp only [Nat.reduceSub, Nat.reduceAdd]
  unfold immU sext
  have := bits_lt w.toNat 12 20
  split_ifs <;> push_cast <;> omega

/-- **`lui`: ZisK's value is RISC-V's.** RISC-V's value of `lui` is ZisK's immediate. -/
lemma utype_lui_toNat (w : BitVec 32) (pc : BitVec 64) :
    (SailRV64.utype (w.extractLsb 31 12) pc .LUI).toNat = u64 (immU w.toNat) := by
  simp only [SailRV64.utype]
  have h := toInt_emod (sign_extend (m := 64) (w.extractLsb 31 12 ++ (0x0 : BitVec 12)))
  rw [sailImmU_toInt] at h
  unfold u64
  omega

/-- **`auipc`: ZisK's value is RISC-V's.** RISC-V's value of `auipc` is ZisK's immediate, the
pc plus the offset modulo `2⁶⁴`. -/
lemma utype_auipc_toNat (w : BitVec 32) (pc : BitVec 64) :
    (SailRV64.utype (w.extractLsb 31 12) pc .AUIPC).toNat = u64 (pc.toNat + immU w.toNat) := by
  simp only [SailRV64.utype, BitVec.add_eq, BitVec.toNat_add]
  have h1 := toInt_emod (sign_extend (m := 64) (w.extractLsb 31 12 ++ (0x0 : BitVec 12)))
  rw [sailImmU_toInt] at h1
  unfold u64
  omega

end Zisk.RiscV
