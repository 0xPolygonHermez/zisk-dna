import Zisk.RiscV.Sail.ExecImm
import Zisk.RiscV.Sail.Decode

/-!
# The Model's Decoder on the Other Simple Instructions

What Sail's RISC-V decoder returns on the words of the operations with an immediate, the shifts
by an immediate and the bit operations that take the same immediate, the operations on one
register, `lui`, `auipc` and the fences, walked with the tactics of `Decode.lean`.

Each kind is read by our decoder from a few fields of the word (`decode_eq_imm`, …), and a word
with those fields is one the model decodes to the kind's instruction (`sail_decode_itype`, …).
Two clauses need more than a walk:

* the prefetches of Zicbop come first, and their guard holds on some words of `ori` to `x0`; they
  are off, so the clause decodes nothing (`skip_zicbop`);
* `lui` and `auipc` are the last branch of a clause whose first two, `pause` and `lpad`, ask for
  extensions that are off; and `fence.tso`, on its one word, is the first branch of `fence`'s.
-/
namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Operations with an Immediate -/

/-- The opcode of an operation with an immediate: `OP-IMM`, or `OP-IMM-32` for `addiw`. -/
def IOp.opcodeBits : IOp → BitVec 7
  | .addiw => 0x1B | _ => 0x13

/-- `funct3` of an operation with an immediate. -/
def IOp.funct3Bits : IOp → BitVec 3
  | .addi => 0 | .slti => 2 | .sltiu => 3 | .xori => 4 | .ori => 6 | .andi => 7 | .addiw => 0

set_option maxRecDepth 1000000 in
/-- A word with the opcode and `funct3` of an operation with an immediate decodes to it, on the
word's immediate and registers. -/
lemma sail_decode_itype (s : RvState) (w : BitVec 32) (op : IOp)
    (hop : w.extractLsb 6 0 = op.opcodeBits) (hf3 : w.extractLsb 14 12 = op.funct3Bits) :
    interpret fi pick (encdec_backwards w) s = .ok (sailIInst op w) s := by
  cases op <;> simp only [IOp.opcodeBits, IOp.funct3Bits] at hop hf3 <;> sail_decode

/-- A word our decoder reads as an operation with an immediate has its opcode and `funct3`. -/
lemma decode_eq_imm {w : ℕ} {op : IOp} (h : decode w = some (.i op)) :
    opcode w = op.opcodeBits.toNat ∧ funct3 w = op.funct3Bits.toNat := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [IOp.opcodeBits, IOp.funct3Bits]

/-- **The model's decoder on the operations with an immediate.** A word our decoder reads as one
of them is one the model decodes to it, on the word's immediate and registers. -/
theorem sail_decode_imm (op : IOp) (w : BitVec 32) (h : decode w.toNat = some (.i op))
    (s : RvState) : interpret fi pick (ext_decode w) s = .ok (sailIInst op w) s := by
  obtain ⟨h1, h2⟩ := decode_eq_imm h
  exact sail_decode_itype s w op (by rw [field_eq h1]; simp)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)

/-! ## The Shifts by an Immediate -/

/-- The opcode of a shift by an immediate: `OP-IMM`, or `OP-IMM-32` for the 32-bit shifts and
`slli.uw`. -/
def ShOp.opcodeBits : ShOp → BitVec 7
  | .slliw | .srliw | .sraiw | .roriw | .slliUw => 0x1B | _ => 0x13

/-- `funct3` of a shift by an immediate: 1 to the left, 5 to the right. -/
def ShOp.funct3Bits : ShOp → BitVec 3
  | .slli | .slliw | .bclri | .binvi | .bseti | .slliUw => 1 | _ => 5

/-- The top 6 bits of a shift by an immediate, above its shift amount. -/
def ShOp.funct6Bits : ShOp → BitVec 6
  | .slli | .srli | .slliw | .srliw => 0 | .srai | .sraiw => 16 | .rori | .roriw => 24
  | .bclri | .bexti => 18 | .binvi => 26 | .bseti => 10 | .slliUw => 2

/-- The 32-bit shifts, whose shift amount has 5 bits: the sixth, bit 25, is 0. -/
def ShOp.narrow : ShOp → Bool
  | .slliw | .srliw | .sraiw | .roriw => true | _ => false

set_option maxRecDepth 1000000 in
/-- A word with the fields of a shift by an immediate decodes to it, on the word's shift amount and
registers, with B on. -/
lemma sail_decode_shiftop (s : RvState) (w : BitVec 32) (op : ShOp)
    (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = op.opcodeBits) (hf3 : w.extractLsb 14 12 = op.funct3Bits)
    (hf6 : w.extractLsb 31 26 = op.funct6Bits) (h25 : op.narrow → w.extractLsb 25 25 = 0#1) :
    interpret fi pick (encdec_backwards w) s = .ok (sailShInst op w) s := by
  cases op <;> simp only [ShOp.opcodeBits, ShOp.funct3Bits, ShOp.funct6Bits, ShOp.narrow,
    forall_const] at hop hf3 hf6 h25 <;> sail_decode

/-- `funct6` is the top 6 bits of `funct7`. -/
lemma funct6_eq (w : ℕ) : funct6 w = funct7 w / 2 := by
  unfold funct6 funct7 bits; omega

/-- Bit 25 is the low bit of `funct7`. -/
lemma bit25_eq (w : ℕ) : bits w 25 1 = funct7 w % 2 := by
  unfold funct7 bits; omega

/-- A word our decoder reads as a shift by an immediate has its fields. -/
lemma decode_eq_shift {w : ℕ} {op : ShOp} (h : decode w = some (.shift op)) :
    opcode w = op.opcodeBits.toNat ∧ funct3 w = op.funct3Bits.toNat ∧
      funct6 w = op.funct6Bits.toNat ∧ (op.narrow → bits w 25 1 = 0) := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [ShOp.opcodeBits, ShOp.funct3Bits, ShOp.funct6Bits,
    ShOp.narrow, funct6_eq, bit25_eq]

/-- **The model's decoder on the shifts by an immediate.** A word our decoder reads as one of
them, or as a bit operation that takes the same immediate, is one the model decodes to it, on the
word's shift amount and registers, with B on. -/
theorem sail_decode_shift (op : ShOp) (w : BitVec 32) (h : decode w.toNat = some (.shift op))
    (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s = .ok (sailShInst op w) s := by
  obtain ⟨h1, h2, h3, h4⟩ := decode_eq_shift h
  exact sail_decode_shiftop s w op hB (by rw [field_eq h1]; simp)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)
    (by rw [field_eq (hi := 31) (lo := 26) h3]; simp)
    (fun hn => by rw [field_eq (hi := 25) (lo := 25) (h4 hn)])

/-! ## The Operations on One Register -/

/-- The opcode of an operation on one register: `OP-IMM`, `OP-IMM-32` for the 32-bit counts,
and `OP-32` for `zext.h`. -/
def UOp.opcodeBits : UOp → BitVec 7
  | .clzw | .ctzw | .cpopw => 0x1B | .zextH => 0x3B | _ => 0x13

/-- `funct3` of an operation on one register. -/
def UOp.funct3Bits : UOp → BitVec 3
  | .rev8 | .brev8 | .orcB => 5 | .zextH => 4 | _ => 1

/-- The top 12 bits of an operation on one register, where an operation with an immediate has
its immediate. -/
def UOp.immBits : UOp → BitVec 12
  | .clz | .clzw => 0x600 | .ctz | .ctzw => 0x601 | .cpop | .cpopw => 0x602
  | .sextB => 0x604 | .sextH => 0x605 | .rev8 => 0x6B8 | .brev8 => 0x687 | .orcB => 0x287
  | .zextH => 0x080

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
/-- A word with the fields of an operation on one register decodes to it, on the word's registers,
with B on. -/
lemma sail_decode_unaryop (s : RvState) (w : BitVec 32) (op : UOp)
    (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = op.opcodeBits) (hf3 : w.extractLsb 14 12 = op.funct3Bits)
    (himm : w.extractLsb 31 20 = op.immBits) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailUInst op (.Regidx (w.extractLsb 19 15)) (.Regidx (w.extractLsb 11 7))) s := by
  cases op <;> simp only [UOp.opcodeBits, UOp.funct3Bits, UOp.immBits] at hop hf3 himm <;>
    sail_decode

/-- A word our decoder reads as an operation on one register has its fields. -/
lemma decode_eq_unary {w : ℕ} {op : UOp} (h : decode w = some (.unary op)) :
    opcode w = op.opcodeBits.toNat ∧ funct3 w = op.funct3Bits.toNat ∧
      bits w 20 12 = op.immBits.toNat := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [UOp.opcodeBits, UOp.funct3Bits, UOp.immBits]

/-- **The model's decoder on the operations on one register.** A word our decoder reads as one of
them is one the model decodes to it, on the word's registers, with B on. -/
theorem sail_decode_unary (op : UOp) (w : BitVec 32) (h : decode w.toNat = some (.unary op))
    (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s =
      .ok (sailUInst op (.Regidx (w.extractLsb 19 15)) (.Regidx (w.extractLsb 11 7))) s := by
  obtain ⟨h1, h2, h3⟩ := decode_eq_unary h
  exact sail_decode_unaryop s w op hB (by rw [field_eq h1]; simp)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)
    (by rw [field_eq (hi := 31) (lo := 20) h3]; simp)

/-! ## `lui` and `auipc` -/

set_option maxRecDepth 1000000 in
/-- A word with the opcode of `lui` or `auipc` decodes to it, on the word's immediate and `rd`:
the clause before, of `pause` and `lpad`, whose extensions are off, ends in theirs. -/
lemma sail_decode_utype (s : RvState) (w : BitVec 32) (op : uop)
    (hop : w.extractLsb 6 0 = encdec_uop_forwards op) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_U
        (.UTYPE (w.extractLsb 31 12, .Regidx (w.extractLsb 11 7), op))) s := by
  cases op <;> simp only [encdec_uop_forwards] at hop <;>
  · delta encdec_backwards
    sail_walk
    refine (interpret_bind_of_ok _ _ _ (some _) ?_).trans rfl
    -- `pause` and `lpad` are off
    refine (interpret_bind_of_ok _ _ _ false (by rw [currentlyEnabled_zihintpause]; rfl)).trans ?_
    refine interpret_ite_neg _ _ _ _ _ (by simp) ?_
    refine (interpret_bind_of_ok _ _ _ false (by rw [currentlyEnabled_zicfilp]; rfl)).trans ?_
    refine interpret_ite_neg _ _ _ _ _ (by simp) ?_
    -- the clause of `lui` and `auipc`
    refine interpret_ite_pos _ _ _ _ _ (by take_guard) ?_
    body_prep
    body_run

/-- A word our decoder reads as `lui` has its opcode. -/
lemma decode_eq_lui {w : ℕ} (h : decode w = some .lui) : opcode w = 55 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- A word our decoder reads as `auipc` has its opcode. -/
lemma decode_eq_auipc {w : ℕ} (h : decode w = some .auipc) : opcode w = 23 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- **The model's decoder on `lui`.** A word our decoder reads as `lui` is one the model decodes
to it, on the word's immediate and `rd`. -/
theorem sail_decode_lui (w : BitVec 32) (h : decode w.toNat = some .lui) (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_U (.UTYPE (w.extractLsb 31 12, .Regidx (w.extractLsb 11 7),
        .LUI))) s :=
  sail_decode_utype s w .LUI (field_eq (decode_eq_lui h))

/-- **The model's decoder on `auipc`.** A word our decoder reads as `auipc` is one the model
decodes to it, on the word's immediate and `rd`. -/
theorem sail_decode_auipc (w : BitVec 32) (h : decode w.toNat = some .auipc) (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_U (.UTYPE (w.extractLsb 31 12, .Regidx (w.extractLsb 11 7),
        .AUIPC))) s :=
  sail_decode_utype s w .AUIPC (field_eq (decode_eq_auipc h))

/-! ## The Fences -/

set_option maxRecDepth 1000000 in
/-- The word of `fence.tso` decodes to it. -/
lemma sail_decode_fence_tso (s : RvState) (w : BitVec 32) (hw : w = 0x8330000F#32) :
    interpret fi pick (encdec_backwards w) s = .ok (.Make_instruction_F (.FENCE_TSO ())) s := by
  subst hw
  delta encdec_backwards
  sail_walk
  refine (interpret_bind_of_ok _ _ _ (some _) ?_).trans rfl
  exact interpret_ite_pos _ _ _ _ _ (by decide) rfl

set_option maxRecDepth 1000000 in
/-- A word with the opcode `MISC-MEM` and `funct3` 0, but `fence.tso`'s, decodes to `fence`, on
the word's fields. -/
lemma sail_decode_fence_fields (s : RvState) (w : BitVec 32) (hop : w.extractLsb 6 0 = 0x0F#7)
    (hf3 : w.extractLsb 14 12 = 0#3) (hw : w ≠ 0x8330000F#32) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_F (.FENCE (w.extractLsb 31 28, w.extractLsb 27 24,
        w.extractLsb 23 20, .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7)))) s := by
  delta encdec_backwards
  sail_walk
  refine (interpret_bind_of_ok _ _ _ (some _) ?_).trans rfl
  refine interpret_ite_neg _ _ _ _ _ (by simpa using hw) ?_
  refine interpret_ite_pos _ _ _ _ _ (by take_guard) ?_
  body_prep
  body_run

set_option maxRecDepth 1000000 in
/-- A word with the opcode `MISC-MEM` and `funct3` 1 decodes to `fence.i`, on the word's
fields. -/
lemma sail_decode_fencei (s : RvState) (w : BitVec 32) (hop : w.extractLsb 6 0 = 0x0F#7)
    (hf3 : w.extractLsb 14 12 = 1#3) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_F (.FENCEI (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7)))) s := by
  sail_decode

/-- A word our decoder reads as a fence has the opcode `MISC-MEM` and `funct3` 0 or 1. -/
lemma decode_eq_fence {w : ℕ} (h : decode w = some .fence) :
    opcode w = 15 ∧ (funct3 w = 0 ∨ funct3 w = 1) := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- **The model's decoder on the fences.** A word our decoder reads as a fence is one the model
decodes to `fence.i`, `fence.tso` or `fence`. -/
theorem sail_decode_fence (w : BitVec 32) (h : decode w.toNat = some .fence) (s : RvState) :
    interpret fi pick (ext_decode w) s = .ok (sailFenceInst w) s := by
  obtain ⟨h1, h2⟩ := decode_eq_fence h
  unfold sailFenceInst
  rcases h2 with h2 | h2
  · have hf3 := field_eq (hi := 14) (lo := 12) h2
    rw [ite_eq_right (by rw [hf3]; decide)]
    by_cases hw : w = 0x8330000F#32
    · rw [ite_eq_left hw]
      exact sail_decode_fence_tso s w hw
    · rw [ite_eq_right hw]
      exact sail_decode_fence_fields s w (field_eq h1) hf3 hw
  · have hf3 := field_eq (hi := 14) (lo := 12) h2
    rw [ite_eq_left hf3]
    exact sail_decode_fencei s w (field_eq h1) hf3

end Zisk.RiscV
