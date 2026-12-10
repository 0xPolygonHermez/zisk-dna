import Zisk.RiscV.Sail.Exec
import Zisk.RiscV.Sail.Decode

/-!
# The Model's Decoder on the Register Operations

What Sail's RISC-V decoder returns on the words of the register operations ZisK translates, the
opcodes `OP` and `OP-32`, walked with the tactics of `Decode.lean`.

The base operations are one clause of the decoder (`RTYPE`), so one lemma decodes them all
(`sail_decode_rtype`). M's and those of Zba, Zbb, Zbs and Zbkb are a clause each, so a lemma each.
These extensions are on when `misa` says so (M, B), so their lemmas take its bits as hypotheses; a
state that is `Ready` has them. One clause before `pack`'s, RV32's `zext.h`, matches some of its
words (`pack` from `x0`); on RV64 it decodes nothing (`skip_rv32`).

`sail_decode_reg` gathers them all: a word our decoder reads as a register operation is one the
model decodes to `sailRInst`.
-/
namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Base Operations -/

/-- `funct3` of each register operation of the base instructions. -/
def rtypeFunct3 : rop → BitVec 3
  | .ADD => 0 | .SUB => 0 | .SLL => 1 | .SLT => 2 | .SLTU => 3
  | .XOR => 4 | .SRL => 5 | .SRA => 5 | .OR => 6 | .AND => 7

/-- `funct7` of each register operation of the base instructions. -/
def rtypeFunct7 : rop → BitVec 7
  | .SUB => 0x20 | .SRA => 0x20 | _ => 0

set_option maxRecDepth 1000000 in
/-- A word with opcode `OP` and the function fields of the register operation `op` decodes to it,
on the word's registers. -/
lemma sail_decode_rtype (s : RvState) (w : BitVec 32) (op : rop)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = rtypeFunct3 op)
    (hf7 : w.extractLsb 31 25 = rtypeFunct7 op) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_R (.RTYPE (.Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7), op))) s := by
  cases op <;> simp only [rtypeFunct3, rtypeFunct7] at hf3 hf7 <;>
  · delta encdec_backwards
    -- the clauses before the operation's
    repeat (first | skip_guard | skip_cascade | skip_ntl)
    -- its own: the guard holds, and the registers are the word's
    refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
    rotate_left
    · simp [Sail.BitVec.extractLsb, encdec_reg_backwards_matches_eq, hop, hf3, hf7]
    · repeat refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      rfl
    · rfl

/-! ## The Operations of M and B -/

set_option maxRecDepth 1000000 in
/-- A word with the fields of `mul` decodes to it. -/
lemma sail_decode_mul (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 0#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .mul (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `mulh` decodes to it. -/
lemma sail_decode_mulh (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .mulh (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `mulhsu` decodes to it. -/
lemma sail_decode_mulhsu (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 2#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .mulhsu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `mulhu` decodes to it. -/
lemma sail_decode_mulhu (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 3#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .mulhu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `div` decodes to it. -/
lemma sail_decode_div (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .div (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 0#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `divu` decodes to it. -/
lemma sail_decode_divu (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .divu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 1#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `rem` decodes to it. -/
lemma sail_decode_rem (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 6#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .rem (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 0#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `remu` decodes to it. -/
lemma sail_decode_remu (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 7#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .remu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 1#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `andn` decodes to it. -/
lemma sail_decode_andn (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 7#3)
    (hf7 : w.extractLsb 31 25 = 32#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .andn (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `orn` decodes to it. -/
lemma sail_decode_orn (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 6#3)
    (hf7 : w.extractLsb 31 25 = 32#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .orn (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `xnor` decodes to it. -/
lemma sail_decode_xnor (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 32#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .xnor (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `max` decodes to it. -/
lemma sail_decode_max (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 6#3)
    (hf7 : w.extractLsb 31 25 = 5#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .max (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `maxu` decodes to it. -/
lemma sail_decode_maxu (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 7#3)
    (hf7 : w.extractLsb 31 25 = 5#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .maxu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `min` decodes to it. -/
lemma sail_decode_min (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 5#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .min (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `minu` decodes to it. -/
lemma sail_decode_minu (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 5#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .minu (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `rol` decodes to it. -/
lemma sail_decode_rol (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 48#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .rol (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `ror` decodes to it. -/
lemma sail_decode_ror (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 48#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .ror (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `bclr` decodes to it. -/
lemma sail_decode_bclr (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 36#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .bclr (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbs _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `bext` decodes to it. -/
lemma sail_decode_bext (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 36#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .bext (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbs _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `binv` decodes to it. -/
lemma sail_decode_binv (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 52#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .binv (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbs _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `bset` decodes to it. -/
lemma sail_decode_bset (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 20#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .bset (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbs _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `sh1add` decodes to it. -/
lemma sail_decode_sh1add (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 2#3)
    (hf7 : w.extractLsb 31 25 = 16#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .sh1add (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 14 13 w = 1#2 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zba _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `sh2add` decodes to it. -/
lemma sail_decode_sh2add (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 16#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .sh2add (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 14 13 w = 2#2 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zba _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `sh3add` decodes to it. -/
lemma sail_decode_sh3add (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 6#3)
    (hf7 : w.extractLsb 31 25 = 16#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .sh3add (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 14 13 w = 3#2 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zba _ hB)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `pack` decodes to it. -/
lemma sail_decode_pack (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 4#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .pack (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbkb _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `packh` decodes to it. -/
lemma sail_decode_packh (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x33#7) (hf3 : w.extractLsb 14 12 = 7#3)
    (hf7 : w.extractLsb 31 25 = 4#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .packh (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbkb _)).trans ?_
    rfl
  · rfl


/-! ## The 32-Bit Instructions -/

set_option maxRecDepth 1000000 in
/-- A word with the fields of `addw` decodes to it. -/
lemma sail_decode_addw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 0#3)
    (hf7 : w.extractLsb 31 25 = 0#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .addw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `subw` decodes to it. -/
lemma sail_decode_subw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 0#3)
    (hf7 : w.extractLsb 31 25 = 32#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .subw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `sllw` decodes to it. -/
lemma sail_decode_sllw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 0#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .sllw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `srlw` decodes to it. -/
lemma sail_decode_srlw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 0#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .srlw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `sraw` decodes to it. -/
lemma sail_decode_sraw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 32#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .sraw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `mulw` decodes to it. -/
lemma sail_decode_mulw (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 0#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .mulw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ true ?_).trans ?_
    · exact (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans rfl
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `divw` decodes to it. -/
lemma sail_decode_divw (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .divw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 0#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `divuw` decodes to it. -/
lemma sail_decode_divuw (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .divuw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 1#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `remw` decodes to it. -/
lemma sail_decode_remw (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 6#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .remw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 0#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `remuw` decodes to it. -/
lemma sail_decode_remuw (s : RvState) (w : BitVec 32) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 7#3)
    (hf7 : w.extractLsb 31 25 = 1#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .remuw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  have hb : BitVec.extractLsb 12 12 w = 1#1 := by bv_decide
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_M _ hM)).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `rolw` decodes to it. -/
lemma sail_decode_rolw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 1#3)
    (hf7 : w.extractLsb 31 25 = 48#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .rolw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `rorw` decodes to it. -/
lemma sail_decode_rorw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 5#3)
    (hf7 : w.extractLsb 31 25 = 48#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .rorw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbb _ hB)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
    rfl
  · rfl

set_option maxRecDepth 1000000 in
/-- A word with the fields of `packw` decodes to it, unless its `rs2` is `x0` (then it is
`zext.h`). -/
lemma sail_decode_packw (s : RvState) (w : BitVec 32) (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = 4#3)
    (hf7 : w.extractLsb 31 25 = 4#7)
    (hrs2 : w.extractLsb 24 20 ≠ 0#5) :
    interpret fi pick (encdec_backwards w) s =
      .ok (sailRInst .packw (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (ce_Zbkb _)).trans ?_
    rfl
  · rfl

/-! ## Our Decoder and the Model's -/

/-- Our decoder reads `add` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_add {a b : ℕ} (h : decodeOp a b = some (ofRop .ADD)) :
    a = (rtypeFunct3 .ADD).toNat ∧ b = (rtypeFunct7 .ADD).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sub` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sub {a b : ℕ} (h : decodeOp a b = some (ofRop .SUB)) :
    a = (rtypeFunct3 .SUB).toNat ∧ b = (rtypeFunct7 .SUB).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sll` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sll {a b : ℕ} (h : decodeOp a b = some (ofRop .SLL)) :
    a = (rtypeFunct3 .SLL).toNat ∧ b = (rtypeFunct7 .SLL).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `slt` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_slt {a b : ℕ} (h : decodeOp a b = some (ofRop .SLT)) :
    a = (rtypeFunct3 .SLT).toNat ∧ b = (rtypeFunct7 .SLT).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sltu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sltu {a b : ℕ} (h : decodeOp a b = some (ofRop .SLTU)) :
    a = (rtypeFunct3 .SLTU).toNat ∧ b = (rtypeFunct7 .SLTU).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `xor` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_xor {a b : ℕ} (h : decodeOp a b = some (ofRop .XOR)) :
    a = (rtypeFunct3 .XOR).toNat ∧ b = (rtypeFunct7 .XOR).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `srl` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_srl {a b : ℕ} (h : decodeOp a b = some (ofRop .SRL)) :
    a = (rtypeFunct3 .SRL).toNat ∧ b = (rtypeFunct7 .SRL).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `sra` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sra {a b : ℕ} (h : decodeOp a b = some (ofRop .SRA)) :
    a = (rtypeFunct3 .SRA).toNat ∧ b = (rtypeFunct7 .SRA).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `or` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_or {a b : ℕ} (h : decodeOp a b = some (ofRop .OR)) :
    a = (rtypeFunct3 .OR).toNat ∧ b = (rtypeFunct7 .OR).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder reads `and` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_and {a b : ℕ} (h : decodeOp a b = some (ofRop .AND)) :
    a = (rtypeFunct3 .AND).toNat ∧ b = (rtypeFunct7 .AND).toNat := by
  unfold decodeOp at h
  split at h <;> simp_all [ofRop, rtypeFunct3, rtypeFunct7]

/-- Our decoder's base register operations have the model's `funct3` and `funct7`. -/
lemma decodeOp_eq_ofRop (r : rop) {a b : ℕ} (h : decodeOp a b = some (ofRop r)) :
    a = (rtypeFunct3 r).toNat ∧ b = (rtypeFunct7 r).toNat := by
  cases r
  exacts [decodeOp_eq_add h, decodeOp_eq_sub h, decodeOp_eq_sll h, decodeOp_eq_slt h,
    decodeOp_eq_sltu h, decodeOp_eq_xor h, decodeOp_eq_srl h, decodeOp_eq_sra h, decodeOp_eq_or h,
    decodeOp_eq_and h]

/-- No 32-bit register operation is a base one. -/
lemma decodeOp32_ne_ofRop (r : rop) (a b : ℕ) : decodeOp32 a b ≠ some (ofRop r) := by
  cases r <;> unfold decodeOp32 <;> split <;> simp [ofRop]

/-- A word our decoder reads as a base register operation has the opcode `OP` and the model's
`funct3` and `funct7` for it. -/
lemma decode_eq_rtype (r : rop) {w : ℕ} (h : decode w = some (.r (ofRop r))) :
    opcode w = 51 ∧ funct3 w = (rtypeFunct3 r).toNat ∧ funct7 w = (rtypeFunct7 r).toNat := by
  unfold decode at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    simp_all [decodeOp32_ne_ofRop]
  exact decodeOp_eq_ofRop r h

/-- A word our decoder reads as a base register operation is one the model decodes to it, on the
word's registers. -/
lemma sail_decode_rop (r : rop) (w : BitVec 32) (h : decode w.toNat = some (.r (ofRop r)))
    (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_R (.RTYPE (.Regidx (w.extractLsb 24 20), .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7), r))) s := by
  obtain ⟨h1, h2, h3⟩ := decode_eq_rtype r h
  exact sail_decode_rtype s w r (field_eq h1) (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)
    (by rw [field_eq (hi := 31) (lo := 25) h3]; simp)


/-- Our decoder reads `mul` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_mul {a b : ℕ} (h : decodeOp a b = some .mul) : a = 0 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `mulh` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_mulh {a b : ℕ} (h : decodeOp a b = some .mulh) : a = 1 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `mulhsu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_mulhsu {a b : ℕ} (h : decodeOp a b = some .mulhsu) : a = 2 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `mulhu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_mulhu {a b : ℕ} (h : decodeOp a b = some .mulhu) : a = 3 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `div` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_div {a b : ℕ} (h : decodeOp a b = some .div) : a = 4 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `divu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_divu {a b : ℕ} (h : decodeOp a b = some .divu) : a = 5 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `rem` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_rem {a b : ℕ} (h : decodeOp a b = some .rem) : a = 6 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `remu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_remu {a b : ℕ} (h : decodeOp a b = some .remu) : a = 7 ∧ b = 1 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `andn` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_andn {a b : ℕ} (h : decodeOp a b = some .andn) : a = 7 ∧ b = 32 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `orn` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_orn {a b : ℕ} (h : decodeOp a b = some .orn) : a = 6 ∧ b = 32 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `xnor` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_xnor {a b : ℕ} (h : decodeOp a b = some .xnor) : a = 4 ∧ b = 32 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `max` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_max {a b : ℕ} (h : decodeOp a b = some .max) : a = 6 ∧ b = 5 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `maxu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_maxu {a b : ℕ} (h : decodeOp a b = some .maxu) : a = 7 ∧ b = 5 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `min` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_min {a b : ℕ} (h : decodeOp a b = some .min) : a = 4 ∧ b = 5 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `minu` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_minu {a b : ℕ} (h : decodeOp a b = some .minu) : a = 5 ∧ b = 5 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `rol` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_rol {a b : ℕ} (h : decodeOp a b = some .rol) : a = 1 ∧ b = 48 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `ror` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_ror {a b : ℕ} (h : decodeOp a b = some .ror) : a = 5 ∧ b = 48 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `bclr` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_bclr {a b : ℕ} (h : decodeOp a b = some .bclr) : a = 1 ∧ b = 36 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `bext` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_bext {a b : ℕ} (h : decodeOp a b = some .bext) : a = 5 ∧ b = 36 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `binv` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_binv {a b : ℕ} (h : decodeOp a b = some .binv) : a = 1 ∧ b = 52 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `bset` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_bset {a b : ℕ} (h : decodeOp a b = some .bset) : a = 1 ∧ b = 20 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `sh1add` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sh1add {a b : ℕ} (h : decodeOp a b = some .sh1add) : a = 2 ∧ b = 16 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `sh2add` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sh2add {a b : ℕ} (h : decodeOp a b = some .sh2add) : a = 4 ∧ b = 16 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `sh3add` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_sh3add {a b : ℕ} (h : decodeOp a b = some .sh3add) : a = 6 ∧ b = 16 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `pack` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_pack {a b : ℕ} (h : decodeOp a b = some .pack) : a = 4 ∧ b = 4 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- Our decoder reads `packh` only from its `funct3` and `funct7`. -/
lemma decodeOp_eq_packh {a b : ℕ} (h : decodeOp a b = some .packh) : a = 7 ∧ b = 4 := by
  unfold decodeOp at h
  split at h <;> simp_all

/-- No 32-bit register operation is one of `OP`. -/
lemma decodeOp32_ne_reg (a b : ℕ) {op : ROp} (hop : op ∈ opRegOps) : decodeOp32 a b ≠ some op := by
  unfold decodeOp32
  split <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, Option.some.injEq] <;>
    rintro rfl <;> simp [opRegOps] at hop

/-- A word our decoder reads as a register operation of `OP` has the opcode `OP`, and its
`funct3` and `funct7` are the operation's. -/
lemma decode_eq_reg {op : ROp} (hop : op ∈ opRegOps) {w : ℕ} (h : decode w = some (.r op)) :
    opcode w = 51 ∧ decodeOp (funct3 w) (funct7 w) = some op := by
  unfold decode at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    simp_all [decodeOp32_ne_reg]

/-- The register operations of `OP` decode as ours do, with M and B on. -/
lemma sail_decode_op (op : ROp) (hop : op ∈ opRegOps) (w : BitVec 32)
    (h : decode w.toNat = some (.r op)) (s : RvState) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s =
      .ok (sailRInst op (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  obtain ⟨h51, hd⟩ := decode_eq_reg hop h
  have hop' := field_eq (hi := 6) (lo := 0) h51
  cases op <;> simp [opRegOps] at hop
  · exact sail_decode_rop .ADD w h s
  · exact sail_decode_rop .SUB w h s
  · exact sail_decode_rop .SLL w h s
  · exact sail_decode_rop .SLT w h s
  · exact sail_decode_rop .SLTU w h s
  · exact sail_decode_rop .XOR w h s
  · exact sail_decode_rop .SRL w h s
  · exact sail_decode_rop .SRA w h s
  · exact sail_decode_rop .OR w h s
  · exact sail_decode_rop .AND w h s
  · obtain ⟨h3, h7⟩ := decodeOp_eq_mul hd
    exact sail_decode_mul s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_mulh hd
    exact sail_decode_mulh s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_mulhsu hd
    exact sail_decode_mulhsu s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_mulhu hd
    exact sail_decode_mulhu s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_div hd
    exact sail_decode_div s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_divu hd
    exact sail_decode_divu s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_rem hd
    exact sail_decode_rem s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_remu hd
    exact sail_decode_remu s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_andn hd
    exact sail_decode_andn s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_orn hd
    exact sail_decode_orn s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_xnor hd
    exact sail_decode_xnor s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_min hd
    exact sail_decode_min s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_minu hd
    exact sail_decode_minu s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_max hd
    exact sail_decode_max s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_maxu hd
    exact sail_decode_maxu s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_rol hd
    exact sail_decode_rol s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_ror hd
    exact sail_decode_ror s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_bclr hd
    exact sail_decode_bclr s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_bext hd
    exact sail_decode_bext s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_binv hd
    exact sail_decode_binv s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_bset hd
    exact sail_decode_bset s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_pack hd
    exact sail_decode_pack s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_packh hd
    exact sail_decode_packh s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_sh1add hd
    exact sail_decode_sh1add s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_sh2add hd
    exact sail_decode_sh2add s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp_eq_sh3add hd
    exact sail_decode_sh3add s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)

/-- Our decoder reads `addw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_addw {a b : ℕ} (h : decodeOp32 a b = some .addw) : a = 0 ∧ b = 0 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `subw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_subw {a b : ℕ} (h : decodeOp32 a b = some .subw) : a = 0 ∧ b = 32 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `sllw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_sllw {a b : ℕ} (h : decodeOp32 a b = some .sllw) : a = 1 ∧ b = 0 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `srlw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_srlw {a b : ℕ} (h : decodeOp32 a b = some .srlw) : a = 5 ∧ b = 0 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `sraw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_sraw {a b : ℕ} (h : decodeOp32 a b = some .sraw) : a = 5 ∧ b = 32 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `mulw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_mulw {a b : ℕ} (h : decodeOp32 a b = some .mulw) : a = 0 ∧ b = 1 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `divw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_divw {a b : ℕ} (h : decodeOp32 a b = some .divw) : a = 4 ∧ b = 1 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `divuw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_divuw {a b : ℕ} (h : decodeOp32 a b = some .divuw) : a = 5 ∧ b = 1 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `remw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_remw {a b : ℕ} (h : decodeOp32 a b = some .remw) : a = 6 ∧ b = 1 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `remuw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_remuw {a b : ℕ} (h : decodeOp32 a b = some .remuw) : a = 7 ∧ b = 1 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `rolw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_rolw {a b : ℕ} (h : decodeOp32 a b = some .rolw) : a = 1 ∧ b = 48 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `rorw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_rorw {a b : ℕ} (h : decodeOp32 a b = some .rorw) : a = 5 ∧ b = 48 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- Our decoder reads `packw` only from its `funct3` and `funct7`. -/
lemma decodeOp32_eq_packw {a b : ℕ} (h : decodeOp32 a b = some .packw) : a = 4 ∧ b = 4 := by
  unfold decodeOp32 at h
  split at h <;> simp_all

/-- No register operation of `OP` is one of `OP-32`. -/
lemma decodeOp_ne_regw (a b : ℕ) {op : ROp} (hop : op ∈ opRegWOps) : decodeOp a b ≠ some op := by
  unfold decodeOp
  split <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, Option.some.injEq] <;>
    rintro rfl <;> simp [opRegWOps] at hop

/-- A word our decoder reads as a register operation of `OP-32` has the opcode `OP-32`, is not
`zext.h`, and its `funct3` and `funct7` are the operation's. -/
lemma decode_eq_regw {op : ROp} (hop : op ∈ opRegWOps) {w : ℕ} (h : decode w = some (.r op)) :
    opcode w = 59 ∧ ¬ (funct3 w = 4 ∧ bits w 20 12 = 0x080) ∧
      decodeOp32 (funct3 w) (funct7 w) = some op := by
  unfold decode at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    simp_all [decodeOp_ne_regw]

/-- The register operations of `OP-32` decode as ours do, with M and B on. -/
lemma sail_decode_regw (op : ROp) (hop : op ∈ opRegWOps) (w : BitVec 32)
    (h : decode w.toNat = some (.r op)) (s : RvState) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s =
      .ok (sailRInst op (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  obtain ⟨h59, hz, hd⟩ := decode_eq_regw hop h
  have hop' := field_eq (hi := 6) (lo := 0) h59
  cases op <;> simp [opRegWOps] at hop
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_addw hd
    exact sail_decode_addw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_subw hd
    exact sail_decode_subw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_sllw hd
    exact sail_decode_sllw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_srlw hd
    exact sail_decode_srlw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_sraw hd
    exact sail_decode_sraw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_mulw hd
    exact sail_decode_mulw s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_divw hd
    exact sail_decode_divw s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_divuw hd
    exact sail_decode_divuw s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_remw hd
    exact sail_decode_remw s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_remuw hd
    exact sail_decode_remuw s w hM hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_rolw hd
    exact sail_decode_rolw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_rorw hd
    exact sail_decode_rorw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7)
  · obtain ⟨h3, h7⟩ := decodeOp32_eq_packw hd
    have hrs2 : w.extractLsb 24 20 ≠ 0#5 := by
      intro h0
      apply hz
      refine ⟨h3, ?_⟩
      have e := congrArg BitVec.toNat h0
      rw [extractLsb_toNat] at e
      unfold funct7 bits at h7; unfold bits at e ⊢
      simp at e
      omega
    exact sail_decode_packw s w hB hop' (field_eq (hi := 14) (lo := 12) h3)
      (field_eq (hi := 31) (lo := 25) h7) hrs2

/-- A word our decoder reads as a register operation has the opcode `OP` or `OP-32`. -/
lemma decode_reg_opcode {op : ROp} (hop : op ∈ regOps) {w : ℕ} (h : decode w = some (.r op)) :
    opcode w = 51 ∨ opcode w = 59 := by
  rcases List.mem_append.1 hop with h1 | h2
  · exact .inl (decode_eq_reg h1 h).1
  · exact .inr (decode_eq_regw h2 h).1

/-- **The model's decoder on the register operations.** A word our decoder reads as one of them,
of `OP` or `OP-32`, is one the model decodes to it, on the word's registers, with M and B on. -/
theorem sail_decode_reg (op : ROp) (hop : op ∈ regOps) (w : BitVec 32)
    (h : decode w.toNat = some (.r op)) (s : RvState) (hM : _get_Misa_M (s.regs .misa) = 1#1)
    (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s =
      .ok (sailRInst op (.Regidx (w.extractLsb 24 20)) (.Regidx (w.extractLsb 19 15))
        (.Regidx (w.extractLsb 11 7))) s := by
  rcases List.mem_append.1 hop with h1 | h2
  · exact sail_decode_op op h1 w h s hM hB
  · exact sail_decode_regw op h2 w h s hM hB

end Zisk.RiscV
