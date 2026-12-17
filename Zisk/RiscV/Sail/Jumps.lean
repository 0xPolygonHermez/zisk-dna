import Zisk.RiscV.Sail.Exec
import Zisk.RiscV.Sail.Decode

/-!
# The Model on the Jumps

What Sail's RISC-V model does on `jal`, `jalr` and the branches: how its decoder reads them
(`sail_decode_jal`, `sail_decode_jalr`, `sail_decode_branch`), and how it executes them
(`interpret_execute_jal`, `interpret_execute_jalr`, `interpret_execute_btype`).

The decoder assembles the offset from the word's bits (`sailImmJ`, `sailImmB`); as a signed
integer, it is our decoder's (`sailImmJ_toInt`, `sailImmB_toInt`).

A jump goes through `jump_to`: with C off, as on ZisK, a target with bit 1 set traps, and any other
target becomes the next pc. `jalr` clears bit 0 of its target first (`update_zero_toNat`), and
expects no landing pad, as Zicfilp is off. A target is even, so it is a multiple of 4
(`access_low_of_mod_four`), and the jump retires, or it is `4k + 2` (`access_low_of_mod_four_two`),
and the jump traps (`interpret_execute_jal_trap`, `interpret_execute_btype_trap`,
`interpret_execute_jalr_trap`), leaving the state as it found it. A branch not taken retires without
a jump, wherever its target is.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Offsets -/

/-- A concatenation of bits, as a number: the high part shifted past the low one. -/
lemma append_toNat {m n : ℕ} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- The bounds of a value of `n + 1` bits, as a signed integer. -/
lemma toInt_bounds {n : ℕ} (x : BitVec (n + 1)) : -2 ^ n ≤ x.toInt ∧ x.toInt < 2 ^ n := by
  have h1 := BitVec.toInt_lt (x := x)
  have h2 := BitVec.le_toInt (x := x)
  simp only [Nat.add_sub_cancel] at h1 h2
  omega

/-- The offset of `jal`, as the model's decoder assembles it from the word. -/
def sailImmJ (w : BitVec 32) : BitVec 21 :=
  (((w.extractLsb 31 31 ++ w.extractLsb 19 12) ++ w.extractLsb 20 20) ++ w.extractLsb 30 21) ++ 0#1

/-- The offset of a branch, as the model's decoder assembles it from the word. -/
def sailImmB (w : BitVec 32) : BitVec 13 :=
  (((w.extractLsb 31 31 ++ w.extractLsb 7 7) ++ w.extractLsb 30 25) ++ w.extractLsb 11 8) ++ 0#1

/-- The offset of `jal`, unsigned: its bits from the word's. -/
lemma sailImmJ_toNat (w : BitVec 32) : (sailImmJ w).toNat =
    bits w.toNat 31 1 * 2 ^ 20 + bits w.toNat 12 8 * 2 ^ 12 + bits w.toNat 20 1 * 2 ^ 11 +
      bits w.toNat 21 10 * 2 := by
  simp only [sailImmJ, append_toNat, extractLsb_toNat, BitVec.toNat_ofNat]
  norm_num
  ring

/-- The model's offset of `jal`, as a signed integer, is our decoder's. -/
lemma sailImmJ_toInt (w : BitVec 32) : (sailImmJ w).toInt = immJ w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, sailImmJ_toNat]
  unfold immJ sext
  have := bits_lt w.toNat 31 1
  have := bits_lt w.toNat 12 8
  have := bits_lt w.toNat 20 1
  have := bits_lt w.toNat 21 10
  split_ifs <;> push_cast <;> omega

/-- The offset of a branch, unsigned: its bits from the word's. -/
lemma sailImmB_toNat (w : BitVec 32) : (sailImmB w).toNat =
    bits w.toNat 31 1 * 2 ^ 12 + bits w.toNat 7 1 * 2 ^ 11 + bits w.toNat 25 6 * 2 ^ 5 +
      bits w.toNat 8 4 * 2 := by
  simp only [sailImmB, append_toNat, extractLsb_toNat, BitVec.toNat_ofNat]
  norm_num
  ring

/-- The model's offset of a branch, as a signed integer, is our decoder's. -/
lemma sailImmB_toInt (w : BitVec 32) : (sailImmB w).toInt = immB w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, sailImmB_toNat]
  unfold immB sext
  have := bits_lt w.toNat 31 1
  have := bits_lt w.toNat 7 1
  have := bits_lt w.toNat 25 6
  have := bits_lt w.toNat 8 4
  split_ifs <;> push_cast <;> omega

/-! ## The Decoder -/

set_option maxRecDepth 1000000 in
/-- A word with opcode `JAL` decodes to `jal`, on the word's offset and `rd`. -/
lemma sail_decode_jtype (s : RvState) (w : BitVec 32) (hop : w.extractLsb 6 0 = 0x6F#7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_J (.JAL (sailImmJ w, .Regidx (w.extractLsb 11 7)))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

/-- `funct3` of each branch. -/
def btypeFunct3 : bop → BitVec 3
  | .BEQ => 0 | .BNE => 1 | .BLT => 4 | .BGE => 5 | .BLTU => 6 | .BGEU => 7

set_option maxRecDepth 1000000 in
/-- A word with opcode `BRANCH` and the `funct3` of the branch `op` decodes to it, on the word's
offset and registers. -/
lemma sail_decode_btype (s : RvState) (w : BitVec 32) (op : bop)
    (hop : w.extractLsb 6 0 = 0x63#7) (hf3 : w.extractLsb 14 12 = btypeFunct3 op) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_B (.BTYPE (sailImmB w, .Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), op))) s := by
  cases op <;> simp only [btypeFunct3] at hf3 <;>
  · delta encdec_backwards
    sail_walk
    refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
    rotate_left
    · take_guard
    · body_prep
      refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      refine (interpret_bind_of_ok _ _ _ _ rfl).trans ?_
      rfl
    · rfl

/-- The model's name of each branch. -/
def BOp.sail : BOp → bop
  | .beq => .BEQ | .bne => .BNE | .blt => .BLT | .bge => .BGE | .bltu => .BLTU | .bgeu => .BGEU

/-- A word our decoder reads as `jal` has the opcode `JAL`. -/
lemma decode_eq_jal {w : ℕ} (h : decode w = some .jal) : opcode w = 111 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- A word our decoder reads as a branch has the opcode `BRANCH` and the branch's `funct3`. -/
lemma decode_eq_branch {w : ℕ} {op : BOp} (h : decode w = some (.branch op)) :
    opcode w = 99 ∧ funct3 w = (btypeFunct3 op.sail).toNat := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [BOp.sail, btypeFunct3]

/-- **The model's decoder on `jal`.** A word our decoder reads as `jal` is one the model decodes
to it, on the word's offset and `rd`. -/
theorem sail_decode_jal (w : BitVec 32) (h : decode w.toNat = some .jal) (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_J (.JAL (sailImmJ w, .Regidx (w.extractLsb 11 7)))) s :=
  sail_decode_jtype s w (field_eq (decode_eq_jal h))

/-- **The model's decoder on the branches.** A word our decoder reads as a branch is one the model
decodes to it, on the word's offset and registers. -/
theorem sail_decode_branch (op : BOp) (w : BitVec 32) (h : decode w.toNat = some (.branch op))
    (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_B (.BTYPE (sailImmB w, .Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), op.sail))) s := by
  obtain ⟨h1, h2⟩ := decode_eq_branch h
  exact sail_decode_btype s w op.sail (field_eq h1)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)

set_option maxRecDepth 1000000 in
/-- A word with opcode `JALR` and `funct3` 0 decodes to `jalr`, on the word's offset and
registers. -/
lemma sail_decode_jalr_fields (s : RvState) (w : BitVec 32) (hop : w.extractLsb 6 0 = 0x67#7)
    (hf3 : w.extractLsb 14 12 = 0#3) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_J (.JALR (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7)))) s := by
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
  rotate_left
  · take_guard
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    rfl
  · rfl

/-- A word our decoder reads as `jalr` has the opcode `JALR` and `funct3` 0. -/
lemma decode_eq_jalr {w : ℕ} (h : decode w = some .jalr) : opcode w = 103 ∧ funct3 w = 0 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- **The model's decoder on `jalr`.** A word our decoder reads as `jalr` is one the model decodes
to it, on the word's offset and registers. -/
theorem sail_decode_jalr (w : BitVec 32) (h : decode w.toNat = some .jalr) (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_J (.JALR (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7)))) s := by
  obtain ⟨h1, h2⟩ := decode_eq_jalr h
  exact sail_decode_jalr_fields s w (field_eq h1)
    (by rw [field_eq (hi := 14) (lo := 12) h2])

/-! ## The Execution -/

/-- A multiple of 4, as an integer, is one as a natural number. -/
lemma toNat_mod_four {x : ℤ} (h : x % 4 = 0) : x.toNat % 4 = 0 := by omega

/-- A value plus a sign-extended offset, without wrapping around: the sum, as integers. -/
lemma add_sign_extend_toNat {n : ℕ} (x : BitVec 64) (y : BitVec n) (hn : n ≤ 64)
    (h0 : 0 ≤ (x.toNat : ℤ) + y.toInt) (h1 : (x.toNat : ℤ) + y.toInt < 2 ^ 64) :
    (x + sign_extend (m := 64) y).toNat = ((x.toNat : ℤ) + y.toInt).toNat := by
  have he : (sign_extend (m := 64) y).toInt = y.toInt := by
    simp only [sign_extend, Sail.BitVec.signExtend]
    exact BitVec.toInt_signExtend_of_le hn
  have hc := BitVec.toInt_eq_toNat_cond (sign_extend (m := 64) y)
  have hlt := (sign_extend (m := 64) y).isLt
  rw [BitVec.toNat_add]
  split_ifs at hc <;> omega

/-- A jump to a target with bits 0 and 1 clear: the target is the next pc, and the instruction
retires. -/
lemma interpret_jump_to (target : BitVec 64) (h0 : BitVec.access target 0 = 0#1)
    (h1 : BitVec.access target 1 = 0#1) (s : RvState) :
    interpret fi pick (jump_to target) s = .ok (.Retire_Success ()) (s.set .nextPC target) := by
  unfold jump_to
  simp only [h0, h1]
  rfl

/-- `jal` to a target with bits 0 and 1 clear: the target is the next pc, and `x rd` the return
address, the next pc it found. -/
lemma interpret_execute_jal (imm : BitVec 21) (rd : BitVec 5) (s : RvState)
    (h0 : BitVec.access (s.regs .PC + sign_extend (m := 64) imm) 0 = 0#1)
    (h1 : BitVec.access (s.regs .PC + sign_extend (m := 64) imm) 1 = 0#1) :
    interpret fi pick (execute (.Make_instruction_J (.JAL (imm, .Regidx rd)))) s =
      .ok (.Retire_Success ())
        ((s.set .nextPC (s.regs .PC + sign_extend (m := 64) imm)).setX rd.toNat
          (s.regs .nextPC)) := by
  show interpret fi pick (execute_Make_instruction_J (.JAL (imm, .Regidx rd))) s = _
  unfold execute_Make_instruction_J
  sail_rfl
  sail_rfl
  sail_step interpret_jump_to _ h0 h1 s
  sail_step interpret_wX_bits rd _ _
  rfl

/-- Whether the branch `op`, on the value `x` of `rs1` and `y` of `rs2`, is taken, as the model
compares them. -/
def btaken (op : bop) (x y : BitVec 64) : Bool :=
  match op with
  | .BEQ => x == y | .BNE => x != y | .BLT => zopz0zI_s x y | .BGE => zopz0zKzJ_s x y
  | .BLTU => zopz0zI_u x y | .BGEU => zopz0zKzJ_u x y

/-- A branch: if taken, to a target with bits 0 and 1 clear, the target is the next pc; if not,
nothing changes. Either way it retires. -/
lemma interpret_execute_btype (imm : BitVec 13) (rs2 rs1 : BitVec 5) (op : bop) (s : RvState)
    (hal : btaken op (s.x rs1.toNat) (s.x rs2.toNat) = true →
      BitVec.access (s.regs .PC + sign_extend (m := 64) imm) 0 = 0#1 ∧
      BitVec.access (s.regs .PC + sign_extend (m := 64) imm) 1 = 0#1) :
    interpret fi pick (execute (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op))))
        s =
      .ok (.Retire_Success ())
        (if btaken op (s.x rs1.toNat) (s.x rs2.toNat) then
          s.set .nextPC (s.regs .PC + sign_extend (m := 64) imm) else s) := by
  show interpret fi pick (execute_Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)))
    s = _
  unfold execute_Make_instruction_B
  cases op <;>
  · simp only [freeM_bind_assoc]
    sail_step interpret_rX_bits rs1 s
    sail_step interpret_rX_bits rs2 s
    sail_rfl
    simp only [btaken]
    split_ifs with h
    · obtain ⟨h0, h1⟩ := hal h
      simp only [h, ↓reduceIte]
      sail_rfl
      exact interpret_jump_to _ h0 h1 s
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      rfl

/-- `jalr` to a target with bit 1 clear: the target, its bit 0 cleared, is the next pc, and `x rd`
the return address, the next pc it found. -/
lemma interpret_execute_jalr (imm : BitVec 12) (rs1 rd : BitVec 5) (s : RvState)
    (h0 : BitVec.access (Sail.BitVec.update (s.x rs1.toNat + sign_extend (m := 64) imm) 0 0#1) 0
      = 0#1)
    (h1 : BitVec.access (Sail.BitVec.update (s.x rs1.toNat + sign_extend (m := 64) imm) 0 0#1) 1
      = 0#1) :
    interpret fi pick (execute (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)))) s =
      .ok (.Retire_Success ())
        ((s.set .nextPC (Sail.BitVec.update (s.x rs1.toNat + sign_extend (m := 64) imm) 0 0#1)).setX
          rd.toNat (s.regs .nextPC)) := by
  show interpret fi pick (execute_Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) s = _
  unfold execute_Make_instruction_J
  sail_rfl
  sail_step interpret_rX_bits rs1 s
  sail_rfl
  sail_step interpret_jump_to _ h0 h1 s
  simp only [update_elp_state, currentlyEnabled_zicfilp]
  sail_rfl
  sail_step interpret_wX_bits rd _ _
  rfl

/-- Clearing bit 0 of a value: the value less its parity. -/
lemma update_zero_toNat (x : BitVec 64) :
    (Sail.BitVec.update x 0 0#1).toNat = x.toNat / 2 * 2 := by
  have h : Sail.BitVec.update x 0 0#1 = (x >>> 1) <<< 1 := by
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange']
    bv_decide
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-! ## The Jumps that Trap -/

/-- A jump to a target with bit 0 clear and bit 1 set traps, from the privilege and at the pc it
found, and changes nothing. -/
lemma interpret_jump_to_trap (target : BitVec 64) (h0 : BitVec.access target 0 = 0#1)
    (h1 : BitVec.access target 1 = 1#1) (s : RvState) :
    ∃ ctx, interpret fi pick (jump_to target) s =
      .ok (.Trap (s.regs .cur_privilege, ctx, s.regs .PC)) s := by
  unfold jump_to
  simp only [h0, h1, currentlyEnabled_zca]
  exact ⟨_, rfl⟩

/-- `jal` to a target `4k + 2` traps, and changes nothing. -/
lemma interpret_execute_jal_trap (imm : BitVec 21) (rd : BitVec 5) (s : RvState)
    (h : (s.regs .PC + sign_extend (m := 64) imm).toNat % 4 = 2) :
    ∃ ctx, interpret fi pick (execute (.Make_instruction_J (.JAL (imm, .Regidx rd)))) s =
      .ok (.Trap (s.regs .cur_privilege, ctx, s.regs .PC)) s := by
  obtain ⟨h0, h1⟩ := access_low_of_mod_four_two _ h
  obtain ⟨ctx, hj⟩ := interpret_jump_to_trap (fi := fi) (pick := pick) _ h0 h1 s
  refine ⟨ctx, ?_⟩
  show interpret fi pick (execute_Make_instruction_J (.JAL (imm, .Regidx rd))) s = _
  unfold execute_Make_instruction_J
  sail_rfl
  sail_rfl
  sail_step hj
  rfl

/-- A branch taken to a target `4k + 2` traps, and changes nothing. -/
lemma interpret_execute_btype_trap (imm : BitVec 13) (rs2 rs1 : BitVec 5) (op : bop) (s : RvState)
    (ht : btaken op (s.x rs1.toNat) (s.x rs2.toNat) = true)
    (h : (s.regs .PC + sign_extend (m := 64) imm).toNat % 4 = 2) :
    ∃ ctx, interpret fi pick
        (execute (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)))) s =
      .ok (.Trap (s.regs .cur_privilege, ctx, s.regs .PC)) s := by
  obtain ⟨h0, h1⟩ := access_low_of_mod_four_two _ h
  obtain ⟨ctx, hj⟩ := interpret_jump_to_trap (fi := fi) (pick := pick) _ h0 h1 s
  refine ⟨ctx, ?_⟩
  show interpret fi pick (execute_Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)))
    s = _
  unfold execute_Make_instruction_B
  cases op <;>
  · simp only [freeM_bind_assoc]
    sail_step interpret_rX_bits rs1 s
    sail_step interpret_rX_bits rs2 s
    sail_rfl
    simp only [btaken] at ht
    simp only [ht, ↓reduceIte]
    sail_rfl
    exact hj

/-- `jalr` to a target `4k + 2`, once bit 0 is cleared, traps, and changes nothing. -/
lemma interpret_execute_jalr_trap (imm : BitVec 12) (rs1 rd : BitVec 5) (s : RvState)
    (h : (Sail.BitVec.update (s.x rs1.toNat + sign_extend (m := 64) imm) 0 0#1).toNat % 4 = 2) :
    ∃ ctx, interpret fi pick
        (execute (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)))) s =
      .ok (.Trap (s.regs .cur_privilege, ctx, s.regs .PC)) s := by
  obtain ⟨h0, h1⟩ := access_low_of_mod_four_two _ h
  obtain ⟨ctx, hj⟩ := interpret_jump_to_trap (fi := fi) (pick := pick) _ h0 h1 s
  refine ⟨ctx, ?_⟩
  show interpret fi pick (execute_Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) s = _
  unfold execute_Make_instruction_J
  sail_rfl
  sail_step interpret_rX_bits rs1 s
  sail_rfl
  sail_step hj
  rfl

end Zisk.RiscV
