import Zisk.RiscV.Sail.DecodeReg

/-!
# The Model on the `.uw` Operations

What Sail's RISC-V model does on Zba's `add.uw` and `shNadd.uw`, which take `rs1` zero-extended from
32 bits: how its decoder reads them (`sail_decode_uw`), one clause for the four, and how it executes
them (`interpret_execute_uw`), as riscv-lean's `zba_rtypeuw`.

They are apart from the other register operations (`sail_decode_reg`) because ZisK's transpiler
makes two steps of each, not one.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-- The `.uw` operations of Zba, which the transpiler makes two ZisK steps of. -/
def uwOps : List ROp := [.addUw, .sh1addUw, .sh2addUw, .sh3addUw]

/-- The shift of a `.uw` operation: 0 for `add.uw`, `N` for `shNadd.uw`. -/
def ROp.uwShamt : ROp → BitVec 2
  | .sh1addUw => 1 | .sh2addUw => 2 | .sh3addUw => 3 | _ => 0

/-- `funct3` of a `.uw` operation. -/
def ROp.uwFunct3 : ROp → BitVec 3
  | .sh1addUw => 2 | .sh2addUw => 4 | .sh3addUw => 6 | _ => 0

/-- `funct7` of a `.uw` operation. -/
def ROp.uwFunct7 : ROp → BitVec 7
  | .addUw => 4 | _ => 16

set_option maxRecDepth 1000000 in
/-- A word with the fields of a `.uw` operation decodes to it. -/
lemma sail_decode_uw_fields (op : ROp) (hop : op ∈ uwOps) (s : RvState) (w : BitVec 32)
    (hB : _get_Misa_B (s.regs .misa) = 1#1)
    (hop' : w.extractLsb 6 0 = 0x3B#7) (hf3 : w.extractLsb 14 12 = op.uwFunct3)
    (hf7 : w.extractLsb 31 25 = op.uwFunct7) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_Z (.ZBA_RTYPEUW (.Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7), op.uwShamt))) s := by
  have hb : BitVec.extractLsb 14 13 w = op.uwShamt := by
    cases op <;> simp [uwOps] at hop <;> simp only [ROp.uwFunct3, ROp.uwShamt] at hf3 ⊢ <;>
      bv_decide
  cases op <;> simp [uwOps] at hop <;>
    simp only [ROp.uwFunct3, ROp.uwFunct7, ROp.uwShamt] at hf3 hf7 hb ⊢ <;>
  · delta encdec_backwards
    sail_walk
    refine take_ite _ _ _ _ ?_ _ ?_ ?_ ?_
    rotate_left
    · take_guard
    · body_prep
      refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
      refine (interpret_bind_of_ok _ _ _ _ (ce_Zba _ hB)).trans ?_
      rfl
    · rfl

/-- A `.uw` operation: `rs1`'s low 32 bits, shifted, plus `rs2`, written to `rd`. -/
lemma interpret_execute_uw (sh : BitVec 2) (rs2 rs1 rd : BitVec 5) (s : RvState) :
    interpret fi pick (execute (.Make_instruction_Z (.ZBA_RTYPEUW (.Regidx rs2, .Regidx rs1,
      .Regidx rd, sh)))) s =
      .ok (.Retire_Success ())
        (s.setX rd.toNat (SailRV64.zba_rtypeuw (s.x rs2.toNat) (s.x rs1.toNat) sh)) := by
  simp only [execute]
  rw [zba_rtypeuw_eq]
  exact interpret_skeleton_binary rs2 rs1 rd _ s

/-- Our decoder reads no `.uw` operation from the opcode `OP`. -/
lemma decodeOp_ne_uw (a b : ℕ) {op : ROp} (hop : op ∈ uwOps) : decodeOp a b ≠ some op := by
  unfold decodeOp
  split <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, Option.some.injEq] <;>
    rintro rfl <;> simp [uwOps] at hop

/-- A word our decoder reads as a `.uw` operation has the opcode `OP-32`, and its `funct3` and
`funct7` are the operation's. -/
lemma decode_eq_uw {op : ROp} (hop : op ∈ uwOps) {w : ℕ} (h : decode w = some (.r op)) :
    opcode w = 59 ∧ funct3 w = op.uwFunct3.toNat ∧ funct7 w = op.uwFunct7.toNat := by
  rcases decode_eq_r h with ⟨-, h2⟩ | ⟨h59, -, hd⟩
  · exact absurd h2 (decodeOp_ne_uw _ _ hop)
  refine ⟨h59, ?_⟩
  cases op <;> simp [uwOps] at hop <;> unfold decodeOp32 at hd <;> split at hd <;> simp_all <;>
    exact ⟨rfl, rfl⟩

/-- **The model's decoder on the `.uw` operations.** A word our decoder reads as one of them is one
the model decodes to it, on the word's registers, with B on. -/
theorem sail_decode_uw (op : ROp) (hop : op ∈ uwOps) (w : BitVec 32)
    (h : decode w.toNat = some (.r op)) (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_Z (.ZBA_RTYPEUW (.Regidx (w.extractLsb 24 20),
        .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7), op.uwShamt))) s := by
  obtain ⟨h59, h3, h7⟩ := decode_eq_uw hop h
  exact sail_decode_uw_fields op hop s w hB (field_eq (hi := 6) (lo := 0) h59)
    (by rw [field_eq (hi := 14) (lo := 12) h3]; simp)
    (by rw [field_eq (hi := 31) (lo := 25) h7]; simp)

end Zisk.RiscV
