import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.Operations
import PilLean.Utils.ZMod

/-!
# The ROM

A reduced ZisK ROM: the program, as a table of instructions at their addresses, which Main looks
up by program counter.

```
airtemplate Rom(const int N) {
    col fixed PC; // the address of the instruction
    col fixed OP; // the operation of the instruction
    col fixed JMP_OFFSET1, JMP_OFFSET2; // the jump offsets of the instruction
    col fixed SET_PC; // whether the next `pc` is computed from the result `c`
    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [PC, OP, JMP_OFFSET1, JMP_OFFSET2, SET_PC], multiplicity);
}
```

Row `r` proves the instruction at address `addr r`.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-- An instruction of the program. -/
structure Instr where
  op : ℕ
  jmp1 : ℤ
  jmp2 : ℤ
  setPc : Bool

/-- A program: `size` instructions, row `r` at address `addr r`. -/
structure Program where
  size : ℕ
  addr : ℕ → ℕ
  instr : ℕ → Instr

variable {p : ℕ}

/-- `set_pc` as a field element. -/
def Instr.setPcVal (ins : Instr) : ZMod p := if ins.setPc then 1 else 0

/-- The instruction at `pc`: that of the first row at that address. -/
def Program.at (prog : Program) (pc : ZMod p) : Instr :=
  match (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | some r => prog.instr r
  | none => ⟨0, 0, 0, false⟩

/-- When no two rows share an address, the instruction at the address of row `r` is that of row
`r`. -/
theorem Program.at_eq (prog : Program)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    {r : ℕ} (hr : r < prog.size) {pc : ZMod p} (h : (prog.addr r : ZMod p) = pc) :
    prog.at pc = prog.instr r := by
  unfold Program.at
  cases hfind : (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (decide_eq_true h) (hfind r (List.mem_range.2 hr))
  | some s =>
    have hs := List.find?_some hfind
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [decide_eq_true_eq] at hs
    simp only
    rw [haddr s hmem r hr (hs.trans h.symm)]

/-- Messages `[pc, op, jmp_offset1, jmp_offset2, set_pc]` of the ROM of `prog`: a row of the
program. -/
def romChannel (prog : Program) : Channel (ZMod p) where
  name := "rom"
  arity := 5
  Predicate _ v := ∃ r < prog.size, v[0] = (prog.addr r : ZMod p) ∧
    v[1] = ((prog.instr r).op : ZMod p) ∧ v[2] = ((prog.instr r).jmp1 : ZMod p) ∧
    v[3] = ((prog.instr r).jmp2 : ZMod p) ∧ v[4] = (prog.instr r).setPcVal

/-! ## Looking up the ROM -/

/-- `lookup_assumes(ROM_BUS_ID, [pc, op, jmp_offset1, jmp_offset2, set_pc])` -/
@[simp] def romLookup (pc op jmp1 jmp2 setPc : Expr) : BusTerm :=
  lookupAssumes ROM_BUS_ID [pc, op, jmp1, jmp2, setPc]

/-- What a ROM lookup lets its AIR assume: its fields are a row of the program. -/
theorem romLookup_guarantees {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    {pc op jmp1 jmp2 setPc : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((romLookup pc op jmp1 jmp2 setPc).eval env i).Guarantees
      (channels (romLookup pc op jmp1 jmp2 setPc).busId) publics) :
    ∃ r < prog.size, pc.eval env i = (prog.addr r : ZMod p) ∧
      op.eval env i = ((prog.instr r).op : ZMod p) ∧
      jmp1.eval env i = ((prog.instr r).jmp1 : ZMod p) ∧
      jmp2.eval env i = ((prog.instr r).jmp2 : ZMod p) ∧
      setPc.eval env i = (prog.instr r).setPcVal := by
  simpa [romChannel] using BusTerm.assumes_guarantees h_rom rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
theorem romLookup_requirements {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (pc op jmp1 jmp2 setPc : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((romLookup pc op jmp1 jmp2 setPc).eval env i).Requirements
      (channels (romLookup pc op jmp1 jmp2 setPc).busId) publics :=
  BusTerm.assumes_requirements h_rom rfl (by simp)

/-! ## The table -/

/-- The ROM of `prog`: one row per instruction. -/
def romAir (prog : Program) : Air where
  name := "Rom"
  N := prog.size
  witness := ["multiplicity"]
  fixed := [{ name := "PC", value := fun r => (prog.addr r : ℤ) },
    { name := "OP", value := fun r => ((prog.instr r).op : ℤ) },
    { name := "JMP_OFFSET1", value := fun r => (prog.instr r).jmp1 },
    { name := "JMP_OFFSET2", value := fun r => (prog.instr r).jmp2 },
    { name := "SET_PC", value := fun r => if (prog.instr r).setPc then 1 else 0 }]
  busTerms := [lookupProves ROM_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0, .fixed 4 0]
    (.witness 0 0)]

/-- The ROM is sound in every system that gives its bus the meaning `romChannel prog`: row `r`
pushes the program's row `r`, whatever its multiplicity. -/
theorem romAir_soundness (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) :
    (romAir prog).Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, romAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_rom rfl rfl
    intro _
    refine ⟨i, hi, ?_⟩
    simp [romChannel, Air.env, rowAt_zero (show i < prog.size from hi), Instr.setPcVal]
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, romAir] at hx
  · intros
    trivial

/-- The ROM as a formal AIR of any system that gives its bus the meaning `romChannel prog`. -/
def romFormal (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) : FormalAir (ZMod p) channels where
  air := romAir prog
  guaranteeBuses := []
  soundness := romAir_soundness prog channels h_rom

end Zisk
