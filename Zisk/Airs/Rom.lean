import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.OperationChannel
import PilLean.Utils.ZMod

/-!
# The ROM

A reduced ZisK ROM: the program, as a table of instructions at their addresses, which Main looks
up by program counter.

```
airtemplate Rom(const int N) {
    col fixed PC; // the address of the instruction
    col fixed A_IMM[2]; // the immediate `a`, in two 32-bit limbs
    col fixed B_IMM[2]; // the immediate `b`, in two 32-bit limbs
    col fixed OP; // the operation of the instruction
    col fixed JMP_OFFSET1, JMP_OFFSET2; // the jump offsets of the instruction
    col fixed FLAGS; // the packed flags of the instruction

    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [PC, ...A_IMM, ...B_IMM, OP, JMP_OFFSET1, JMP_OFFSET2, FLAGS],
        multiplicity);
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
  /-- The operation. -/
  op : ℕ
  /-- Whether the operation is delegated to outside Main. -/
  external : Bool
  /-- Whether operand `a` is immediate. -/
  aSrcImm : Bool
  /-- The immediate value of operand `a`. -/
  aImm : ℕ
  /-- Whether operand `b` is immediate. -/
  bSrcImm : Bool
  /-- The immediate value of operand `b`. -/
  bImm : ℕ
  /-- The first jump offset. -/
  jmp1 : ℤ
  /-- The second jump offset. -/
  jmp2 : ℤ
  /-- Whether the next `pc` is computed from the result `c`. -/
  setPc : Bool

/-- `rom_flags`: the packed instruction's flags. -/
def Instr.flags (ins : Instr) : ℕ :=
  1 + 2 * ins.aSrcImm.toNat + 2 ^ 2 * ins.bSrcImm.toNat + 2 ^ 3 * ins.external.toNat +
    2 ^ 4 * ins.setPc.toNat

/-- A valid instruction Main can run. -/
structure Instr.Valid (ins : Instr) : Prop where
  external : ins.external → ins.op = OP_ADD ∨ ins.op = OP_XOR ∨ ins.op = OP_AND
  internal : ins.external = false → ins.op = OP_FLAG ∨ ins.op = OP_COPYB
  aImm : ins.aImm < 2 ^ 64
  bImm : ins.bImm < 2 ^ 64

/-- A program: `size` instructions, row `r` at address `addr r`. -/
structure Program where
  size : ℕ
  addr : ℕ → ℕ
  instr : ℕ → Instr

/-- A valid program Main can run. -/
structure Program.Valid (prog : Program) (p : ℕ) : Prop where
  addr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s
  instr : ∀ r < prog.size, (prog.instr r).Valid

variable {p : ℕ}

/-- The instruction at `pc`: that of the first row at that address. -/
def Program.at (prog : Program) (pc : ZMod p) : Instr :=
  match (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | some r => prog.instr r
  | none => ⟨0, false, false, 0, false, 0, 0, 0, false⟩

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

/-- Messages of the ROM of `prog`: a row of the program. -/
def romChannel (prog : Program) : Channel (ZMod p) where
  name := "rom"
  arity := 9
  Predicate _ v := ∃ r < prog.size, v[0] = (prog.addr r : ZMod p) ∧
    v[1] = (((prog.instr r).aImm % 2 ^ 32 : ℕ) : ZMod p) ∧
    v[2] = (((prog.instr r).aImm / 2 ^ 32 : ℕ) : ZMod p) ∧
    v[3] = (((prog.instr r).bImm % 2 ^ 32 : ℕ) : ZMod p) ∧
    v[4] = (((prog.instr r).bImm / 2 ^ 32 : ℕ) : ZMod p) ∧
    v[5] = ((prog.instr r).op : ZMod p) ∧ v[6] = ((prog.instr r).jmp1 : ZMod p) ∧
    v[7] = ((prog.instr r).jmp2 : ZMod p) ∧ v[8] = ((prog.instr r).flags : ZMod p)

/-! ## Reading an instruction -/

/-- A 64-bit immediate, split in two 32-bit limbs, is what they stand for. -/
theorem limbs_split [NeZero p] (hp : 2 ^ 32 < p) {n : ℕ} (hn : n < 2 ^ 64) :
    limbs ((n % 2 ^ 32 : ℕ) : ZMod p) ((n / 2 ^ 32 : ℕ) : ZMod p) = n ∧
      ((n % 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 ∧ ((n / 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 := by
  have hlo : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hhi : n / 2 ^ 32 < 2 ^ 32 := by omega
  rw [limbs, val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
  exact ⟨Nat.mod_add_div n (2 ^ 32), hlo, hhi⟩

/-- Unpacking `rom_flags`: boolean flags packed one per bit are the instruction's flags. -/
theorem Instr.flags_decode [Fact p.Prime] (hp : 2 ^ 5 < p) (ins : Instr) {x1 x2 x3 x4 : ZMod p}
    (h1 : x1 * (1 - x1) = 0) (h2 : x2 * (1 - x2) = 0) (h3 : x3 * (1 - x3) = 0)
    (h4 : x4 * (1 - x4) = 0)
    (h : 1 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 = (ins.flags : ZMod p)) :
    x1 = (ins.aSrcImm.toNat : ZMod p) ∧ x2 = (ins.bSrcImm.toNat : ZMod p) ∧
      x3 = (ins.external.toNat : ZMod p) ∧ x4 = (ins.setPc.toNat : ZMod p) := by
  have b1 := val_le_one_of_bool h1
  have b2 := val_le_one_of_bool h2
  have b3 := val_le_one_of_bool h3
  have b4 := val_le_one_of_bool h4
  have t1 := Bool.toNat_le ins.aSrcImm
  have t2 := Bool.toNat_le ins.bSrcImm
  have t3 := Bool.toNat_le ins.external
  have t4 := Bool.toNat_le ins.setPc
  -- as numbers, both sides are below `2⁵`
  have hm : 1 + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val < p := by omega
  have hn : ins.flags < p := by unfold Instr.flags; omega
  have e : 1 + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val = ins.flags := by
    refine natCast_inj hm hn ?_
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact h
  -- and a number has only one binary representation
  unfold Instr.flags at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val x1, show x1.val = ins.aSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x2, show x2.val = ins.bSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x3, show x3.val = ins.external.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x4, show x4.val = ins.setPc.toNat by omega]

/-! ## Looking up the ROM -/

/-- `lookup_assumes(ROM_BUS_ID, [pc, ...a_imm, ...b_imm, op, jmp_offset1, jmp_offset2,
rom_flags])` -/
@[simp] def romLookup (pc aImm0 aImm1 bImm0 bImm1 op jmp1 jmp2 flags : Expr) : BusTerm :=
  lookupAssumes ROM_BUS_ID [pc, aImm0, aImm1, bImm0, bImm1, op, jmp1, jmp2, flags]

/-- What a ROM lookup lets its AIR assume: its fields are a row of the program. -/
theorem romLookup_guarantees {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    {pc aImm0 aImm1 bImm0 bImm1 op jmp1 jmp2 flags : Expr} {env : Env (ZMod p)} {i : ℕ}
    {publics : ℕ → ZMod p}
    (g : ((romLookup pc aImm0 aImm1 bImm0 bImm1 op jmp1 jmp2 flags).eval env i).Guarantees
      (channels ROM_BUS_ID) publics) :
    ∃ r < prog.size, pc.eval env i = (prog.addr r : ZMod p) ∧
      aImm0.eval env i = (((prog.instr r).aImm % 2 ^ 32 : ℕ) : ZMod p) ∧
      aImm1.eval env i = (((prog.instr r).aImm / 2 ^ 32 : ℕ) : ZMod p) ∧
      bImm0.eval env i = (((prog.instr r).bImm % 2 ^ 32 : ℕ) : ZMod p) ∧
      bImm1.eval env i = (((prog.instr r).bImm / 2 ^ 32 : ℕ) : ZMod p) ∧
      op.eval env i = ((prog.instr r).op : ZMod p) ∧
      jmp1.eval env i = ((prog.instr r).jmp1 : ZMod p) ∧
      jmp2.eval env i = ((prog.instr r).jmp2 : ZMod p) ∧
      flags.eval env i = ((prog.instr r).flags : ZMod p) := by
  simpa [romChannel] using BusTerm.assumes_guarantees (t := romLookup ..) h_rom rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
theorem romLookup_requirements {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (pc aImm0 aImm1 bImm0 bImm1 op jmp1 jmp2 flags : Expr) (env : Env (ZMod p)) (i : ℕ)
    {publics : ℕ → ZMod p} :
    ((romLookup pc aImm0 aImm1 bImm0 bImm1 op jmp1 jmp2 flags).eval env i).Requirements
      (channels ROM_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := romLookup ..) h_rom rfl (by simp)

/-! ## The table -/

/-- The ROM of `prog`: one row per instruction. -/
def romAir (prog : Program) : Air where
  name := "Rom"
  N := prog.size
  witness := ["multiplicity"]
  fixed := [{ name := "PC", value := fun r => (prog.addr r : ℤ) },
    { name := "A_IMM[0]", value := fun r => ((prog.instr r).aImm % 2 ^ 32 : ℕ) },
    { name := "A_IMM[1]", value := fun r => ((prog.instr r).aImm / 2 ^ 32 : ℕ) },
    { name := "B_IMM[0]", value := fun r => ((prog.instr r).bImm % 2 ^ 32 : ℕ) },
    { name := "B_IMM[1]", value := fun r => ((prog.instr r).bImm / 2 ^ 32 : ℕ) },
    { name := "OP", value := fun r => ((prog.instr r).op : ℤ) },
    { name := "JMP_OFFSET1", value := fun r => (prog.instr r).jmp1 },
    { name := "JMP_OFFSET2", value := fun r => (prog.instr r).jmp2 },
    { name := "FLAGS", value := fun r => ((prog.instr r).flags : ℤ) }]
  busTerms := [lookupProves ROM_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0, .fixed 4 0,
    .fixed 5 0, .fixed 6 0, .fixed 7 0, .fixed 8 0] (.witness 0 0)]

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
    simp [romChannel, Air.env, rowAt_zero (show i < prog.size from hi)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_cast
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
