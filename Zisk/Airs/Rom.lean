import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.OperationChannel
import PilLean.Utils.ZMod

/-!
# The ROM

The ZisK ROM: the program, as a table of instructions at their addresses, which Main looks
up by program counter.

```pil
airtemplate Rom(const int N) {
    col fixed PC;                    // the address of the instruction
    col fixed A_OFFSET_IMM0, A_IMM1; // the immediate `a`, in two 32-bit limbs; the low one is also
                                     // byte address `a` is read from
    col fixed B_OFFSET_IMM0, B_IMM1; // the same for `b`; on an indirect load of `b`, its signed
                                     // offset from `a`
    col fixed IND_WIDTH;             // the bytes of an indirect load or store: 1, 2, 4 or 8
    col fixed OP;                    // the operation of the instruction
    col fixed STORE_OFFSET;          // the byte address the result is stored to, or, on an indirect store,
                                     // its signed offset from `a`
    col fixed JMP_OFFSET1;           // the first jump offset of the instruction
    col fixed JMP_OFFSET2;           // the second jump offset of the instruction
    col fixed FLAGS;                 // the packed flags of the instruction

    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [PC, A_OFFSET_IMM0, A_IMM1, B_OFFSET_IMM0, B_IMM1, IND_WIDTH, OP,
        STORE_OFFSET, JMP_OFFSET1, JMP_OFFSET2, FLAGS], multiplicity);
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
  /-- Whether operand `a` is read from memory. -/
  aSrcMem : Bool
  /-- The immediate value of operand `a`, or the byte address it is read from if `aSrcMem` is
  true. -/
  aImm : ℕ
  /-- Whether operand `b` is immediate. -/
  bSrcImm : Bool
  /-- Whether operand `b` is read from memory. -/
  bSrcMem : Bool
  /-- The immediate value of operand `b`, or the byte address it is read from if `bSrcMem` is
  true. -/
  bImm : ℕ
  /-- Whether the result is stored to memory. -/
  storeMem : Bool
  /-- The byte address the result is stored to. -/
  storeOffset : ℕ
  /-- The first jump offset. -/
  jmp1 : ℤ
  /-- The second jump offset. -/
  jmp2 : ℤ
  /-- Whether the next `pc` is computed from the result `c`. -/
  setPc : Bool
  /-- Whether operand `b` is loaded indirectly: from the byte address `a + bIndOffset`. -/
  bSrcInd : Bool
  /-- The signed offset of an indirect load of `b` from `a`. -/
  bIndOffset : ℤ
  /-- Whether the result is stored indirectly: to the byte address `a + storeIndOffset`. -/
  storeInd : Bool
  /-- The signed offset of an indirect store from `a`. -/
  storeIndOffset : ℤ
  /-- The bytes an indirect load or store reads or writes: 1, 2, 4 or 8. -/
  indWidth : ℕ

/-- `B_OFFSET_IMM0`: the low limb of the immediate `b`, or its signed offset on an indirect load.
-/
def Instr.bOffset0 (ins : Instr) : ℤ :=
  if ins.bSrcInd then ins.bIndOffset else ((ins.bImm % 2 ^ 32 : ℕ) : ℤ)

/-- `STORE_OFFSET`: the byte address the result is stored to, or its signed offset on an indirect
store. -/
def Instr.storeOffset0 (ins : Instr) : ℤ :=
  if ins.storeInd then ins.storeIndOffset else (ins.storeOffset : ℤ)

/-- `rom_flags`: the packed instruction's flags. -/
def Instr.flags (ins : Instr) : ℕ :=
  1 + 2 * ins.aSrcImm.toNat + 2 ^ 2 * ins.aSrcMem.toNat + 2 ^ 3 * ins.bSrcImm.toNat +
    2 ^ 4 * ins.bSrcMem.toNat + 2 ^ 5 * ins.external.toNat + 2 ^ 6 * ins.storeMem.toNat +
    2 ^ 7 * ins.setPc.toNat + 2 ^ 8 * ins.storeInd.toNat + 2 ^ 9 * ins.bSrcInd.toNat

/-- A valid instruction Main can run. -/
structure Instr.Valid (ins : Instr) : Prop where
  /-- An external operation is one of the operations modelled so far. -/
  external : ins.external → ins.op ∈ modelledOps
  /-- An operation Main runs itself is `FLAG` or `COPYB`. -/
  internal : ins.external = false → ins.op = OP_FLAG ∨ ins.op = OP_COPYB
  /-- The immediate of `a` is a 64-bit value. -/
  aImm : ins.aImm < 2 ^ 64
  /-- The immediate of `b` is a 64-bit value. -/
  bImm : ins.bImm < 2 ^ 64
  /-- The address a direct store writes to is below `2³²`. -/
  storeOffset : ins.storeOffset < 2 ^ 32
  /-- `a` comes from an immediate or from memory, not both. -/
  aSrc : ins.aSrcImm = true → ins.aSrcMem = false
  /-- `b` comes from an immediate or from memory, not both. -/
  bSrc : ins.bSrcImm = true → ins.bSrcMem = false
  /-- An indirect load of `b` is its only source. -/
  bInd : ins.bSrcInd = true → ins.bSrcImm = false ∧ ins.bSrcMem = false
  /-- A store is direct or indirect, not both. -/
  storeKind : ins.storeInd = true → ins.storeMem = false
  /-- An indirect access reads or writes 1, 2, 4 or 8 bytes. -/
  indWidth : ins.indWidth = 1 ∨ ins.indWidth = 2 ∨ ins.indWidth = 4 ∨ ins.indWidth = 8
  /-- The offsets of indirect accesses are below `2³²` in size. -/
  bIndOffset : ins.bIndOffset.natAbs < 2 ^ 32
  /-- The same for stores. -/
  storeIndOffset : ins.storeIndOffset.natAbs < 2 ^ 32

/-- A program: `size` instructions, row `r` at address `addr r`. -/
structure Program where
  /-- The number of instructions. -/
  size : ℕ
  /-- The address of the instruction of each row. -/
  addr : ℕ → ℕ
  /-- The instruction of each row. -/
  instr : ℕ → Instr

/-- A valid program Main can run. -/
structure Program.Valid (prog : Program) (p : ℕ) : Prop where
  /-- No two rows of the program share an address, even in the field. -/
  addr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s
  /-- Every instruction of the program is valid. -/
  instr : ∀ r < prog.size, (prog.instr r).Valid

variable {p : ℕ}

/-- The instruction at `pc`: that of the first row at that address. -/
def Program.at (prog : Program) (pc : ZMod p) : Instr :=
  match (List.range prog.size).find? (fun r => decide ((prog.addr r : ZMod p) = pc)) with
  | some r => prog.instr r
  | none => ⟨0, false, false, false, 0, false, false, 0, false, 0, 0, 0, false, false, 0, false, 0,
    8⟩

/-- When no two rows share an address, the instruction at the address of row `r` is that of row
`r`. -/
lemma Program.at_eq (prog : Program)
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
  arity := 11
  Predicate _ v := ∃ r < prog.size, v[0] = (prog.addr r : ZMod p) ∧
    v[1] = (((prog.instr r).aImm % 2 ^ 32 : ℕ) : ZMod p) ∧
    v[2] = (((prog.instr r).aImm / 2 ^ 32 : ℕ) : ZMod p) ∧
    v[3] = ((prog.instr r).bOffset0 : ZMod p) ∧
    v[4] = (((prog.instr r).bImm / 2 ^ 32 : ℕ) : ZMod p) ∧
    v[5] = ((prog.instr r).indWidth : ZMod p) ∧
    v[6] = ((prog.instr r).op : ZMod p) ∧ v[7] = ((prog.instr r).storeOffset0 : ZMod p) ∧
    v[8] = ((prog.instr r).jmp1 : ZMod p) ∧ v[9] = ((prog.instr r).jmp2 : ZMod p) ∧
    v[10] = ((prog.instr r).flags : ZMod p)

/-! ## Reading an Instruction -/

/-- A 64-bit immediate, split in two 32-bit limbs, is what they stand for. -/
lemma limbs_split [NeZero p] (hp : 2 ^ 32 < p) {n : ℕ} (hn : n < 2 ^ 64) :
    limbs ((n % 2 ^ 32 : ℕ) : ZMod p) ((n / 2 ^ 32 : ℕ) : ZMod p) = n ∧
      ((n % 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 ∧ ((n / 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 := by
  have hlo : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hhi : n / 2 ^ 32 < 2 ^ 32 := by omega
  rw [limbs, val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
  exact ⟨Nat.mod_add_div n (2 ^ 32), hlo, hhi⟩

/-- Unpacking `rom_flags`: boolean flags packed one per bit are the instruction's flags. -/
lemma Instr.flags_decode [Fact p.Prime] (hp : 2 ^ 10 < p) (ins : Instr)
    {x1 x2 x3 x4 x5 x6 x7 x8 x9 : ZMod p}
    (h1 : x1 * (1 - x1) = 0) (h2 : x2 * (1 - x2) = 0) (h3 : x3 * (1 - x3) = 0)
    (h4 : x4 * (1 - x4) = 0) (h5 : x5 * (1 - x5) = 0) (h6 : x6 * (1 - x6) = 0)
    (h7 : x7 * (1 - x7) = 0) (h8 : x8 * (1 - x8) = 0) (h9 : x9 * (1 - x9) = 0)
    (h : 1 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7 + 256 * x8 +
      512 * x9 = (ins.flags : ZMod p)) :
    x1 = (ins.aSrcImm.toNat : ZMod p) ∧ x2 = (ins.aSrcMem.toNat : ZMod p) ∧
      x3 = (ins.bSrcImm.toNat : ZMod p) ∧ x4 = (ins.bSrcMem.toNat : ZMod p) ∧
      x5 = (ins.external.toNat : ZMod p) ∧ x6 = (ins.storeMem.toNat : ZMod p) ∧
      x7 = (ins.setPc.toNat : ZMod p) ∧ x8 = (ins.storeInd.toNat : ZMod p) ∧
      x9 = (ins.bSrcInd.toNat : ZMod p) := by
  have b1 := val_le_one_of_bool h1
  have b2 := val_le_one_of_bool h2
  have b3 := val_le_one_of_bool h3
  have b4 := val_le_one_of_bool h4
  have b5 := val_le_one_of_bool h5
  have b6 := val_le_one_of_bool h6
  have b7 := val_le_one_of_bool h7
  have b8 := val_le_one_of_bool h8
  have b9 := val_le_one_of_bool h9
  have t1 := Bool.toNat_le ins.aSrcImm
  have t2 := Bool.toNat_le ins.aSrcMem
  have t3 := Bool.toNat_le ins.bSrcImm
  have t4 := Bool.toNat_le ins.bSrcMem
  have t5 := Bool.toNat_le ins.external
  have t6 := Bool.toNat_le ins.storeMem
  have t7 := Bool.toNat_le ins.setPc
  have t8 := Bool.toNat_le ins.storeInd
  have t9 := Bool.toNat_le ins.bSrcInd
  -- as numbers, both sides are below `2¹⁰`
  have hm : 1 + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val + 32 * x5.val + 64 * x6.val +
      128 * x7.val + 256 * x8.val + 512 * x9.val < p := by omega
  have hn : ins.flags < p := by unfold Instr.flags; omega
  have e : 1 + 2 * x1.val + 4 * x2.val + 8 * x3.val + 16 * x4.val + 32 * x5.val + 64 * x6.val +
      128 * x7.val + 256 * x8.val + 512 * x9.val = ins.flags := by
    refine natCast_inj hm hn ?_
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact h
  -- and a number has only one binary representation
  unfold Instr.flags at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val x1, show x1.val = ins.aSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x2, show x2.val = ins.aSrcMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x3, show x3.val = ins.bSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x4, show x4.val = ins.bSrcMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x5, show x5.val = ins.external.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x6, show x6.val = ins.storeMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x7, show x7.val = ins.setPc.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x8, show x8.val = ins.storeInd.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x9, show x9.val = ins.bSrcInd.toNat by omega]

/-! ## Looking Up the ROM -/

/-- `lookup_assumes(ROM_BUS_ID, [pc, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
store_offset, jmp_offset1, jmp_offset2, rom_flags])` -/
@[simp] def romLookup (pc aImm0 aImm1 bImm0 bImm1 width op store jmp1 jmp2 flags : Expr) :
    BusTerm :=
  lookupAssumes ROM_BUS_ID [pc, aImm0, aImm1, bImm0, bImm1, width, op, store, jmp1, jmp2, flags]

/-- What a ROM lookup lets its AIR assume: its fields are a row of the program. -/
lemma romLookup_guarantees {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    {pc aImm0 aImm1 bImm0 bImm1 width op store jmp1 jmp2 flags : Expr} {env : Env (ZMod p)}
    {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((romLookup pc aImm0 aImm1 bImm0 bImm1 width op store jmp1 jmp2 flags).eval env i).Guarantees
      (channels ROM_BUS_ID) publics) :
    ∃ r < prog.size, pc.eval env i = (prog.addr r : ZMod p) ∧
      aImm0.eval env i = (((prog.instr r).aImm % 2 ^ 32 : ℕ) : ZMod p) ∧
      aImm1.eval env i = (((prog.instr r).aImm / 2 ^ 32 : ℕ) : ZMod p) ∧
      bImm0.eval env i = ((prog.instr r).bOffset0 : ZMod p) ∧
      bImm1.eval env i = (((prog.instr r).bImm / 2 ^ 32 : ℕ) : ZMod p) ∧
      width.eval env i = ((prog.instr r).indWidth : ZMod p) ∧
      op.eval env i = ((prog.instr r).op : ZMod p) ∧
      store.eval env i = ((prog.instr r).storeOffset0 : ZMod p) ∧
      jmp1.eval env i = ((prog.instr r).jmp1 : ZMod p) ∧
      jmp2.eval env i = ((prog.instr r).jmp2 : ZMod p) ∧
      flags.eval env i = ((prog.instr r).flags : ZMod p) := by
  simpa [romChannel] using BusTerm.assumes_guarantees (t := romLookup ..) h_rom rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
lemma romLookup_requirements {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (pc aImm0 aImm1 bImm0 bImm1 width op store jmp1 jmp2 flags : Expr) (env : Env (ZMod p)) (i : ℕ)
    {publics : ℕ → ZMod p} :
    ((romLookup pc aImm0 aImm1 bImm0 bImm1 width op store jmp1 jmp2 flags).eval env i).Requirements
      (channels ROM_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := romLookup ..) h_rom rfl (by simp)

/-! ## The Table -/

/-- The ROM of `prog`: one row per instruction. -/
def romAir (prog : Program) : Air where
  name := "Rom"
  N := prog.size
  witness := ["multiplicity"]
  fixed := [{ name := "PC", value := fun r => (prog.addr r : ℤ) },
    { name := "A_OFFSET_IMM0", value := fun r => ((prog.instr r).aImm % 2 ^ 32 : ℕ) },
    { name := "A_IMM1", value := fun r => ((prog.instr r).aImm / 2 ^ 32 : ℕ) },
    { name := "B_OFFSET_IMM0", value := fun r => (prog.instr r).bOffset0 },
    { name := "B_IMM1", value := fun r => ((prog.instr r).bImm / 2 ^ 32 : ℕ) },
    { name := "IND_WIDTH", value := fun r => ((prog.instr r).indWidth : ℤ) },
    { name := "OP", value := fun r => ((prog.instr r).op : ℤ) },
    { name := "STORE_OFFSET", value := fun r => (prog.instr r).storeOffset0 },
    { name := "JMP_OFFSET1", value := fun r => (prog.instr r).jmp1 },
    { name := "JMP_OFFSET2", value := fun r => (prog.instr r).jmp2 },
    { name := "FLAGS", value := fun r => ((prog.instr r).flags : ℤ) }]
  busTerms := [lookupProves ROM_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0, .fixed 4 0,
    .fixed 5 0, .fixed 6 0, .fixed 7 0, .fixed 8 0, .fixed 9 0, .fixed 10 0] (.witness 0 0)]

/-- The ROM is sound in every system that gives its bus the meaning `romChannel prog`: row `r`
pushes the program's row `r`, whatever its multiplicity. -/
theorem romAir_soundness (prog : Program) (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) :
    (romAir prog).Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, romAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_rom rfl rfl
    intro _
    refine ⟨i, hi, ?_⟩
    simp [romChannel, Air.env, rowAt_zero (show i < prog.size from hi)]
    refine ⟨?_, ?_, ?_⟩ <;> norm_cast
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, romAir] at hx
  · intros
    trivial

/-- The ROM as a formal AIR of any system that gives its bus the meaning `romChannel prog`. -/
def romFormal (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) : FormalAir (ZMod p) channels where
  air := romAir prog
  soundness rank _ := romAir_soundness prog channels rank h_rom

end Zisk
