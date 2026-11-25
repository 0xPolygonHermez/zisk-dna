import Mathlib.Tactic.IntervalCases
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
airtemplate Rom(const int N = 2**21) {
    col cached line;                   // the address of the instruction
    col cached a_offset_imm0, a_imm1;  // the immediate `a`, in two 32-bit limbs; the low one is also
                                       // byte address `a` is read from
    col cached b_offset_imm0, b_imm1;  // the same for `b`; on an indirect load of `b`, its signed
                                       // offset from `a`
    col cached ind_width;              // the bytes of an indirect load or store: 1, 2, 4 or 8
    col cached op;                     // the operation of the instruction
    col cached store_offset;           // the byte address the result is stored to, or, on an indirect
                                       // store, its signed offset from `a`
    col cached jmp_offset1;            // the first jump offset of the instruction
    col cached jmp_offset2;            // the second jump offset of the instruction
    col cached flags;                  // the packed flags of the instruction

    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [line, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
        store_offset, jmp_offset1, jmp_offset2, flags], mul: multiplicity);
}
```

The program is not part of the AIR: its columns are cached, committed once per program
(`Program.romCommitment`), so the AIR is the same for every program. On an instance that opens
the commitment of `prog`, every row proves an instruction of `prog` (`romAir_soundness`).

## Differences from ZisK

* ZisK declares the ROM's columns as custom-commit columns (`commit stage(0) public(rom_root) rom;
  col rom …`); we write them `col cached`, as the model calls them.
* ZisK's ROM also has data rows (`is_data = 1`), which initialize the ROM data region of memory
  through `mem_op`. The model has no ROM data region, so the ROM holds code only.
* The ROM has no `stack_enabled` columns, and its rows past the program repeat the first row.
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
  /-- The program has an instruction: the ROM's rows past the program repeat the first. -/
  size : 0 < prog.size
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

/-- The rows of the ROM: the most instructions a program may have. -/
def ROM_ROWS : ℕ := 2 ^ 21

/-- Column `j` of the ROM at row `r` of `prog`, in the order of the lookup: the address, the
immediate `a` in two limbs, `b`'s low limb or offset and high limb, the width, the operation, the
store offset, the two jump offsets and the flags. -/
def Program.romValue (prog : Program) (j r : ℕ) : ℤ :=
  match j with
  | 0 => prog.addr r
  | 1 => ((prog.instr r).aImm % 2 ^ 32 : ℕ)
  | 2 => ((prog.instr r).aImm / 2 ^ 32 : ℕ)
  | 3 => (prog.instr r).bOffset0
  | 4 => ((prog.instr r).bImm / 2 ^ 32 : ℕ)
  | 5 => (prog.instr r).indWidth
  | 6 => (prog.instr r).op
  | 7 => (prog.instr r).storeOffset0
  | 8 => (prog.instr r).jmp1
  | 9 => (prog.instr r).jmp2
  | 10 => (prog.instr r).flags
  | _ => 0

/-- The commitment of `prog`'s ROM: column `j` at row `r` is column `j` of `prog` at that row,
and the rows past the program repeat its first row. -/
def Program.romCommitment (prog : Program) : Commitment :=
  fun j r => prog.romValue j (if r < prog.size then r else 0)

/-- The ROM: its 11 columns are cached, and the AIR is the same for every program. -/
def romAir : Air where
  name := "Rom"
  N := ROM_ROWS
  witness := ["multiplicity"]
  cached := [⟨"line", 0⟩, ⟨"a_offset_imm0", 1⟩, ⟨"a_imm1", 2⟩, ⟨"b_offset_imm0", 3⟩,
    ⟨"b_imm1", 4⟩, ⟨"ind_width", 5⟩, ⟨"op", 6⟩, ⟨"store_offset", 7⟩, ⟨"jmp_offset1", 8⟩,
    ⟨"jmp_offset2", 9⟩, ⟨"flags", 10⟩]
  busTerms := [lookupProves ROM_BUS_ID [.cached 0 0, .cached 1 0, .cached 2 0, .cached 3 0,
    .cached 4 0, .cached 5 0, .cached 6 0, .cached 7 0, .cached 8 0, .cached 9 0, .cached 10 0]
    (.witness 0 0)]

/-- The ROM is sound for every system that gives its bus the meaning `romChannel prog`:
every row pushes an instruction of `prog`, whatever its multiplicity. -/
theorem romAir_soundness (prog : Program) (hsize : 0 < prog.size) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p)) (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) :
    romAir.Soundness channels rank (fun _ _ => True) prog.romCommitment := by
  intro publics inst _ hopens
  refine ⟨fun x hx _ => ?_, fun _ => trivial⟩
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hx
  · simp only [romAir, List.mem_singleton] at ht
    subst ht
    apply BusTerm.proves_requirements h_rom rfl rfl
    intro _
    -- the row of the program that row `i` holds
    refine ⟨if i < prog.size then i else 0, by split <;> omega, ?_⟩
    -- cached column `j` on row `i` opens the commitment: column `j` of the program at that row
    have c (j : ℕ) (hj : j < 11) : (Expr.cached j 0).eval (romAir.env publics inst) i =
        (prog.romValue j (if i < prog.size then i else 0) : ZMod p) := by
      simp only [Expr.eval_cached, Air.env, rowAt_zero hi]
      have := hopens j (by simpa [romAir] using hj) i hi
      interval_cases j <;> exact this
    simp only [romChannel, BusTerm.msgOn, lookupProves, List.map_cons, List.map_nil]
    simp only [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num), c 3 (by norm_num),
      c 4 (by norm_num), c 5 (by norm_num), c 6 (by norm_num), c 7 (by norm_num),
      c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num)]
    simp only [Program.romValue, Int.cast_natCast]
    simp
  · simp only [romAir, List.mem_singleton] at ht
    subst ht
    simp at hs

/-- The ROM as a formal AIR of any system that gives its bus the meaning `romChannel prog` and
holds the commitment of `prog`. -/
def romFormal (prog : Program) (hsize : 0 < prog.size) (channels : Channels (ZMod p))
    (commitment : Commitment) (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_commit : commitment = prog.romCommitment) : FormalAir (ZMod p) channels commitment where
  air := romAir
  soundness rank _ := h_commit ▸ romAir_soundness prog hsize channels rank h_rom

end Zisk
