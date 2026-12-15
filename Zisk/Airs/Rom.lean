import Mathlib.Tactic.IntervalCases
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.OperationBus
import Zisk.Airs.Mem.Mem
import PilLean.Utils.ZMod

/-!
# The ROM

The ZisK ROM: the program, as a table of instructions at their addresses, which Main looks
up by program counter, and of its data, which the ROM writes into memory before the run.

```pil
// Rom: Rom(N: 2**22, stack_enabled: 0)
airtemplate Rom(const int N = 2**22, int stack_enabled = 0) {
                                       // CODE (is_data = 0)          DATA (is_data = 1)
    col cached is_data;
    col cached line;                   // the address of the instruction
    col cached a_offset_imm0, a_imm1;  // the immediate `a`, in two 32-bit limbs; or the byte address
                                       // `a` is read from, whole (33 bits), and 0
    col cached b_offset_imm0, b_imm1;  // the same for `b`; on an indirect load of `b`, its signed
                                       // offset from `a`, and 0
    col cached ind_width;              // the bytes of an indirect load or store: 1, 2, 4 or 8
    col cached op;                     // the operation of the instruction
    col cached store_offset;           // the byte address the result is stored to, or, on an indirect
                                       // store, its signed offset from `a`
    col cached jmp_offset1;            // the first jump offset of the instruction
    col cached jmp_offset2;            // the second jump offset of the instruction
    col cached flags;                  // the packed flags of the instruction

    // On a data row: `line` is the byte address of its four words, `a_offset_imm0, a_imm1`,
    // `b_offset_imm0, b_imm1`, `ind_width, op` and `store_offset, jmp_offset1` the words, in 32-bit
    // limbs, and `flags` the operation that writes them: MEMORY_ROM_INIT_OP for read-only data,
    // MEMORY_STORE_OP for the RAM's.

    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [line, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
        store_offset, jmp_offset1, jmp_offset2, flags], mul: multiplicity);

    is_data * multiplicity === 0; // data rows don't use rom program lines multiplicity.

    mem_op(op: flags, mem_step: MEMORY_INIT_STEP, addr: line, value: [a_offset_imm0, a_imm1], sel: is_data);
    mem_op(op: flags, mem_step: MEMORY_INIT_STEP, addr: line + 8, value: [b_offset_imm0, b_imm1], sel: is_data);
    mem_op(op: flags, mem_step: MEMORY_INIT_STEP, addr: line + 16, value: [ind_width, op], sel: is_data);
    mem_op(op: flags, mem_step: MEMORY_INIT_STEP, addr: line + 24, value: [store_offset, jmp_offset1], sel: is_data);
}
```

The program is not part of the AIR: its columns are cached, filled in by the prover and committed
once per program (`Program.romCommitment`), so the AIR is the same for every program. On an instance
whose cached columns open the commitment of the program, every row it pushes is an instruction of it
(`romAir_soundness`), and it pulls from the memory bus the initializations of the program's data, at
the store of the first step (`Program.dataMsgs`).

The `op` column holds the operation of the instruction, but `COPYB` for the free-input calls
(`Instr.romOp`), as ZisK's ROM builder writes them: they run as `COPYB`. `HALT` is held as itself,
and Main's constraints admit no row of it.

## Differences from ZisK

* ZisK declares the ROM's columns as custom-commit columns (`commit stage(0) public(rom_root) rom;
  col rom …`); we write them `col cached`, as the model calls them.
* The ROM has no `stack_enabled` columns.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-! ## Instructions in the ROM -/

/-- `a_offset_imm0`: the low limb of the immediate `a`, or else the whole of `aImm`: the address
`a` is read from, or its register. -/
def Instr.aOffset0 (ins : Instr) : ℕ := if ins.aSrcImm then ins.aImm % 2 ^ 32 else ins.aImm

/-- `a_imm1`: the high limb of the immediate `a`, or else 0. -/
def Instr.aImm1 (ins : Instr) : ℕ := if ins.aSrcImm then ins.aImm / 2 ^ 32 else 0

/-- `b_offset_imm0`: the signed offset of an indirect load, the low limb of the immediate `b`, or
else the whole of `bImm`: the address `b` is read from, or its register. -/
def Instr.bOffset0 (ins : Instr) : ℤ :=
  if ins.bSrcInd then ins.bIndOffset
  else if ins.bSrcImm then ((ins.bImm % 2 ^ 32 : ℕ) : ℤ) else (ins.bImm : ℤ)

/-- `b_imm1`: the high limb of the immediate `b`, or else 0. -/
def Instr.bImm1 (ins : Instr) : ℕ := if ins.bSrcImm then ins.bImm / 2 ^ 32 else 0

/-- The byte address the result is stored to, or its signed offset on an indirect store. -/
def Instr.storeOffset0 (ins : Instr) : ℤ :=
  if ins.storeInd then ins.storeIndOffset else (ins.storeOffset : ℤ)

/-- The packed instruction's flags. -/
def Instr.flags (ins : Instr) : ℕ :=
  1 + 2 * ins.aSrcImm.toNat + 2 ^ 2 * ins.aSrcMem.toNat + 2 ^ 4 * ins.bSrcImm.toNat +
    2 ^ 5 * ins.bSrcMem.toNat + 2 ^ 6 * ins.external.toNat + 2 ^ 7 * ins.storePc.toNat +
    2 ^ 8 * ins.storeMem.toNat + 2 ^ 9 * ins.storeInd.toNat + 2 ^ 10 * ins.setPc.toNat +
    2 ^ 11 * ins.m32.toNat + 2 ^ 12 * ins.bSrcInd.toNat + 2 ^ 13 * ins.aSrcReg.toNat +
    2 ^ 14 * ins.bSrcReg.toNat + 2 ^ 15 * ins.storeReg.toNat

variable {p : ℕ}

/-- The operation the ROM holds for the instruction. -/
def Instr.romOp (ins : Instr) : ℕ :=
  if ins.op = OP_FCALL_PARAM ∨ ins.op = OP_FCALL ∨ ins.op = OP_FCALL_GET then OP_COPYB else ins.op

/-- An operation an instruction may run is held as itself. -/
lemma Instr.romOp_of_mem {ins : Instr} (h : ins.op ∈ instructionOps) : ins.romOp = ins.op := by
  unfold Instr.romOp
  split_ifs with h'
  · exfalso
    rcases h' with h' | h' | h' <;> rw [h'] at h <;> revert h <;> decide
  · rfl

/-- An operation the machine runs itself is held as `FLAG`, as `COPYB` (the free-input calls too),
or as `HALT`. -/
lemma Instr.romOp_main {ins : Instr} (h : ins.op ∈ mainOps) :
    (ins.romOp = OP_FLAG ∧ ins.op = OP_FLAG) ∨ (ins.romOp = OP_COPYB ∧ ins.op ≠ OP_FLAG) ∨
      (ins.romOp = OP_HALT ∧ ins.op = OP_HALT) := by
  simp only [mainOps, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold Instr.romOp
  rcases h with h | h | h | h | h | h <;> simp [h, opcodes]

/-- Messages of the ROM of `prog`: a row of the program. -/
def romChannel (prog : Program) : Channel (ZMod p) where
  name := "rom"
  arity := 11
  Predicate _ v := ∃ r < prog.size, v[0] = (prog.addr r : ZMod p) ∧
    v[1] = ((prog.instr r).aOffset0 : ZMod p) ∧ v[2] = ((prog.instr r).aImm1 : ZMod p) ∧
    v[3] = ((prog.instr r).bOffset0 : ZMod p) ∧ v[4] = ((prog.instr r).bImm1 : ZMod p) ∧
    v[5] = ((prog.instr r).indWidth : ZMod p) ∧
    v[6] = ((prog.instr r).romOp : ZMod p) ∧ v[7] = ((prog.instr r).storeOffset0 : ZMod p) ∧
    v[8] = ((prog.instr r).jmp1 : ZMod p) ∧ v[9] = ((prog.instr r).jmp2 : ZMod p) ∧
    v[10] = ((prog.instr r).flags : ZMod p)

/-- A 64-bit immediate, split in two 32-bit limbs, is what they stand for. -/
lemma limbs_split [NeZero p] (hp : 2 ^ 32 < p) {n : ℕ} (hn : n < 2 ^ 64) :
    limbs ((n % 2 ^ 32 : ℕ) : ZMod p) ((n / 2 ^ 32 : ℕ) : ZMod p) = n ∧
      ((n % 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 ∧ ((n / 2 ^ 32 : ℕ) : ZMod p).val < 2 ^ 32 := by
  have hlo : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hhi : n / 2 ^ 32 < 2 ^ 32 := by omega
  rw [limbs, val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)]
  exact ⟨Nat.mod_add_div n (2 ^ 32), hlo, hhi⟩

/-- Unpacking `rom_flags`: boolean flags packed one per bit are the instruction's flags, and
`is_precompiled` (`x15`) is 0. -/
lemma Instr.flags_decode [Fact p.Prime] (hp : 2 ^ 16 < p) (ins : Instr)
    {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ZMod p}
    (h1 : x1 * (1 - x1) = 0) (h2 : x2 * (1 - x2) = 0) (h3 : x3 * (1 - x3) = 0)
    (h4 : x4 * (1 - x4) = 0) (h5 : x5 * (1 - x5) = 0) (h6 : x6 * (1 - x6) = 0)
    (h7 : x7 * (1 - x7) = 0) (h8 : x8 * (1 - x8) = 0) (h9 : x9 * (1 - x9) = 0)
    (h10 : x10 * (1 - x10) = 0) (h11 : x11 * (1 - x11) = 0) (h12 : x12 * (1 - x12) = 0)
    (h13 : x13 * (1 - x13) = 0) (h14 : x14 * (1 - x14) = 0) (h15 : x15 * (1 - x15) = 0)
    (h : 1 + 2 * x1 + 4 * x2 + 8 * x15 + 16 * x3 + 32 * x4 + 64 * x5 + 128 * x13 + 256 * x6 +
      512 * x8 + 1024 * x7 + 2048 * x14 + 4096 * x9 + 8192 * x10 + 16384 * x11 + 32768 * x12 =
        (ins.flags : ZMod p)) :
    x1 = (ins.aSrcImm.toNat : ZMod p) ∧
      x2 = (ins.aSrcMem.toNat : ZMod p) ∧
      x3 = (ins.bSrcImm.toNat : ZMod p) ∧
      x4 = (ins.bSrcMem.toNat : ZMod p) ∧
      x5 = (ins.external.toNat : ZMod p) ∧
      x6 = (ins.storeMem.toNat : ZMod p) ∧
      x7 = (ins.setPc.toNat : ZMod p) ∧
      x8 = (ins.storeInd.toNat : ZMod p) ∧
      x9 = (ins.bSrcInd.toNat : ZMod p) ∧
      x10 = (ins.aSrcReg.toNat : ZMod p) ∧
      x11 = (ins.bSrcReg.toNat : ZMod p) ∧
      x12 = (ins.storeReg.toNat : ZMod p) ∧
      x13 = (ins.storePc.toNat : ZMod p) ∧
      x14 = (ins.m32.toNat : ZMod p) ∧
      x15 = 0 := by
  have b1 := val_le_one_of_bool h1
  have b2 := val_le_one_of_bool h2
  have b3 := val_le_one_of_bool h3
  have b4 := val_le_one_of_bool h4
  have b5 := val_le_one_of_bool h5
  have b6 := val_le_one_of_bool h6
  have b7 := val_le_one_of_bool h7
  have b8 := val_le_one_of_bool h8
  have b9 := val_le_one_of_bool h9
  have b10 := val_le_one_of_bool h10
  have b11 := val_le_one_of_bool h11
  have b12 := val_le_one_of_bool h12
  have b13 := val_le_one_of_bool h13
  have b14 := val_le_one_of_bool h14
  have b15 := val_le_one_of_bool h15
  have t1 := Bool.toNat_le ins.aSrcImm
  have t2 := Bool.toNat_le ins.aSrcMem
  have t3 := Bool.toNat_le ins.bSrcImm
  have t4 := Bool.toNat_le ins.bSrcMem
  have t5 := Bool.toNat_le ins.external
  have t6 := Bool.toNat_le ins.storeMem
  have t7 := Bool.toNat_le ins.setPc
  have t8 := Bool.toNat_le ins.storeInd
  have t9 := Bool.toNat_le ins.bSrcInd
  have t10 := Bool.toNat_le ins.aSrcReg
  have t11 := Bool.toNat_le ins.bSrcReg
  have t12 := Bool.toNat_le ins.storeReg
  have t13 := Bool.toNat_le ins.storePc
  have t14 := Bool.toNat_le ins.m32
  -- as numbers, both sides are below `2¹⁶`
  have hm : 1 + 2 * x1.val + 4 * x2.val + 8 * x15.val + 16 * x3.val + 32 * x4.val + 64 * x5.val +
      128 * x13.val + 256 * x6.val + 512 * x8.val + 1024 * x7.val + 2048 * x14.val +
      4096 * x9.val + 8192 * x10.val + 16384 * x11.val + 32768 * x12.val < p := by omega
  have hn : ins.flags < p := by unfold Instr.flags; omega
  have e : 1 + 2 * x1.val + 4 * x2.val + 8 * x15.val + 16 * x3.val + 32 * x4.val + 64 * x5.val +
      128 * x13.val + 256 * x6.val + 512 * x8.val + 1024 * x7.val + 2048 * x14.val +
      4096 * x9.val + 8192 * x10.val + 16384 * x11.val + 32768 * x12.val = ins.flags := by
    refine natCast_inj hm hn ?_
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact h
  -- and a number has only one binary representation
  unfold Instr.flags at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val x1, show x1.val = ins.aSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x2, show x2.val = ins.aSrcMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x3, show x3.val = ins.bSrcImm.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x4, show x4.val = ins.bSrcMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x5, show x5.val = ins.external.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x6, show x6.val = ins.storeMem.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x7, show x7.val = ins.setPc.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x8, show x8.val = ins.storeInd.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x9, show x9.val = ins.bSrcInd.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x10, show x10.val = ins.aSrcReg.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x11, show x11.val = ins.bSrcReg.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x12, show x12.val = ins.storeReg.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x13, show x13.val = ins.storePc.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x14, show x14.val = ins.m32.toNat by omega]
  · rw [← ZMod.natCast_zmod_val x15, show x15.val = 0 by omega, Nat.cast_zero]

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
      aImm0.eval env i = ((prog.instr r).aOffset0 : ZMod p) ∧
      aImm1.eval env i = ((prog.instr r).aImm1 : ZMod p) ∧
      bImm0.eval env i = ((prog.instr r).bOffset0 : ZMod p) ∧
      bImm1.eval env i = ((prog.instr r).bImm1 : ZMod p) ∧
      width.eval env i = ((prog.instr r).indWidth : ZMod p) ∧
      op.eval env i = ((prog.instr r).romOp : ZMod p) ∧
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

/-- The rows of the ROM. -/
def ROM_ROWS : ℕ := MAX_PROGRAM_ROWS

/-- Column `j` of the ROM row of the instruction `ins` at `addr`, in the order of the lookup: the
address, the immediate `a` in two limbs, `b`'s low limb or offset and high limb, the width, the
operation, the store offset, the two jump offsets and the flags. -/
def Instr.romValue (ins : Instr) (addr j : ℕ) : ℤ :=
  match j with
  | 0 => addr
  | 1 => ins.aOffset0
  | 2 => ins.aImm1
  | 3 => ins.bOffset0
  | 4 => ins.bImm1
  | 5 => ins.indWidth
  | 6 => ins.romOp
  | 7 => ins.storeOffset0
  | 8 => ins.jmp1
  | 9 => ins.jmp2
  | 10 => ins.flags
  | _ => 0

/-- The operation that writes a data row into memory: an initialization of the ROM's data, or a
store into the RAM. -/
def DataRow.op (d : DataRow) : ℕ := if d.rom then MEMORY_ROM_INIT_OP else MEMORY_STORE_OP

/-- Column `j` of the ROM row of the data row `d`: its address, its four words in 32-bit limbs, 0,
the operation that writes it, and `is_data`, 1. -/
def DataRow.romValue (d : DataRow) (j : ℕ) : ℤ :=
  match j with
  | 0 => d.addr
  | 1 => (d.w0 % 2 ^ 32 : ℕ)
  | 2 => (d.w0 / 2 ^ 32 : ℕ)
  | 3 => (d.w1 % 2 ^ 32 : ℕ)
  | 4 => (d.w1 / 2 ^ 32 : ℕ)
  | 5 => (d.w2 % 2 ^ 32 : ℕ)
  | 6 => (d.w2 / 2 ^ 32 : ℕ)
  | 7 => (d.w3 % 2 ^ 32 : ℕ)
  | 8 => (d.w3 / 2 ^ 32 : ℕ)
  | 10 => d.op
  | 11 => 1
  | _ => 0

/-- Column `j` of the ROM at row `r` of `prog`: its instructions, then its data rows. -/
def Program.romValue (prog : Program) (j r : ℕ) : ℤ :=
  if r < prog.size then (prog.instr r).romValue (prog.addr r) j
  else match prog.data[r - prog.size]? with
    | some d => d.romValue j
    | none => 0

/-- The commitment of `prog`'s ROM. -/
def Program.romCommitment (prog : Program) : Commitment :=
  fun j r => prog.romValue j (if r < prog.size + prog.data.length then r else 0)

/-- The message on the memory bus of a word of data `(a, v)` of the data row `d`, written at the
store of the first step: `[op, a, MEMORY_INIT_STEP, 8, ...v]`. -/
def DataRow.wordMsg (d : DataRow) (w : ℕ × ℕ) : Array (ZMod p) :=
  #[(d.op : ZMod p), (w.1 : ZMod p), (MEMORY_INIT_STEP : ZMod p), 8, ((w.2 % 2 ^ 32 : ℕ) : ZMod p),
    ((w.2 / 2 ^ 32 : ℕ) : ZMod p)]

/-- The messages the ROM of `prog` pulls from the memory bus. -/
def Program.dataMsgs (prog : Program) : List (Array (ZMod p)) :=
  prog.data.flatMap fun d => d.words.map d.wordMsg

namespace Rom

/-- Cached column `is_data`: `1` on a data row. -/
def isData : Expr := .cached 11 0

/-- `is_data * multiplicity === 0`: a data row answers no lookup. -/
def dataNoLookup : Expr := .sub (.mul isData (.witness 0 0)) (.const 0)

/-- `mem_op(op: flags, mem_step: MEMORY_INIT_STEP, addr: line + 8k, value: [limbs of word k],
sel: is_data)`: a data row assumes the write of its word `k` on the memory bus. -/
def initWord (k : ℕ) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID [.cached 10 0, .add (.cached 0 0) (.const (8 * k)),
    .const MEMORY_INIT_STEP, .const 8, .cached (1 + 2 * k) 0, .cached (2 + 2 * k) 0] isData

/-- `lookup_proves(ROM_BUS_ID, [line, …, flags], mul: multiplicity)` -/
def proveRow : BusTerm :=
  lookupProves ROM_BUS_ID [.cached 0 0, .cached 1 0, .cached 2 0, .cached 3 0,
    .cached 4 0, .cached 5 0, .cached 6 0, .cached 7 0, .cached 8 0, .cached 9 0, .cached 10 0]
    (.witness 0 0)

end Rom

open Rom in
/-- The ROM: its 12 columns are cached, and the AIR is the same for every program. -/
def romAir : Air where
  name := "Rom"
  N := ROM_ROWS
  witness := ["multiplicity"]
  cached := [⟨"line", 0⟩, ⟨"a_offset_imm0", 1⟩, ⟨"a_imm1", 2⟩, ⟨"b_offset_imm0", 3⟩,
    ⟨"b_imm1", 4⟩, ⟨"ind_width", 5⟩, ⟨"op", 6⟩, ⟨"store_offset", 7⟩, ⟨"jmp_offset1", 8⟩,
    ⟨"jmp_offset2", 9⟩, ⟨"flags", 10⟩, ⟨"is_data", 11⟩]
  constraints := [dataNoLookup]
  busTerms := [proveRow, initWord 0, initWord 1, initWord 2, initWord 3]

/-- On an instance, cached column `j` on row `i` is column `j` of `prog` at that row. -/
lemma rom_cached {prog : Program} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hopens : romAir.Opens prog.romCommitment inst) {j i : ℕ} (hj : j < 12) (hi : i < ROM_ROWS) :
    (Expr.cached j 0).eval (romAir.env publics inst) i =
      (prog.romValue j (if i < prog.size + prog.data.length then i else 0) : ZMod p) := by
  have hi' : i < romAir.N := hi
  simp only [Expr.eval_cached, Air.env, rowAt_zero hi']
  have := hopens j (by simpa [romAir] using hj) i hi'
  interval_cases j <;> exact this

/-- On an instance, `is_data` is 1 on the data rows, and 0 on the others. -/
lemma rom_isData {prog : Program} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hsize : 0 < prog.size) (hopens : romAir.Opens prog.romCommitment inst) {i : ℕ}
    (hi : i < ROM_ROWS) :
    Rom.isData.eval (romAir.env publics inst) i =
      if prog.size ≤ i ∧ i < prog.size + prog.data.length then 1 else 0 := by
  rw [Rom.isData, rom_cached hopens (by norm_num) hi]
  by_cases h2 : i < prog.size + prog.data.length
  · simp only [h2, ↓reduceIte]
    by_cases h1 : i < prog.size
    · simp [Program.romValue, h1, Instr.romValue, show ¬ prog.size ≤ i by omega]
    · have hlt : i - prog.size < prog.data.length := by omega
      simp [Program.romValue, h1, List.getElem?_eq_getElem hlt, DataRow.romValue,
        show prog.size ≤ i by omega]
  · simp [h2, Program.romValue, hsize, Instr.romValue]

/-- The ROM is sound for every system that gives its bus the meaning `romChannel prog`, and the
memory bus none: every row it pushes is an instruction of `prog`, whatever its multiplicity, and a
data row pushes none. -/
theorem romAir_soundness [Fact p.Prime] (prog : Program) (hsize : 0 < prog.size)
    (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) :
    romAir.Soundness channels rank (fun _ _ => True) prog.romCommitment := by
  intro publics inst hc hopens
  refine ⟨fun x hx _ => ?_, fun _ => trivial⟩
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hx
  · simp only [romAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals try exact BusTerm.counted_requirements h_mem
    apply BusTerm.proves_requirements h_rom rfl rfl
    intro hm
    -- a row with a multiplicity is not a data row: an instruction, or the first row
    have hi' : i < ROM_ROWS := hi
    have hcode : ¬ (prog.size ≤ i ∧ i < prog.size + prog.data.length) := by
      intro hd
      have e := hc Rom.dataNoLookup (by simp [romAir]) i hi
      simp only [Rom.dataNoLookup, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_zero,
        sub_zero, rom_isData hsize hopens hi', hd, and_self, ↓reduceIte, one_mul] at e
      exact hm (by simpa [Rom.proveRow, lookupProves] using e)
    refine ⟨if i < prog.size then i else 0, by split <;> omega, ?_⟩
    have hrow : (if i < prog.size + prog.data.length then i else 0) =
        if i < prog.size then i else 0 := by split_ifs <;> omega
    have c (j : ℕ) (hj : j < 12) := rom_cached (publics := publics) hopens hj hi'
    simp only [romChannel, BusTerm.msgOn, Rom.proveRow, lookupProves, List.map_cons,
      List.map_nil]
    simp only [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num), c 3 (by norm_num),
      c 4 (by norm_num), c 5 (by norm_num), c 6 (by norm_num), c 7 (by norm_num),
      c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num), hrow]
    have hr : (if i < prog.size then i else 0) < prog.size := by split <;> omega
    simp only [Program.romValue, hr, ↓reduceIte, Instr.romValue, Int.cast_natCast]
    simp
  · simp only [romAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp [Rom.proveRow, Rom.initWord] at hs


/-! ## What the ROM Pulls

The memory bus carries no predicate: the system counts its messages. On it, an instance of the ROM
that opens the commitment of `prog` pulls the words of `prog`'s data, four per data row, each
written at the store of the first step (`Program.dataMsgs`), and pushes nothing.
-/

/-- The flattening over consecutive indices from `s` of the images of a list's elements is the
flattening over the list. -/
lemma flatMap_range'_eq {α β : Type} (l : List α) (f : α → List β) (g : ℕ → List β) (s : ℕ)
    (h : ∀ j (hj : j < l.length), g (s + j) = f l[j]) :
    (List.range' s l.length).flatMap g = l.flatMap f := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, List.range'_succ, List.flatMap_cons]
    rw [show g s = f a from h 0 (by simp), ih (s + 1) fun j hj => by
      rw [show s + 1 + j = s + (j + 1) by omega]; exact h (j + 1) (by simpa using hj)]

section
variable [Fact p.Prime]

/-- On a data row of an instanc, the assumption of word `k`
is the write of that word of the data row. -/
lemma rom_initWord {prog : Program} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hopens : romAir.Opens prog.romCommitment inst) {i : ℕ} (hi : i < ROM_ROWS)
    (h1 : prog.size ≤ i) (h2 : i < prog.size + prog.data.length) {k : ℕ} (hk : k < 4) :
    ((Rom.initWord k).eval (romAir.env publics inst) i).msg =
      (prog.data[i - prog.size]'(by omega)).wordMsg
        ((prog.data[i - prog.size]'(by omega)).words[k]'(by simp [DataRow.words]; omega)) := by
  have c (j : ℕ) (hj : j < 12) := rom_cached (publics := publics) hopens hj hi
  have hrow : (if i < prog.size + prog.data.length then i else 0) = i := by simp [h2]
  have hd : prog.data[i - prog.size]? = some (prog.data[i - prog.size]'(by omega)) :=
    List.getElem?_eq_getElem _
  simp only [hrow, Program.romValue, show ¬ i < prog.size by omega, ↓reduceIte, hd] at c
  interval_cases k <;>
    simp [BusTerm.eval, Rom.initWord, permutationAssumes, c 0 (by norm_num), c 1 (by norm_num),
      c 2 (by norm_num), c 3 (by norm_num), c 4 (by norm_num), c 5 (by norm_num),
      c 6 (by norm_num), c 7 (by norm_num), c 8 (by norm_num), c 10 (by norm_num),
      DataRow.romValue, DataRow.wordMsg, DataRow.words] <;> refine ⟨?_, ?_⟩ <;> norm_cast

omit [Fact p.Prime] in
/-- The interactions of row `i` of the ROM on the memory bus: the assumptions of its four words,
with multiplicity `-is_data`. -/
lemma rom_rowInteractions (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) (i : ℕ) :
    romAir.rowInteractions publics inst i =
      (Rom.proveRow.eval (romAir.env publics inst) i) ::
        (List.range 4).map fun k => (Rom.initWord k).eval (romAir.env publics inst) i := by
  simp [Air.rowInteractions, Air.rowTerms, romAir, Rom.proveRow, Rom.initWord, List.range_succ]

omit [Fact p.Prime] in
/-- The ROM's interactions once per instance: none. -/
lemma rom_instanceInteractions (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    romAir.instanceInteractions publics inst = [] := by
  simp [Air.instanceInteractions, Air.instanceTerms, romAir, Rom.proveRow, Rom.initWord]

/-- On the memory bus, an instance of the ROM that opens the commitment of a valid `prog` has
multiplicities `0` and `-1` only, pushes nothing, and pulls the words of `prog`'s data. -/
lemma romAir_ledger {prog : Program} (hsize : 0 < prog.size)
    (hrows : prog.size + prog.data.length ≤ ROM_ROWS) (hp : 2 < p) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)} (hopens : romAir.Opens prog.romCommitment inst) :
    UnitMultsOn MEMORY_BUS_ID (romAir.interactions publics inst) ∧
    (pushesOn MEMORY_BUS_ID (romAir.interactions publics inst)).Perm [] ∧
    (pullsOn MEMORY_BUS_ID (romAir.interactions publics inst)).Perm prog.dataMsgs := by
  have one_ne := one_ne_neg_one (p := p) hp
  have hrom : ROM_BUS_ID ≠ MEMORY_BUS_ID := by decide
  -- the multiplicity of a word's assumption: `-is_data`, which is 0 or 1
  have mult (i : ℕ) (hi : i < ROM_ROWS) (k : ℕ) :
      ((Rom.initWord k).eval (romAir.env publics inst) i).mult =
        -(if prog.size ≤ i ∧ i < prog.size + prog.data.length then 1 else 0) := by
    simp only [BusTerm.eval, Rom.initWord, permutationAssumes, BusKind.sign, Rom.isData]
    rw [← Rom.isData, rom_isData hsize hopens hi]
    split_ifs <;> simp
  have bus (i k : ℕ) : ((Rom.initWord k).eval (romAir.env publics inst) i).busId = MEMORY_BUS_ID :=
    rfl
  have rbus (i : ℕ) : (Rom.proveRow.eval (romAir.env publics inst) i).busId = ROM_BUS_ID := rfl
  have rbus' : Rom.proveRow.busId = ROM_BUS_ID := rfl
  have ibus (k : ℕ) : (Rom.initWord k).busId = MEMORY_BUS_ID := rfl
  -- the interactions on the memory bus are the assumptions of the words of a row
  have hmem (x : Interaction (ZMod p)) (hx : x ∈ romAir.interactions publics inst)
      (hb : x.busId = MEMORY_BUS_ID) :
      ∃ i < ROM_ROWS, ∃ k, x = (Rom.initWord k).eval (romAir.env publics inst) i := by
    simp only [Air.interactions, rom_instanceInteractions, List.append_nil, List.mem_flatMap,
      List.mem_range, rom_rowInteractions, List.mem_cons, List.mem_map] at hx
    obtain ⟨i, hi, rfl | ⟨k, -, rfl⟩⟩ := hx
    · exact absurd (rbus i ▸ hb) hrom
    · exact ⟨i, hi, k, rfl⟩
  -- what row `i` pulls: its four words, if it is a data row
  have hrowPulls (i : ℕ) (hi : i < ROM_ROWS) :
      pullsOn MEMORY_BUS_ID (romAir.rowInteractions publics inst i) =
        if h : prog.size ≤ i ∧ i < prog.size + prog.data.length then
          (prog.data[i - prog.size]'(by omega)).words.map
            (prog.data[i - prog.size]'(by omega)).wordMsg
        else [] := by
    simp only [pullsOn]
    split_ifs with h
    · have e : (List.range 4).map (fun k => ((Rom.initWord k).eval (romAir.env publics inst) i).msg) =
          (prog.data[i - prog.size]'(by omega)).words.map
            (prog.data[i - prog.size]'(by omega)).wordMsg := by
        refine List.ext_getElem (by simp [DataRow.words]) fun k hk _ => ?_
        simp only [List.length_map, List.length_range] at hk
        simp only [List.getElem_map, List.getElem_range]
        exact rom_initWord hopens hi h.1 h.2 hk
      rw [← e, rom_rowInteractions, List.filter_cons_of_neg (by simp [rbus', hrom]),
        List.filter_eq_self.2, List.map_map]
      · rfl
      · intro x hx
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        simp [ibus, mult i hi, h]
    · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff, rom_rowInteractions]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [rbus', hrom]
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        simp [mult i hi, h]
  refine ⟨fun x hx hb => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, k, rfl⟩ := hmem x hx hb
    rw [mult i hi]
    split_ifs <;> simp
  · rw [List.perm_nil, pushesOn, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x hx hc
    simp only [decide_eq_true_eq] at hc
    obtain ⟨i, hi, k, rfl⟩ := hmem x hx hc.1
    have h01 : ((Rom.initWord k).eval (romAir.env publics inst) i).mult = 0 ∨
        ((Rom.initWord k).eval (romAir.env publics inst) i).mult = -1 := by
      rw [mult i hi]; split_ifs <;> simp
    rcases h01 with h | h <;> rw [h] at hc
    · exact zero_ne_one hc.2
    · exact one_ne hc.2.symm
  · -- the data rows, between the instructions and the rows past the program
    rw [Air.interactions, rom_instanceInteractions, List.append_nil, pullsOn_flatMap]
    have hsplit : List.range romAir.N = List.range' 0 prog.size ++
        (List.range' prog.size prog.data.length ++
          List.range' (prog.size + prog.data.length) (ROM_ROWS - prog.size - prog.data.length)) := by
      have hN : romAir.N = prog.size + (prog.data.length +
          (ROM_ROWS - prog.size - prog.data.length)) := by
        simp only [romAir]; omega
      rw [hN, List.range_eq_range', ← List.range'_append_1, ← List.range'_append_1]
      simp
    rw [hsplit, List.flatMap_append, List.flatMap_append]
    have zero : ∀ l : List ℕ, (∀ i ∈ l, i < ROM_ROWS ∧
        ¬ (prog.size ≤ i ∧ i < prog.size + prog.data.length)) →
        l.flatMap (fun i => pullsOn MEMORY_BUS_ID (romAir.rowInteractions publics inst i)) = [] := by
      intro l hl
      rw [List.flatMap_eq_nil_iff]
      intro i hi
      obtain ⟨h1, h2⟩ := hl i hi
      rw [hrowPulls i h1]
      simp [h2]
    rw [zero (List.range' 0 prog.size)
        (fun i hi => by simp only [List.mem_range'_1] at hi; constructor <;> omega),
      zero (List.range' (prog.size + prog.data.length) (ROM_ROWS - prog.size - prog.data.length))
        (fun i hi => by simp only [List.mem_range'_1] at hi; constructor <;> omega)]
    simp only [List.nil_append, List.append_nil, Program.dataMsgs]
    refine List.Perm.of_eq (flatMap_range'_eq prog.data (fun d => d.words.map d.wordMsg) _
      prog.size fun j hj => ?_)
    rw [hrowPulls _ (by omega)]
    simp [show prog.size ≤ prog.size + j by omega, hj]

/-- The ROM as a formal AIR of any system that gives its bus the meaning `romChannel prog`, the
memory bus none, and holds the commitment of `prog`: it counts the memory bus, where it pulls the
words of `prog`'s data. -/
def romFormal (prog : Program) (hsize : 0 < prog.size)
    (hrows : prog.size + prog.data.length ≤ ROM_ROWS) (channels : Channels (ZMod p))
    (commitment : Commitment) (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (h_commit : commitment = prog.romCommitment)
    (hp : 2 < p) : FormalAir (ZMod p) channels commitment where
  air := romAir
  soundness rank _ := h_commit ▸ romAir_soundness prog hsize channels rank h_rom h_mem
  ledger := {
    buses := [MEMORY_BUS_ID]
    pulls _ _ _ := prog.dataMsgs
    holds := by
      intro bus hbus publics inst _ hopens _
      simp only [List.mem_singleton] at hbus
      subst hbus h_commit
      obtain ⟨h1, h2, h3⟩ := romAir_ledger hsize hrows hp hopens
      exact ⟨h1, by simpa using h2, h3⟩ }

end

end Zisk
