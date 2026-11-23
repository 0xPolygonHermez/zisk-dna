import Mathlib.Tactic.IntervalCases
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Permutation
import PilLean.Utils.ZMod
import Zisk.Airs.Mem.Mem
import Zisk.Airs.DualRange

/-!
# MemAlignByte

MemAlignByte proves the accesses of one byte, at any byte of a word: a row reads the word that
holds the byte at its step, and, if it writes, writes it back one step later with the byte
replaced. On the memory bus it pulls the word, `[LOAD, addr_w * 8, step, 8, ...word]` (and
`[STORE, addr_w * 8, step + 1, 8, ...word']`), which Mem pushes, and pushes the access,
`[op, addr_w * 8 + offset, step, 1, byte, 0]`, which Main pulls.

The word is two 32-bit limbs; the byte is in one of them, at `offset = 4 * sel_high_4b +
2 * sel_high_2b + sel_high_b`. That limb, `composed_value`, is split into the byte, a second byte
`value_8b` and a 16-bit `value_16b`, each range-checked, placed by the selectors; the other limb,
`direct_value`, is copied as it is.

## Differences from ZisK

* Padding. ZisK cancels its all-zero padding rows with `direct_update`s of multiplicity
  `padding_size`, an air value. Ours has a `sel` column that turns off the bus terms of padding
  rows, as our Mem does, so that every multiplicity on the memory bus is 0, 1 or -1, as a counted
  bus needs.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

namespace MemAlignByte

/-! Witness columns: `sel_high_4b` (0), `sel_high_2b` (1), `sel_high_b` (2), `direct_value` (3),
`composed_value` (4), `written_composed_value` (5), `written_byte_value` (6), `value_16b` (7),
`value_8b` (8), `byte_value` (9), `addr_w` (10), `step` (11), `is_write` (12),
`mem_write_values` (13, 14), `bus_byte` (15) and `sel` (16). -/

/-- `sel_high_4b` -/
def selHigh4 : Expr := .witness 0 0
/-- `sel_high_2b` -/
def selHigh2 : Expr := .witness 1 0
/-- `sel_high_b` -/
def selHighB : Expr := .witness 2 0
/-- `direct_value` -/
def directValue : Expr := .witness 3 0
/-- `composed_value` -/
def composedValue : Expr := .witness 4 0
/-- `written_composed_value` -/
def writtenComposed : Expr := .witness 5 0
/-- `written_byte_value` -/
def writtenByte : Expr := .witness 6 0
/-- `value_16b` -/
def value16 : Expr := .witness 7 0
/-- `value_8b` -/
def value8 : Expr := .witness 8 0
/-- `byte_value` -/
def byteValue : Expr := .witness 9 0
/-- `addr_w` -/
def addrW : Expr := .witness 10 0
/-- `step` -/
def step : Expr := .witness 11 0
/-- `is_write` -/
def isWrite : Expr := .witness 12 0
/-- `mem_write_values[k]` -/
def memWrite (k : ℕ) : Expr := .witness (13 + k) 0
/-- `bus_byte` -/
def busByte : Expr := .witness 15 0
/-- `sel` -/
def sel : Expr := .witness 16 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `offset = sel_high_4b * 4 + sel_high_2b * 2 + sel_high_b` -/
def offset : Expr := selHigh4 * 4 + selHigh2 * 2 + selHighB

/-- `byte_value_factor`: where the byte sits in its limb. -/
def byteFactor : Expr :=
  16777216 * selHigh2 * selHighB + 65536 * selHigh2 * (1 - selHighB) +
    256 * (1 - selHigh2) * selHighB + (1 - selHigh2) * (1 - selHighB)

/-- `value_8b_factor`: where the other byte sits. -/
def value8Factor : Expr :=
  16777216 * selHigh2 * (1 - selHighB) + 65536 * selHigh2 * selHighB +
    256 * (1 - selHigh2) * (1 - selHighB) + (1 - selHigh2) * selHighB

/-- `value_16b_factor`: where the other two bytes sit. -/
def value16Factor : Expr := 65536 * (1 - selHigh2) + selHigh2

/-- `composed_value === byte_value * byte_value_factor + value_8b * value_8b_factor +
value_16b * value_16b_factor` -/
def composedDef : Expr :=
  composedValue - (byteValue * byteFactor + value8 * value8Factor + value16 * value16Factor)

/-- `written_composed_value === written_byte_value * byte_value_factor + value_8b *
value_8b_factor + value_16b * value_16b_factor` -/
def writtenDef : Expr :=
  writtenComposed - (writtenByte * byteFactor + value8 * value8Factor + value16 * value16Factor)

/-- `mem_read_values[0] = sel_high_4b * (direct_value - composed_value) + composed_value` -/
def readValue0 : Expr := selHigh4 * (directValue - composedValue) + composedValue
/-- `mem_read_values[1] = sel_high_4b * (composed_value - direct_value) + direct_value` -/
def readValue1 : Expr := selHigh4 * (composedValue - directValue) + directValue

/-- `mem_write_values[0] === sel_high_4b * (direct_value - written_composed_value) +
written_composed_value` -/
def writeDef0 : Expr := memWrite 0 - (selHigh4 * (directValue - writtenComposed) + writtenComposed)
/-- `mem_write_values[1] === sel_high_4b * (written_composed_value - direct_value) + direct_value` -/
def writeDef1 : Expr := memWrite 1 - (selHigh4 * (writtenComposed - directValue) + directValue)

/-- `bus_byte === is_write * (written_byte_value - byte_value) + byte_value` -/
def busByteDef : Expr := busByte - (isWrite * (writtenByte - byteValue) + byteValue)

/-- `mem_op = MEMORY_LOAD_OP + is_write * (MEMORY_STORE_OP - MEMORY_LOAD_OP)` -/
def memOp : Expr := (MEMORY_LOAD_OP : ℤ) + isWrite * ((MEMORY_STORE_OP : ℤ) - MEMORY_LOAD_OP)

/-- `permutation_assumes(MEMORY_ID, [MEMORY_LOAD_OP, mem_addr, step, 8, ...mem_read_values],
sel: sel)`: the word, read. -/
def loadWord : BusTerm :=
  permutationAssumes MEMORY_BUS_ID
    [(MEMORY_LOAD_OP : ℤ), addrW * 8, step, 8, readValue0, readValue1] sel

/-- `permutation_assumes(MEMORY_ID, [MEMORY_STORE_OP, mem_addr, step + 1, 8,
...mem_write_values], sel: sel * is_write)`: the word, written back. -/
def storeWord : BusTerm :=
  permutationAssumes MEMORY_BUS_ID
    [(MEMORY_STORE_OP : ℤ), addrW * 8, step + 1, 8, memWrite 0, memWrite 1] (sel * isWrite)

/-- `permutation_proves(MEMORY_ID, [mem_op, main_addr, step, 1, bus_byte, 0], sel: sel)`: the
access of the byte. -/
def proveByte : BusTerm :=
  permutationProves MEMORY_BUS_ID [memOp, addrW * 8 + offset, step, 1, busByte, 0] sel

end MemAlignByte

open MemAlignByte in
/-- ZisK's MemAlignByte, reads and writes, with its default `2¹⁰` rows. -/
def memAlignByteAir : Air where
  name := "MemAlignByte"
  N := 2 ^ 10
  witness := ["sel_high_4b", "sel_high_2b", "sel_high_b", "direct_value", "composed_value",
    "written_composed_value", "written_byte_value", "value_16b", "value_8b", "byte_value",
    "addr_w", "step", "is_write", "mem_write_values[0]", "mem_write_values[1]", "bus_byte", "sel"]
  constraints := [boolean selHigh4, boolean selHigh2, boolean selHighB, boolean isWrite,
    boolean sel, composedDef, writtenDef, writeDef0, writeDef1, busByteDef]
  busTerms := [rangeCheck writtenByte 0 (2 ^ 8 - 1), loadWord, storeWord, proveByte,
    rangeCheck value16 0 (2 ^ 16 - 1), rangeDualByte byteValue value8]

/-! ## What MemAlignByte proves

A *byte op* is one access MemAlignByte proves: a read or a write of the byte at `offset` of the word
at address `addr`, at `step`. It reads the word `before`, in two limbs; a write leaves `after`
there, one step later. The byte is in limb `offset / 4`, at position `offset % 4` of it.
-/

section
variable {p : ℕ}

/-- An access of one byte that MemAlignByte proves. -/
structure ByteOp (p : ℕ) where
  /-- Whether it writes. -/
  write : Bool
  /-- The address of the word that holds the byte. -/
  addr : ZMod p
  /-- The byte of that word: 0 to 7. -/
  offset : ℕ
  /-- The step of the access. -/
  step : ZMod p
  /-- The word before the access, in two limbs. -/
  before : ZMod p × ZMod p
  /-- The word after a write, in two limbs. -/
  after : ZMod p × ZMod p
  /-- The byte it reads or writes. -/
  byte : ℕ

namespace ByteOp

/-- The op code of a read or a write. -/
def opCode (write : Bool) : ZMod p :=
  if write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p)

/-- The access it proves, which it pushes: `[op, addr * 8 + offset, step, 1, byte, 0]`. -/
def msg (op : ByteOp p) : Array (ZMod p) :=
  #[opCode op.write, op.addr * 8 + (op.offset : ZMod p), op.step, 1, (op.byte : ZMod p), 0]

/-- An access to the word at address `a`, of the limbs `v`. -/
def wordMsg (write : Bool) (a s : ZMod p) (v : ZMod p × ZMod p) : Array (ZMod p) :=
  #[opCode write, a * 8, s, 8, v.1, v.2]

/-- The accesses to its word it pulls: the read at its step and, if it writes, the write one step
later. -/
def wordMsgs (op : ByteOp p) : List (Array (ZMod p)) :=
  wordMsg false op.addr op.step op.before ::
    if op.write then [wordMsg true op.addr (op.step + 1) op.after] else []

/-- The limb of `v` that holds the byte. -/
def half (op : ByteOp p) (v : ZMod p × ZMod p) : ZMod p := if op.offset / 4 = 0 then v.1 else v.2

/-- The other limb of `v`. -/
def other (op : ByteOp p) (v : ZMod p × ZMod p) : ZMod p := if op.offset / 4 = 0 then v.2 else v.1

/-- **What a byte op means.** Its byte is a byte of the word, at `offset`, and the limb that holds
it is 32-bit: a read returns that byte; a write replaces it with its byte, and leaves the rest of
the word as it was. -/
structure Valid (op : ByteOp p) : Prop where
  /-- The offset is a byte of the word. -/
  offset : op.offset < 8
  /-- The value is a byte. -/
  byte : op.byte < 256
  /-- The limb that holds the byte is below `2³²`, before the access. -/
  half : (op.half op.before).val < 2 ^ 32
  /-- A read returns the byte of the word at the offset. -/
  read : op.write = false → op.byte = (op.half op.before).val / 256 ^ (op.offset % 4) % 256
  /-- A write leaves the other limb as it was, and replaces the byte at the offset with its byte in
  a limb that stays below `2³²`. -/
  written : op.write = true → op.other op.after = op.other op.before ∧
    (op.half op.after).val < 2 ^ 32 ∧
    (op.half op.after).val + (op.half op.before).val / 256 ^ (op.offset % 4) % 256 *
        256 ^ (op.offset % 4) =
      (op.half op.before).val + op.byte * 256 ^ (op.offset % 4)

end ByteOp

end

/-! ## The limb that holds the byte -/

namespace MemAlignByte

/-- `byte_value_factor`, on numbers. -/
def byteF (h2 hb : ℕ) : ℕ :=
  16777216 * h2 * hb + 65536 * h2 * (1 - hb) + 256 * (1 - h2) * hb + (1 - h2) * (1 - hb)

/-- `value_8b_factor`, on numbers. -/
def v8F (h2 hb : ℕ) : ℕ :=
  16777216 * h2 * (1 - hb) + 65536 * h2 * hb + 256 * (1 - h2) * (1 - hb) + (1 - h2) * hb

/-- `value_16b_factor`, on numbers. -/
def v16F (h2 : ℕ) : ℕ := 65536 * (1 - h2) + h2

/-- The limb made of the byte `b`, the other byte `v8` and the 16 bits `v16`. -/
def comp (h2 hb b v8 v16 : ℕ) : ℕ := b * byteF h2 hb + v8 * v8F h2 hb + v16 * v16F h2

/-- **The limb, on numbers.** It is 32-bit, it holds the byte `b` at position `2 * h2 + hb`, and
putting another byte there changes it by the difference. -/
theorem comp_facts {h2 hb b v8 v16 : ℕ} (h2' : h2 ≤ 1) (hb' : hb ≤ 1) (hb8 : b < 256)
    (hv8 : v8 < 256) (hv16 : v16 < 65536) :
    comp h2 hb b v8 v16 < 2 ^ 32 ∧ comp h2 hb b v8 v16 / 256 ^ (2 * h2 + hb) % 256 = b ∧
      ∀ b', comp h2 hb b' v8 v16 + b * 256 ^ (2 * h2 + hb) =
        comp h2 hb b v8 v16 + b' * 256 ^ (2 * h2 + hb) := by
  interval_cases h2 <;> interval_cases hb <;>
    refine ⟨?_, ?_, fun b' => ?_⟩ <;> simp only [comp, byteF, v8F, v16F] <;> omega

/-- The factors, in the field, for selectors that are bits. -/
theorem factors_cast {p : ℕ} {h2 hb : ℕ} (h2' : h2 ≤ 1) (hb' : hb ≤ 1) :
    16777216 * (h2 : ZMod p) * hb + 65536 * h2 * (1 - hb) + 256 * (1 - h2) * hb +
        (1 - h2) * (1 - hb) = (byteF h2 hb : ZMod p) ∧
    16777216 * (h2 : ZMod p) * (1 - hb) + 65536 * h2 * hb + 256 * (1 - h2) * (1 - hb) +
        (1 - h2) * hb = (v8F h2 hb : ZMod p) ∧
    65536 * (1 - (h2 : ZMod p)) + h2 = (v16F h2 : ZMod p) := by
  interval_cases h2 <;> interval_cases hb <;> simp [byteF, v8F, v16F]

end MemAlignByte

/-! ## A row is a byte op -/

section
variable {p : ℕ} [Fact p.Prime]

open MemAlignByte

namespace MemAlignByte

/-- The byte op of row `i`: the word it reads, from its limbs as the selectors place them, and the
word it writes back. -/
def rowOp (inst : Instance (ZMod p)) (i : ℕ) : ByteOp p where
  write := decide (inst.witness 12 i = 1)
  addr := inst.witness 10 i
  offset := 4 * (inst.witness 0 i).val + 2 * (inst.witness 1 i).val + (inst.witness 2 i).val
  step := inst.witness 11 i
  before := (inst.witness 0 i * (inst.witness 3 i - inst.witness 4 i) + inst.witness 4 i,
    inst.witness 0 i * (inst.witness 4 i - inst.witness 3 i) + inst.witness 3 i)
  after := (inst.witness 13 i, inst.witness 14 i)
  byte := (inst.witness 15 i).val

end MemAlignByte

/-- A bit of the field is the cast of its value, 0 or 1. -/
theorem bit_val {x : ZMod p} (h : x = 0 ∨ x = 1) (hp : 1 < p) :
    x.val ≤ 1 ∧ x = ((x.val : ℕ) : ZMod p) := by
  have : Fact (1 < p) := ⟨hp⟩
  rcases h with rfl | rfl <;> simp [ZMod.val_one]

/-- **A row is a valid byte op.** On every row of an instance whose constraints hold and whose
lookups of bytes and range checks get their guarantees, the row's byte op is valid. -/
theorem memAlignByteAir_row {channels : Channels (ZMod p)}
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h8 : channels (rangeBusId 0 (2 ^ 8 - 1)) = (rangeChannel 0 (2 ^ 8 - 1)).toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) (hp : 2 ^ 32 < p)
    {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {buses : List ℕ}
    (hc : memAlignByteAir.ConstraintsHold publics inst)
    (hg : memAlignByteAir.Guarantees channels buses publics inst)
    (hbd : DUAL_RANGE_BYTE_BUS_ID ∈ buses) (hb8 : rangeBusId 0 (2 ^ 8 - 1) ∈ buses)
    (hb16 : rangeBusId 0 (2 ^ 16 - 1) ∈ buses) {i : ℕ} (hi : i < memAlignByteAir.N) :
    (rowOp inst i).Valid := by
  have hi' : i < memAlignByteAir.N := hi
  have ev (c : ℕ) : (Expr.witness c 0).eval (memAlignByteAir.env publics inst) i =
    inst.witness c i :=
    Air.eval_witness_cur _ _ hi'
  have holds (e : Expr) (he : e ∈ memAlignByteAir.constraints) :
      e.eval (memAlignByteAir.env publics inst) i = 0 := hc e he i hi'
  -- the bits
  have bool (c : ℕ) (hx : boolean (.witness c 0) ∈ memAlignByteAir.constraints) :
      inst.witness c i = 0 ∨ inst.witness c i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one, ev] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hp1 : 1 < p := by omega
  obtain ⟨v0, e0⟩ := bit_val (bool 0 (by simp [memAlignByteAir, selHigh4])) hp1
  obtain ⟨v1, e1⟩ := bit_val (bool 1 (by simp [memAlignByteAir, selHigh2])) hp1
  obtain ⟨v2, e2⟩ := bit_val (bool 2 (by simp [memAlignByteAir, selHighB])) hp1
  have bW := bool 12 (by simp [memAlignByteAir, isWrite])
  -- the ranges
  have range (t : BusTerm) (ht : t ∈ memAlignByteAir.rowTerms) := Air.guarantees_of_rowTerm hg ht
  have g6 := rangeCheck_guarantees h8 (range (rangeCheck writtenByte 0 (2 ^ 8 - 1))
    (by simp [Air.rowTerms, memAlignByteAir]) (by simpa using hb8) hi')
  have g7 := rangeCheck_guarantees h16 (range (rangeCheck value16 0 (2 ^ 16 - 1))
    (by simp [Air.rowTerms, memAlignByteAir]) (by simpa using hb16) hi')
  have g98 := rangeDualByte_guarantees h_byte (by simp)
    (range (rangeDualByte byteValue value8) (by simp [Air.rowTerms, memAlignByteAir])
      (by simpa using hbd) hi')
  simp only [writtenByte, value16, byteValue, value8, ev] at g6 g7 g98
  -- the limbs that hold the byte, before and after
  set h2 := (inst.witness 1 i).val
  set hb := (inst.witness 2 i).val
  obtain ⟨fB, fV8, fV16⟩ := factors_cast (p := p) v1 v2
  have cd := holds composedDef (by simp [memAlignByteAir])
  have wd := holds writtenDef (by simp [memAlignByteAir])
  simp only [composedDef, writtenDef, byteFactor, value8Factor, value16Factor, composedValue,
    writtenComposed, byteValue, writtenByte, value8, value16, selHigh2, selHighB, Expr.eval_sub,
    Expr.eval_add, Expr.eval_mul, Expr.eval_one, Expr.eval_ofNat, ev, sub_eq_zero] at cd wd
  rw [e1, e2, fB, fV8, fV16] at cd wd
  have hcomp : inst.witness 4 i =
      ((comp h2 hb (inst.witness 9 i).val (inst.witness 8 i).val (inst.witness 7 i).val : ℕ) :
        ZMod p) := by
    rw [cd, comp]; push_cast; simp only [ZMod.natCast_zmod_val]
  have hwcomp : inst.witness 5 i =
      ((comp h2 hb (inst.witness 6 i).val (inst.witness 8 i).val (inst.witness 7 i).val : ℕ) :
        ZMod p) := by
    rw [wd, comp]; push_cast; simp only [ZMod.natCast_zmod_val]
  obtain ⟨c1, c2, c3⟩ := comp_facts (b := (inst.witness 9 i).val) (v8 := (inst.witness 8 i).val)
    (v16 := (inst.witness 7 i).val) v1 v2 (by omega) (by omega) (by omega)
  obtain ⟨w1, -, -⟩ := comp_facts (b := (inst.witness 6 i).val) (v8 := (inst.witness 8 i).val)
    (v16 := (inst.witness 7 i).val) v1 v2 (by omega) (by omega) (by omega)
  have vc : (inst.witness 4 i).val = comp h2 hb (inst.witness 9 i).val (inst.witness 8 i).val
      (inst.witness 7 i).val := by rw [hcomp, val_natCast_of_lt (by omega)]
  have vw : (inst.witness 5 i).val = comp h2 hb (inst.witness 6 i).val (inst.witness 8 i).val
      (inst.witness 7 i).val := by rw [hwcomp, val_natCast_of_lt (by omega)]
  -- the word written back, and the byte on the bus
  have d0 := holds writeDef0 (by simp [memAlignByteAir])
  have d1 := holds writeDef1 (by simp [memAlignByteAir])
  have db := holds busByteDef (by simp [memAlignByteAir])
  simp only [writeDef0, writeDef1, busByteDef, memWrite, selHigh4, directValue, writtenComposed,
    busByte, isWrite, writtenByte, byteValue, Expr.eval_sub, Expr.eval_add, Expr.eval_mul, ev,
    Nat.reduceAdd, sub_eq_zero] at d0 d1 db
  -- where the byte is
  have hoff4 : (rowOp inst i).offset / 4 = (inst.witness 0 i).val := by simp only [rowOp]; omega
  have hoffm : (rowOp inst i).offset % 4 = 2 * h2 + hb := by simp only [rowOp]; omega
  -- the limb that holds the byte is `composed_value` before, `written_composed_value` after
  have hhalf : (rowOp inst i).half (rowOp inst i).before = inst.witness 4 i ∧
      (rowOp inst i).half (rowOp inst i).after = inst.witness 5 i ∧
      (rowOp inst i).other (rowOp inst i).after = (rowOp inst i).other (rowOp inst i).before := by
    simp only [ByteOp.half, ByteOp.other, hoff4]
    rcases bool 0 (by simp [memAlignByteAir, selHigh4]) with h | h <;> simp [rowOp, h, d0, d1]
  have hbyte : (rowOp inst i).byte = if inst.witness 12 i = 1 then (inst.witness 6 i).val
      else (inst.witness 9 i).val := by
    simp only [rowOp]
    rcases bW with h | h <;> simp [h, db]
  refine ⟨by simp only [rowOp]; omega, ?_, ?_, fun hr => ?_, fun hw => ?_⟩
  · rw [hbyte]; split_ifs <;> omega
  · rw [hhalf.1, vc]; exact c1
  · -- a read: the byte at the position
    have h0 : inst.witness 12 i ≠ 1 := by simpa [rowOp] using hr
    rw [hbyte, ite_eq_right h0, hhalf.1, vc, hoffm, c2]
  · -- a write: the byte replaced, the rest kept
    have h1 : inst.witness 12 i = 1 := by simpa [rowOp] using hw
    refine ⟨hhalf.2.2, by rw [hhalf.2.1, vw]; exact w1, ?_⟩
    rw [hhalf.1, hhalf.2.1, vc, vw, hoffm, c2, hbyte, ite_eq_left h1]
    exact c3 _

/-- **What a row sends on the memory bus**: it pushes its byte op's access with multiplicity `sel`,
pulls the word it reads with `-sel`, and the word it writes back with `-(sel * is_write)`. -/
theorem memAlignByteAir_row_msgs (hp : 2 < p) {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : memAlignByteAir.ConstraintsHold publics inst) {i : ℕ} (hi : i < memAlignByteAir.N) :
    proveByte.eval (memAlignByteAir.env publics inst) i =
      ⟨MEMORY_BUS_ID, inst.witness 16 i, (rowOp inst i).msg⟩ ∧
    loadWord.eval (memAlignByteAir.env publics inst) i =
      ⟨MEMORY_BUS_ID, -inst.witness 16 i,
        ByteOp.wordMsg false (rowOp inst i).addr (rowOp inst i).step (rowOp inst i).before⟩ ∧
    storeWord.eval (memAlignByteAir.env publics inst) i =
      ⟨MEMORY_BUS_ID, -(inst.witness 16 i * inst.witness 12 i),
        ByteOp.wordMsg true (rowOp inst i).addr ((rowOp inst i).step + 1) (rowOp inst i).after⟩ := by
  have hi' : i < memAlignByteAir.N := hi
  have ev (c : ℕ) : (Expr.witness c 0).eval (memAlignByteAir.env publics inst) i =
    inst.witness c i :=
    Air.eval_witness_cur _ _ hi'
  have bool (c : ℕ) (hx : boolean (.witness c 0) ∈ memAlignByteAir.constraints) :
      inst.witness c i = 0 ∨ inst.witness c i = 1 := by
    have e := hc _ hx i hi'
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one, ev] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hp1 : 1 < p := by omega
  obtain ⟨-, e0⟩ := bit_val (bool 0 (by simp [memAlignByteAir, selHigh4])) hp1
  obtain ⟨-, e1⟩ := bit_val (bool 1 (by simp [memAlignByteAir, selHigh2])) hp1
  obtain ⟨-, e2⟩ := bit_val (bool 2 (by simp [memAlignByteAir, selHighB])) hp1
  have bW := bool 12 (by simp [memAlignByteAir, isWrite])
  have hoff : ((rowOp inst i).offset : ZMod p) =
      inst.witness 0 i * 4 + inst.witness 1 i * 2 + inst.witness 2 i := by
    simp only [rowOp]; push_cast; rw [← e0, ← e1, ← e2]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [proveByte, permutationProves, BusTerm.eval, BusKind.sign, Int.cast_one, one_mul,
      List.map_cons, List.map_nil, memOp, offset, addrW, selHigh4, selHigh2, selHighB, step,
      busByte, isWrite, sel, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_intCast,
      Expr.eval_ofNat, Expr.eval_one, Expr.eval_zero, ev, ByteOp.msg, hoff]
    congr 2
    rcases bW with h | h <;>
      simp [rowOp, ByteOp.opCode, h, MEMORY_LOAD_OP, MEMORY_STORE_OP]
  · simp only [loadWord, permutationAssumes, BusTerm.eval, BusKind.sign, Int.cast_neg,
      Int.cast_one, neg_one_mul, List.map_cons, List.map_nil, addrW, step, sel, readValue0,
      readValue1, selHigh4, directValue, composedValue, Expr.eval_add, Expr.eval_sub,
      Expr.eval_mul, Expr.eval_intCast, Expr.eval_ofNat, ev, ByteOp.wordMsg, ByteOp.opCode,
      rowOp, Bool.false_eq_true, ite_false]
    norm_cast
  · simp only [storeWord, permutationAssumes, BusTerm.eval, BusKind.sign, Int.cast_neg,
      Int.cast_one, neg_one_mul, List.map_cons, List.map_nil, addrW, step, sel, isWrite, memWrite,
      Expr.eval_add, Expr.eval_mul, Expr.eval_intCast, Expr.eval_ofNat, Expr.eval_one, ev,
      ByteOp.wordMsg, ByteOp.opCode, rowOp, ite_true, Nat.reduceAdd]
    norm_cast

end

/-! ## What an instance proves -/

section
variable {p : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

open MemAlignByte

/-- MemAlignByte's bus terms are all on rows. -/
theorem memAlignByteAir_rowTerms : memAlignByteAir.rowTerms =
    [rangeCheck writtenByte 0 (2 ^ 8 - 1), loadWord, storeWord, proveByte, rangeCheck value16 0 (2 ^ 16 - 1),
      rangeDualByte byteValue value8] := by
  simp [Air.rowTerms, memAlignByteAir, loadWord, storeWord, proveByte]

/-- MemAlignByte has no bus term for the instance. -/
theorem memAlignByteAir_instanceInteractions :
    memAlignByteAir.instanceInteractions publics inst = [] := by
  simp [Air.instanceInteractions, Air.instanceTerms, memAlignByteAir, loadWord, storeWord,
    proveByte]

namespace MemAlignByte

/-- The byte ops of an instance: those of its rows that hold an access, in order. -/
def ops [Fact p.Prime] (inst : Instance (ZMod p)) : List (ByteOp p) :=
  (List.range memAlignByteAir.N).flatMap fun i =>
    if inst.witness 16 i = 1 then [rowOp inst i] else []

/-- What a MemAlignByte instance pushes on the memory bus: the accesses of its byte ops. -/
def pushes [Fact p.Prime] (bus : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (ops inst).map ByteOp.msg else []

/-- What a MemAlignByte instance pulls from the memory bus: the words of its byte ops. -/
def pulls [Fact p.Prime] (bus : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (ops inst).flatMap ByteOp.wordMsgs else []

end MemAlignByte

variable [Fact p.Prime]

/-- On one row, MemAlignByte sends `m` on the memory bus with multiplicity 1 once if it pushes its
access `m`, and with multiplicity -1 as many times as `m` is among the words it pulls. -/
theorem memAlignByteAir_countP_row (hp : 2 < p) (hc : memAlignByteAir.ConstraintsHold publics inst)
    {i : ℕ} (hi : i < memAlignByteAir.N) (m : Array (ZMod p)) :
    (memAlignByteAir.rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      (if inst.witness 16 i = 1 then [(rowOp inst i).msg] else []).count m ∧
    (memAlignByteAir.rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) =
      (if inst.witness 16 i = 1 then (rowOp inst i).wordMsgs else []).count m := by
  have hi' : i < memAlignByteAir.N := hi
  have one_ne := one_ne_neg_one (p := p) hp
  have bool (c : ℕ) (hx : boolean (.witness c 0) ∈ memAlignByteAir.constraints) :
      inst.witness c i = 0 ∨ inst.witness c i = 1 := by
    have e := hc _ hx i hi'
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Air.eval_witness_cur _ _ hi'] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bS := bool 16 (by simp [memAlignByteAir, sel])
  have bW := bool 12 (by simp [memAlignByteAir, isWrite])
  obtain ⟨eP, eL, eS⟩ := memAlignByteAir_row_msgs hp hc hi
  have hr (k : ℕ) : rangeBusId 0 k ≠ 10 := rangeBusId_ne_of_lt (by decide) _ _
  rw [Air.rowInteractions, memAlignByteAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eP, eL, eS]
  rcases bS with h | h <;> rcases bW with h' | h' <;>
    simp [List.countP_cons, BusTerm.eval, h, h', hr, one_ne, one_ne.symm, ByteOp.wordMsgs,
      rowOp, List.count_cons, MEMORY_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]

/-- An instance of MemAlignByte sends `m` on the memory bus with multiplicity 1 as many times as it
pushes it, and with multiplicity -1 as many times as it pulls it. -/
theorem memAlignByteAir_countP (hp : 2 < p) (hc : memAlignByteAir.ConstraintsHold publics inst)
    (m : Array (ZMod p)) :
    (memAlignByteAir.interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      (MemAlignByte.pushes MEMORY_BUS_ID inst).count m ∧
    (memAlignByteAir.interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) =
      (MemAlignByte.pulls MEMORY_BUS_ID inst).count m := by
  have row (i : ℕ) (hi : i ∈ List.range memAlignByteAir.N) :=
    memAlignByteAir_countP_row hp hc (List.mem_range.1 hi) m
  simp only [Air.interactions, List.countP_append, memAlignByteAir_instanceInteractions,
    List.countP_nil, add_zero, List.countP_flatMap, MemAlignByte.pushes, MemAlignByte.pulls,
    ite_true, MemAlignByte.ops, List.map_flatMap, List.flatMap_assoc, List.count_flatMap]
  constructor
  · refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, (row i hi).1]
    split_ifs with h <;> simp [h]
  · refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, (row i hi).2]
    split_ifs with h <;> simp [h]

/-- **The ledger.** On the memory bus, a MemAlignByte instance whose constraints hold has
multiplicities `0`, `1` and `-1` only: it pushes the accesses of its byte ops and pulls their
words. -/
theorem memAlignByteAir_ledger (hp : 2 < p) {bus : ℕ} (hbus : bus ∈ [MEMORY_BUS_ID])
    (hc : memAlignByteAir.ConstraintsHold publics inst) :
    UnitMultsOn bus (memAlignByteAir.interactions publics inst) ∧
    (pushesOn bus (memAlignByteAir.interactions publics inst)).Perm (MemAlignByte.pushes bus inst) ∧
    (pullsOn bus (memAlignByteAir.interactions publics inst)).Perm
        (MemAlignByte.pulls bus inst) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  subst hbus
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
    · have hi' : i < memAlignByteAir.N := hi
      have bool (c : ℕ) (hx : boolean (.witness c 0) ∈ memAlignByteAir.constraints) :
          inst.witness c i = 0 ∨ inst.witness c i = 1 := by
        have e := hc _ hx i hi'
        simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
          Air.eval_witness_cur _ _ hi'] at e
        rcases mul_eq_zero.1 e with h | h
        · exact .inl h
        · exact .inr (sub_eq_zero.1 h).symm
      obtain ⟨eP, eL, eS⟩ := memAlignByteAir_row_msgs hp hc hi
      have hr (k : ℕ) : rangeBusId 0 k ≠ MEMORY_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
      simp only [memAlignByteAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hxb (hr _)
      · rw [eL]
        rcases bool 16 (by simp [memAlignByteAir, sel]) with h | h <;> simp [h]
      · rw [eS]
        rcases bool 16 (by simp [memAlignByteAir, sel]) with h | h <;>
          rcases bool 12 (by simp [memAlignByteAir, isWrite]) with h' | h' <;> simp [h, h']
      · rw [eP]
        rcases bool 16 (by simp [memAlignByteAir, sel]) with h | h <;> simp [h]
      · exact absurd hxb (hr _)
      · exact absurd hxb (by simp [MEMORY_BUS_ID, DUAL_RANGE_BYTE_BUS_ID])
    · simp only [memAlignByteAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [loadWord, storeWord, proveByte] at hscope
  · rw [List.perm_iff_count]
    intro m
    rw [count_pushesOn, (memAlignByteAir_countP hp hc m).1]
  · rw [List.perm_iff_count]
    intro m
    rw [count_pullsOn, (memAlignByteAir_countP hp hc m).2]

/-- **What MemAlignByte proves.** An instance is a list of valid byte ops: it pushes their
accesses and pulls their words. -/
def MemAlignByteSpec (inst : Instance (ZMod p)) : Prop :=
  ∃ ops : List (ByteOp p), (∀ op ∈ ops, op.Valid) ∧
    MemAlignByte.pushes MEMORY_BUS_ID inst = ops.map ByteOp.msg ∧
    MemAlignByte.pulls MEMORY_BUS_ID inst = ops.flatMap ByteOp.wordMsgs

/-- MemAlignByte meets its requirements by its constraints alone: its lookups ask nothing of the
tables, and its pushes and pulls on the memory bus, a counted bus, carry no requirement. -/
theorem memAlignByteAir_requirements (channels : Channels (ZMod p))
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h8 : channels (rangeBusId 0 (2 ^ 8 - 1)) = (rangeChannel 0 (2 ^ 8 - 1)).toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p))
    (hc : memAlignByteAir.ConstraintsHold publics inst) :
    memAlignByteAir.Requirements channels publics inst := by
  intro x hx
  refine Air.requirements_of_terms (Q := []) (fun t ht _ _ inst _ i _ => ?_) publics inst hc
    x hx (by simp)
  simp only [memAlignByteAir, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact rangeCheck_requirements h8 _ _ _
    | exact rangeCheck_requirements h16 _ _ _
    | exact rangeDualByte_requirements h_byte _ _ _ _ _ (by simp)
    | exact BusTerm.counted_requirements h_mem

/-- **MemAlignByte is sound**: it meets its requirements, and proves its byte ops. -/
theorem memAlignByteAir_soundness (channels : Channels (ZMod p))
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h8 : channels (rangeBusId 0 (2 ^ 8 - 1)) = (rangeChannel 0 (2 ^ 8 - 1)).toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (hp : 2 ^ 32 < p) :
    memAlignByteAir.Soundness channels
      [DUAL_RANGE_BYTE_BUS_ID, rangeBusId 0 (2 ^ 8 - 1), rangeBusId 0 (2 ^ 16 - 1)] fun _ =>
          MemAlignByteSpec := by
  intro publics inst hc hg
  refine ⟨memAlignByteAir_requirements channels h_byte h8 h16 h_mem publics inst hc,
    MemAlignByte.ops inst, ?_, by simp [MemAlignByte.pushes], by simp [MemAlignByte.pulls]⟩
  intro op hop
  simp only [MemAlignByte.ops, List.mem_flatMap, List.mem_range] at hop
  obtain ⟨i, hi, hop⟩ := hop
  split_ifs at hop
  · rw [List.mem_singleton.1 hop]
    exact memAlignByteAir_row h_byte h8 h16 hp hc hg (by simp) (by simp) (by simp) hi
  · simp at hop

/-- MemAlignByte as a formal AIR: it relies on the byte table and two range tables, adds no
requirement that needs a guarantee, and counts the memory bus. -/
def memAlignByteFormal (channels : Channels (ZMod p))
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h8 : channels (rangeBusId 0 (2 ^ 8 - 1)) = (rangeChannel 0 (2 ^ 8 - 1)).toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (hp : 2 ^ 32 < p) :
    FormalAir (ZMod p) channels where
  air := memAlignByteAir
  Spec _ := MemAlignByteSpec
  guaranteeBuses := [DUAL_RANGE_BYTE_BUS_ID, rangeBusId 0 (2 ^ 8 - 1), rangeBusId 0 (2 ^ 16 - 1)]
  soundness := memAlignByteAir_soundness channels h_byte h8 h16 h_mem hp
  requirementBuses := []
  requirementBuses_complete publics inst hc x hx _ :=
    memAlignByteAir_requirements channels h_byte h8 h16 h_mem publics inst hc x hx
  countedBuses := [MEMORY_BUS_ID]
  pushes bus _ := MemAlignByte.pushes bus
  pulls bus _ := MemAlignByte.pulls bus
  ledger _ hbus _ _ hc _ := memAlignByteAir_ledger (by omega) hbus hc

end

end Zisk
