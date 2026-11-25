import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.OperationChannel

/-!
# The Binary Extension Table

The table of byte operations that Binary Extension looks up, with rows
`[OP, OFFSET_AND_FLAGS, A, B, C0, C1]`: on the byte `A` at position `offset` of its operand and the
shift amount `B`, operation `OP` gives the 64-bit value `C0 + 2³² C1`, the byte's part of the
result. `OFFSET_AND_FLAGS` is `offset + 8 · flags`, with the operation's family in `flags`.

`extOut` transcribes the generator, operation by operation, and `ExtRow` says which rows there are:
for each operation, every byte `A` at every offset, with `B` below `2⁶` for the shift family and 0
otherwise. The byte chains (`CLZ`, `CTZ`) enumerate instead the count entering the byte, below `2⁶`,
which they give back in `C1`.

## Differences from ZisK

Neither changes the set of rows:

* The rows are laid out in their own order, on `2²²` rows: 32 blocks of `2¹⁷`, one per operation
  (the last blocks repeat the first operation), indexed by `A`, the offset and the value enumerated
  in `B` or in the count, set to 0 for the operations that use neither.
* The generator's `<<`, `>>`, `&`, `|` and `^` are written with Lean's `<<<`, `>>>`, `&&&`, `|||`
  and `^^^` on natural numbers, which agree with them on the generator's non-negative values.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- Mask selecting the 64 least significant bits. -/
def MASK_64 : ℕ := 0xFFFFFFFFFFFFFFFF
/-- Mask selecting the 32 least significant bits. -/
def MASK_32 : ℕ := 0xFFFFFFFF
/-- Mask selecting bits 32–63, used to sign-extend a 32-bit value to 64 bits. -/
def SE_MASK_32 : ℕ := 0xFFFFFFFF00000000
/-- Mask selecting bits 16–63, used to sign-extend a 16-bit value to 64 bits. -/
def SE_MASK_16 : ℕ := 0xFFFFFFFFFFFF0000
/-- Mask selecting bits 8–63, used to sign-extend an 8-bit value to 64 bits. -/
def SE_MASK_8 : ℕ := 0xFFFFFFFFFFFFFF00
/-- Mask selecting the most significant bit of a 32-bit word. -/
def SIGN_32_BIT : ℕ := 0x80000000
/-- Mask selecting the most significant bit of a byte. -/
def SIGN_BYTE : ℕ := 0x80
/-- Mask selecting the five least significant bits. -/
def LS_5_BITS : ℕ := 0x1F
/-- Mask selecting the six least significant bits. -/
def LS_6_BITS : ℕ := 0x3F


/-- The family of an operation, as its lookups encode it: 1 for the shifts, 2 for the forward byte
chains, 4 for the reverse ones, 8 for the packs, 0 for the others. -/
def extFlags (op : ℕ) : ℕ :=
  if op = OP_SLL ∨ op = OP_SRL ∨ op = OP_SRA ∨ op = OP_SLL_W ∨ op = OP_SRL_W ∨ op = OP_SRA_W ∨
      op = OP_ROL ∨ op = OP_ROL_W ∨ op = OP_ROR ∨ op = OP_ROR_W ∨ op = OP_BCLR ∨ op = OP_BEXT ∨
      op = OP_BINV ∨ op = OP_BSET ∨ op = OP_SLL_U_W then 1
  else if op = OP_CTZ ∨ op = OP_CTZ_W then 2
  else if op = OP_CLZ ∨ op = OP_CLZ_W then 4
  else if op = OP_PACK ∨ op = OP_PACK_H ∨ op = OP_PACK_W then 8
  else 0

/-- The number of trailing zero bits of a byte, as the generator counts them. -/
def byteTz (a : ℕ) : ℕ :=
  (List.range 8).foldl (fun tz k => if tz = k ∧ (a >>> k) &&& 1 = 0 then tz + 1 else tz) 0

/-- The number of leading zero bits of a byte, as the generator counts them. -/
def byteLz (a : ℕ) : ℕ :=
  (List.range 8).foldl (fun lz k => if lz = k ∧ (a >>> (7 - k)) &&& 1 = 0 then lz + 1 else lz) 0

/-- The number of set bits of a byte, as the generator counts them. -/
def byteCpop (a : ℕ) : ℕ := (List.range 8).foldl (fun n k => n + ((a >>> k) &&& 1)) 0

/-- `sext` of the generator's 32-bit results: all ones above bit 31 if it is set. -/
def sextOut32 (o : ℕ) : ℕ := if o &&& SIGN_32_BIT ≠ 0 then o ||| SE_MASK_32 else o

/-- The value `out` the generator gives operation `op` on the byte `a` at position `off`, with the
shift amount `b` and, for the byte chains, the count `acc` entering the byte. -/
def extOut (op off a b acc : ℕ) : ℕ :=
  let aPos := a <<< (8 * off)
  if op = OP_SLL then aPos <<< (b &&& LS_6_BITS)
  else if op = OP_SRL then aPos >>> (b &&& LS_6_BITS)
  else if op = OP_SRA then
    if off = 7 ∧ a &&& SIGN_BYTE ≠ 0 then (aPos >>> (b &&& LS_6_BITS)) ||| (MASK_64 <<< (64 - (b &&& LS_6_BITS)))
    else aPos >>> (b &&& LS_6_BITS)
  else if op = OP_SLL_W then
    if 4 ≤ off then 0 else sextOut32 ((aPos <<< (b &&& LS_5_BITS)) &&& MASK_32)
  else if op = OP_SRL_W then
    if 4 ≤ off then 0 else sextOut32 ((aPos >>> (b &&& LS_5_BITS)) &&& MASK_32)
  else if op = OP_SRA_W then
    if 4 ≤ off then 0
    else if off = 3 ∧ a &&& SIGN_BYTE ≠ 0 then
      (aPos >>> (b &&& LS_5_BITS)) ||| (MASK_64 <<< (32 - (b &&& LS_5_BITS)))
    else aPos >>> (b &&& LS_5_BITS)
  else if op = OP_SIGNEXTEND_B then
    if off = 0 then (if a &&& SIGN_BYTE ≠ 0 then a ||| SE_MASK_8 else a) else 0
  else if op = OP_SIGNEXTEND_H then
    if off = 0 then a
    else if off = 1 then (if a &&& SIGN_BYTE ≠ 0 then aPos ||| SE_MASK_16 else aPos)
    else 0
  else if op = OP_SIGNEXTEND_W then
    if off ≤ 3 then (if off = 3 ∧ a &&& SIGN_BYTE ≠ 0 then aPos ||| SE_MASK_32 else aPos) else 0
  else if op = OP_REV8 then a <<< (8 * (7 - off))
  else if op = OP_ORC_B then (if a ≠ 0 then 0xFF else 0) <<< (8 * off)
  else if op = OP_ROL then
    if b &&& LS_6_BITS = 0 then aPos
    else ((aPos <<< (b &&& LS_6_BITS)) ||| (aPos >>> (64 - (b &&& LS_6_BITS)))) &&& MASK_64
  else if op = OP_ROR then
    if b &&& LS_6_BITS = 0 then aPos
    else ((aPos >>> (b &&& LS_6_BITS)) ||| (aPos <<< (64 - (b &&& LS_6_BITS)))) &&& MASK_64
  else if op = OP_ROL_W then
    if 4 ≤ off then 0
    else sextOut32 (if b &&& LS_5_BITS = 0 then aPos &&& MASK_32
      else (((aPos &&& MASK_32) <<< (b &&& LS_5_BITS)) ||| ((aPos &&& MASK_32) >>> (32 - (b &&& LS_5_BITS))))
        &&& MASK_32)
  else if op = OP_ROR_W then
    if 4 ≤ off then 0
    else sextOut32 (if b &&& LS_5_BITS = 0 then aPos &&& MASK_32
      else (((aPos &&& MASK_32) >>> (b &&& LS_5_BITS)) ||| ((aPos &&& MASK_32) <<< (32 - (b &&& LS_5_BITS))))
        &&& MASK_32)
  else if op = OP_CPOP then byteCpop a
  else if op = OP_CPOP_W then if 4 ≤ off then 0 else byteCpop a
  else if op = OP_CTZ then (if acc = 8 * off then byteTz a else 0) + (acc <<< 32)
  else if op = OP_CTZ_W then (if off < 4 ∧ acc = 8 * off then byteTz a else 0) + (acc <<< 32)
  else if op = OP_CLZ then (if acc = 8 * (7 - off) then byteLz a else 0) + (acc <<< 32)
  else if op = OP_CLZ_W then (if off < 4 ∧ acc = 8 * (3 - off) then byteLz a else 0) + (acc <<< 32)
  else if op = OP_PACK then aPos
  else if op = OP_PACK_H then if off = 0 then a else if off = 4 then a <<< 8 else 0
  else if op = OP_PACK_W then
    if off = 0 then a
    else if off = 1 then a <<< 8
    else if off = 4 then a <<< 16
    else if off = 5 then (if a &&& SIGN_BYTE ≠ 0 then (a <<< 24) ||| SE_MASK_32 else a <<< 24)
    else 0
  else if op = OP_BCLR then aPos &&& (MASK_64 ^^^ (1 <<< (b &&& LS_6_BITS)))
  else if op = OP_BEXT then
    if off = (b &&& LS_6_BITS) >>> 3 then (a >>> ((b &&& LS_6_BITS) &&& 0x07)) &&& 1 else 0
  else if op = OP_BINV then
    aPos ^^^ (if off = (b &&& LS_6_BITS) >>> 3 then 1 <<< (b &&& LS_6_BITS) else 0)
  else if op = OP_BSET then
    aPos ||| (if off = (b &&& LS_6_BITS) >>> 3 then 1 <<< (b &&& LS_6_BITS) else 0)
  else if 4 ≤ off then 0 else (aPos <<< (b &&& LS_6_BITS)) &&& MASK_64

/-- A row of the table: `op` is one of its operations, `a` a byte at offset `off`, and for some `x`
below `2⁶`, `b` is `x` for the shift family and 0 otherwise, the count entering the byte is `x` for
the byte chains and 0 otherwise, and `c0`, `c1` are the halves of what the operation gives. -/
def ExtRow (op oaf a b c0 c1 : ℕ) : Prop :=
  op ∈ extOps ∧ a < 2 ^ 8 ∧ ∃ off < 8, ∃ x < 2 ^ 6, oaf = off + 8 * extFlags op ∧
    b = (if extFlags op = 1 then x else 0) ∧
    c0 = extOut op off a b (if extFlags op = 2 ∨ extFlags op = 4 then x else 0) % 2 ^ 32 ∧
    c1 = extOut op off a b (if extFlags op = 2 ∨ extFlags op = 4 then x else 0) / 2 ^ 32 % 2 ^ 32

/-- Messages `[op, offset_and_flags, a, b, c0, c1]` of the binary extension table: the rows of the
table. -/
def binaryExtensionTable : Channel (ZMod p) where
  name := "binary extension table"
  arity := 6
  Predicate _ v := ExtRow v[0].val v[1].val v[2].val v[3].val v[4].val v[5].val

/-! ## Looking Up the Table -/

/-- `lookup_assumes(BINARY_EXTENSION_TABLE_ID, [op, offset_and_flags, a, b, c0, c1])` -/
@[simp] def extLookup (op oaf a b c0 c1 : Expr) : BusTerm :=
  lookupAssumes BINARY_EXTENSION_TABLE_BUS_ID [op, oaf, a, b, c0, c1]

/-- What a lookup lets its AIR assume: the message is a row of the table. -/
lemma extLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    {op oaf a b c0 c1 : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((extLookup op oaf a b c0 c1).eval env i).Guarantees
      (channels BINARY_EXTENSION_TABLE_BUS_ID) publics) :
    ExtRow (op.eval env i).val (oaf.eval env i).val (a.eval env i).val (b.eval env i).val
      (c0.eval env i).val (c1.eval env i).val := by
  simpa [binaryExtensionTable] using
    BusTerm.assumes_guarantees (t := extLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
lemma extLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    (op oaf a b c0 c1 : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((extLookup op oaf a b c0 c1).eval env i).Requirements
      (channels BINARY_EXTENSION_TABLE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := extLookup ..) h_table rfl (by simp)

/-! ## The Table -/

/-- Column `OP` on row `i`: one block of `2¹⁷` rows per operation. -/
def extTableOp (i : ℕ) : ℕ := extOps.getD (i / 2 ^ 17) OP_SLL
/-- Column `A` on row `i`. -/
def extTableA (i : ℕ) : ℕ := i % 2 ^ 8
/-- The offset of row `i`. -/
def extTableOff (i : ℕ) : ℕ := i / 2 ^ 8 % 8
/-- The value row `i` enumerates in `B` or in the count. -/
def extTableX (i : ℕ) : ℕ := i / 2 ^ 11 % 2 ^ 6
/-- Column `B` on row `i`. -/
def extTableB (i : ℕ) : ℕ := if extFlags (extTableOp i) = 1 then extTableX i else 0
/-- The count entering the byte, on row `i`. -/
def extTableAcc (i : ℕ) : ℕ :=
  if extFlags (extTableOp i) = 2 ∨ extFlags (extTableOp i) = 4 then extTableX i else 0
/-- What row `i` gives. -/
def extTableOut (i : ℕ) : ℕ :=
  extOut (extTableOp i) (extTableOff i) (extTableA i) (extTableB i) (extTableAcc i)

/-- Column `OFFSET_AND_FLAGS` on row `i`. -/
def extTableOaf (i : ℕ) : ℕ := extTableOff i + 8 * extFlags (extTableOp i)
/-- Column `C0` on row `i`. -/
def extTableC0 (i : ℕ) : ℕ := extTableOut i % 2 ^ 32
/-- Column `C1` on row `i`. -/
def extTableC1 (i : ℕ) : ℕ := extTableOut i / 2 ^ 32 % 2 ^ 32

/-- The table: one row per combination, on `2²²` rows. -/
def binaryExtensionTableAir : Air where
  name := "BinaryExtensionTable"
  N := 2 ^ 22
  witness := ["multiplicity"]
  fixed := [{ name := "OP", value := fun i => (extTableOp i : ℤ) },
    { name := "OFFSET_AND_FLAGS",
      value := fun i => (extTableOaf i : ℤ) },
    { name := "A", value := fun i => (extTableA i : ℤ) },
    { name := "B", value := fun i => (extTableB i : ℤ) },
    { name := "C0", value := fun i => (extTableC0 i : ℤ) },
    { name := "C1", value := fun i => (extTableC1 i : ℤ) }]
  busTerms := [lookupProves BINARY_EXTENSION_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0,
    .fixed 3 0, .fixed 4 0, .fixed 5 0] (.witness 0 0)]

/-- Every operation of the table is below `2⁷`. -/
lemma extOps_lt {op : ℕ} (h : op ∈ extOps) : op < 2 ^ 7 := by
  simp only [extOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- The family of an operation is at most 8. -/
lemma extFlags_le (op : ℕ) : extFlags op ≤ 8 := by
  unfold extFlags; split_ifs <;> omega

/-- The table is sound in every system that gives its bus the meaning `binaryExtensionTable`: row
`i` pushes `[OP, OFFSET_AND_FLAGS, A, B, C0, C1]`, a row of the table by construction, whatever its
multiplicity. The columns are natural numbers read back from the field, which needs every value
below `p`: they are below `2³²`, so `2³² < p` suffices. -/
theorem binaryExtensionTableAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    (hp : 2 ^ 32 < p) :
    binaryExtensionTableAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, binaryExtensionTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have hi : i < 2 ^ 22 := hi
    -- every column is below `2³²`
    have hOp : extTableOp i ∈ extOps := by
      unfold extTableOp
      rw [List.getD_eq_getElem?_getD]
      rcases h : extOps[i / 2 ^ 17]? with _ | o
      · simp [extOps]
      · exact List.mem_of_getElem? h
    have hOp' := extOps_lt hOp
    have hF := extFlags_le (extTableOp i)
    have hA : extTableA i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hOff : extTableOff i < 8 := Nat.mod_lt _ (by norm_num)
    have hX : extTableX i < 2 ^ 6 := Nat.mod_lt _ (by norm_num)
    have hB : extTableB i < 2 ^ 6 := by unfold extTableB; split_ifs <;> omega
    have hOaf : extTableOaf i < 2 ^ 7 := by unfold extTableOaf; omega
    have hC0 : extTableC0 i < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    have hC1 : extTableC1 i < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    -- so reading them back from the field gives the columns
    have r : rowAt 4194304 i 0 = i := rowAt_zero hi
    simp [binaryExtensionTable, Air.env, r,
      Nat.mod_eq_of_lt (show extTableOp i < p by omega),
      Nat.mod_eq_of_lt (show extTableOaf i < p by omega),
      Nat.mod_eq_of_lt (show extTableA i < p by omega),
      Nat.mod_eq_of_lt (show extTableB i < p by omega),
      Nat.mod_eq_of_lt (show extTableC0 i < p by omega),
      Nat.mod_eq_of_lt (show extTableC1 i < p by omega)]
    exact ⟨hOp, hA, extTableOff i, hOff, extTableX i, hX, rfl, rfl, rfl, rfl⟩
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, binaryExtensionTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning
`binaryExtensionTable`. -/
def binaryExtensionTableFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    (hp : 2 ^ 32 < p) : FormalAir (ZMod p) channels commitment where
  air := binaryExtensionTableAir
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    binaryExtensionTableAir_soundness channels rank h_table hp

end Zisk
