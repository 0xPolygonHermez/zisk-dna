import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import Zisk.OperationChannel
import Zisk.Airs.Binary.BinaryExtensionTable
import Zisk.Airs.Binary.BinaryExtensionOps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Binary Extension

Shifts, sign extensions and bit manipulation: the operations `0x21`–`0x43`, proven byte by byte
against the binary extension table.

A row proves one operation on its main operand `a`, held in eight bytes `free_in_a[j]`. Each byte
looks up its part of the result, `free_in_c[j][0] + 2³² · free_in_c[j][1]`, at its offset `j`, with
the low 6 bits of the shift amount `free_in_b`; the result is the sum of the parts. The bus
operands are rebuilt from the bytes and the columns `b[0]`, `b[1]` as the operation's family says:

* shift: `a` is the value, `b` the shift amount, whose low byte is `free_in_b` and two bit columns,
  and whose bits 8 to 31 are `b[0]`, range-checked below `2²⁴`;
* combine (the packs): `a` and `b` are the two operands, their low halves in the bytes;
* the others: the single operand is `b`, in the bytes, and `a` is free.

The byte chains (`CLZ`, `CTZ`) carry the count entering each byte in `free_in_c[j][1]`, which the
constraints tie from byte to byte; on the bus that half of the result is 0.
`BinaryExtensionOps`.

## Differences from ZisK

* One lane per row: ZisK's `BinaryExtension(N: 2**22)`. Its `BinaryExtensionLarge` packs two lanes
  per row, the same constraints repeated, and is not modelled yet.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

namespace BinaryExtension

/-! Witness columns: `op` (0), `free_in_a` (1–8), `free_in_b` (9), `free_in_c` (10–25, two per
byte), `op_is_shift` (26), `op_is_combine` (27), `free_in_b_bit6` (28), `free_in_b_bit7` (29),
`op_is_chain` (30), `op_is_chain_rev` (31) and `b` (32–33). -/

/-- `op` -/
def op : Expr := .witness 0 0
/-- `free_in_a[j]` -/
def freeA (j : ℕ) : Expr := .witness (1 + j) 0
/-- `free_in_b` -/
def freeB : Expr := .witness 9 0
/-- `free_in_c[j][k]` -/
def freeC (j k : ℕ) : Expr := .witness (10 + 2 * j + k) 0
/-- `op_is_shift` -/
def isShift : Expr := .witness 26 0
/-- `op_is_combine` -/
def isCombine : Expr := .witness 27 0
/-- `free_in_b_bit6` -/
def bit6 : Expr := .witness 28 0
/-- `free_in_b_bit7` -/
def bit7 : Expr := .witness 29 0
/-- `op_is_chain` -/
def isChain : Expr := .witness 30 0
/-- `op_is_chain_rev` -/
def isChainRev : Expr := .witness 31 0
/-- `b[k]` -/
def bHalf (k : ℕ) : Expr := .witness (32 + k) 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `flags`: the operation's family, as the lookups encode it. -/
def flags : Expr := isShift + 2 * isChain + 4 * isChainRev + 8 * isCombine

/-- The lookup of byte `j`. -/
def lookupByte (j : ℕ) : BusTerm :=
  extLookup op ((j : Expr) + 8 * flags) (freeA j) freeB (freeC j 0) (freeC j 1)

/-- The forward byte chain: the count entering byte `j` is that entering byte `j - 1` plus its
increment, from 0 at byte 0. -/
def chainFwd : List Expr :=
  (isChain * freeC 0 1) ::
    (List.range 7).map fun j => isChain * (freeC (j + 1) 1 - freeC j 1 - freeC j 0)

/-- The reverse byte chain: the count entering byte `j` is that entering byte `j + 1` plus its
increment, from 0 at byte 7. -/
def chainRev : List Expr :=
  (isChainRev * freeC 7 1) ::
    (List.range 7).map fun j => isChainRev * (freeC j 1 - freeC (j + 1) 1 - freeC (j + 1) 0)

/-- `a[k]`: half `k` of the bytes, as a 32-bit value. -/
def aHalf (k : ℕ) : Expr :=
  freeA (4 * k) + 256 * freeA (4 * k + 1) + 65536 * freeA (4 * k + 2) +
    16777216 * freeA (4 * k + 3)

/-- `c[k]`: the sum of the halves `k` of the parts. -/
def cSum (k : ℕ) : Expr :=
  freeC 0 k + freeC 1 k + freeC 2 k + freeC 3 k + freeC 4 k + freeC 5 k + freeC 6 k + freeC 7 k

/-- `c_res[1]`: the high half of the result, 0 for the byte chains. -/
def cRes1 : Expr := (1 - isChain - isChainRev) * cSum 1

/-- `shift_mode_b`: the shift amount, from its low 6 bits, bits 6 and 7, and bits 8 to 31. -/
def shiftModeB : Expr := freeB + bit6 * 64 + bit7 * 128 + 256 * bHalf 0

/-- `op_a[0]` -/
def opA0 : Expr := (isShift + isCombine) * (aHalf 0 - bHalf 0) + bHalf 0
/-- `op_a[1]` -/
def opA1 : Expr := isShift * (aHalf 1 - bHalf 1) + isCombine * (bHalf 0 - bHalf 1) + bHalf 1
/-- `op_b[0]` -/
def opB0 : Expr := isShift * (shiftModeB - aHalf 0) + isCombine * (aHalf 1 - aHalf 0) + aHalf 0
/-- `op_b[1]` -/
def opB1 : Expr := (isShift + isCombine) * (bHalf 1 - aHalf 1) + aHalf 1

/-- `proves_operation(op:, a: op_a, b: op_b, c: c_res)` -/
def proveOp : BusTerm := provesOperation op [opA0, opA1] [opB0, opB1] [cSum 0, cRes1]

/-- `range_check(b[0], 0, 2²⁴ - 1, sel: op_is_shift)`: bits 8 to 31 of a shift amount. -/
def rangeB0 : BusTerm := rangeCheck (bHalf 0) 0 (2 ^ 24 - 1) isShift

/-- `assumes_padding_operation(op: OP_SIGNEXTEND_B, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_SIGNEXTEND_B) (paddingSize := .airval 0)

end BinaryExtension

open BinaryExtension in
/-- ZisK's Binary Extension, one lane per row. -/
def binaryExtensionAir : Air where
  name := "BinaryExtension"
  N := 2 ^ 22
  witness := ["op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++ ["free_in_b"] ++
    (List.range 8).flatMap (fun j => [s!"free_in_c[{j}][0]", s!"free_in_c[{j}][1]"]) ++
    ["op_is_shift", "op_is_combine", "free_in_b_bit6", "free_in_b_bit7", "op_is_chain",
      "op_is_chain_rev", "b[0]", "b[1]"]
  airvals := ["padding_size"]
  constraints := [boolean isShift, boolean isCombine, boolean bit6, boolean bit7,
    boolean isChain, boolean isChainRev] ++ chainFwd ++ chainRev
  busTerms := (List.range 8).map lookupByte ++ [rangeB0, proveOp, padding]

open BinaryExtension in
/-- The lookups of a row, read back as rows of the table. -/
theorem binaryExtensionAir_row_lookups {channels : Channels (ZMod p)}
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {buses : List ℕ}
    (hg : binaryExtensionAir.Guarantees channels buses publics inst)
    (hbus : BINARY_EXTENSION_TABLE_BUS_ID ∈ buses) {i : ℕ}
    (hi : i < binaryExtensionAir.N) (j : ℕ) (hj : j < 8) :
    ExtRow (inst.witness 0 i).val ((j : ZMod p) + 8 * (inst.witness 26 i + 2 * inst.witness 30 i +
      4 * inst.witness 31 i + 8 * inst.witness 27 i)).val (inst.witness (1 + j) i).val
      (inst.witness 9 i).val (inst.witness (10 + 2 * j) i).val
      (inst.witness (10 + 2 * j + 1) i).val := by
  have g := extLookup_guarantees h_table
    (Air.guarantees_of_rowTerm hg (t := lookupByte j)
      (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩),
        by simp [lookupByte]⟩)
      (by simpa [lookupByte] using hbus) hi)
  simpa [flags, op, freeA, freeB, freeC, isShift, isChain, isChainRev, isCombine,
    Air.eval_witness_cur _ _ hi] using g

open BinaryExtension in
/-- The flag columns of a row are bits. -/
theorem binaryExtensionAir_row_bits [Fact p.Prime] {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : binaryExtensionAir.ConstraintsHold publics inst) {i : ℕ} (hi : i < binaryExtensionAir.N) :
    (inst.witness 26 i = 0 ∨ inst.witness 26 i = 1) ∧ (inst.witness 27 i = 0 ∨ inst.witness 27 i = 1) ∧
      (inst.witness 28 i = 0 ∨ inst.witness 28 i = 1) ∧
      (inst.witness 29 i = 0 ∨ inst.witness 29 i = 1) ∧
      (inst.witness 30 i = 0 ∨ inst.witness 30 i = 1) ∧
      (inst.witness 31 i = 0 ∨ inst.witness 31 i = 1) := by
  have b (c : ℕ) (hm : boolean (.witness c 0) ∈ binaryExtensionAir.constraints) :
      inst.witness c i = 0 ∨ inst.witness c i = 1 := by
    have h := hc _ hm i hi
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Air.eval_witness_cur _ _ hi, mul_eq_zero, sub_eq_zero] at h
    exact h.imp id Eq.symm
  exact ⟨b 26 (by simp [binaryExtensionAir, isShift]), b 27 (by simp [binaryExtensionAir, isCombine]),
    b 28 (by simp [binaryExtensionAir, bit6]), b 29 (by simp [binaryExtensionAir, bit7]),
    b 30 (by simp [binaryExtensionAir, isChain]), b 31 (by simp [binaryExtensionAir, isChainRev])⟩

open BinaryExtension in
/-- The byte chains of a row: where `op_is_chain` is 1, the count entering byte 0 is 0, and each
next one is the one before plus the part of the byte before; where `op_is_chain_rev` is 1, the same
from byte 7 down. -/
theorem binaryExtensionAir_row_chains {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : binaryExtensionAir.ConstraintsHold publics inst) {i : ℕ} (hi : i < binaryExtensionAir.N) :
    inst.witness 30 i * inst.witness 11 i = 0 ∧
      (∀ j < 7, inst.witness 30 i * (inst.witness (10 + 2 * (j + 1) + 1) i -
        inst.witness (10 + 2 * j + 1) i - inst.witness (10 + 2 * j) i) = 0) ∧
      inst.witness 31 i * inst.witness 25 i = 0 ∧
      (∀ j < 7, inst.witness 31 i * (inst.witness (10 + 2 * j + 1) i -
        inst.witness (10 + 2 * (j + 1) + 1) i - inst.witness (10 + 2 * (j + 1)) i) = 0) := by
  have cst (e : Expr) (he : e ∈ binaryExtensionAir.constraints) :
      e.eval (binaryExtensionAir.env publics inst) i = 0 := hc e he i hi
  refine ⟨?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · simpa [isChain, freeC, Air.eval_witness_cur _ _ hi] using
      cst (isChain * freeC 0 1) (by simp [binaryExtensionAir, chainFwd])
  · simpa [isChain, freeC, Air.eval_witness_cur _ _ hi] using
      cst (isChain * (freeC (j + 1) 1 - freeC j 1 - freeC j 0))
        (by simp only [binaryExtensionAir, chainFwd, List.mem_append, List.mem_cons, List.mem_map,
          List.mem_range]; exact .inl (.inr (.inr ⟨j, hj, rfl⟩)))
  · simpa [isChainRev, freeC, Air.eval_witness_cur _ _ hi] using
      cst (isChainRev * freeC 7 1) (by simp [binaryExtensionAir, chainRev])
  · simpa [isChainRev, freeC, Air.eval_witness_cur _ _ hi] using
      cst (isChainRev * (freeC j 1 - freeC (j + 1) 1 - freeC (j + 1) 0))
        (by simp only [binaryExtensionAir, chainRev, List.mem_append, List.mem_cons, List.mem_map,
          List.mem_range]; exact .inr (.inr ⟨j, hj, rfl⟩))

/-- Eight field elements add up to the sum of their values, when it is below `p`. -/
theorem val_sum8 [Fact p.Prime] {x0 x1 x2 x3 x4 x5 x6 x7 : ZMod p}
    (h : x0.val + x1.val + x2.val + x3.val + x4.val + x5.val + x6.val + x7.val < p) :
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7).val =
      x0.val + x1.val + x2.val + x3.val + x4.val + x5.val + x6.val + x7.val := by
  rw [← val_natCast_of_lt h]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- A lookup of byte `j`, decoded: with the four flag columns bits, the offset is `j`, the flags
are the operation's family, and the part is the operation's on the byte at offset `j`. -/
theorem decode_lookup [Fact p.Prime] (hp : 2 ^ 8 < p) {j : ℕ} (hj : j < 8)
    {op a b c0 c1 f1 f2 f4 f8 : ZMod p} (h1 : f1.val ≤ 1) (h2 : f2.val ≤ 1) (h4 : f4.val ≤ 1)
    (h8 : f8.val ≤ 1)
    (h : ExtRow op.val ((j : ZMod p) + 8 * (f1 + 2 * f2 + 4 * f4 + 8 * f8)).val a.val b.val
      c0.val c1.val) :
    op.val ∈ extOps ∧ a.val < 2 ^ 8 ∧ f1.val + 2 * f2.val + 4 * f4.val + 8 * f8.val = extFlags op.val ∧
      ∃ x < 2 ^ 6, b.val = (if extFlags op.val = 1 then x else 0) ∧
        c0.val = extOut op.val j a.val b.val
          (if extFlags op.val = 2 ∨ extFlags op.val = 4 then x else 0) % 2 ^ 32 ∧
        c1.val = extOut op.val j a.val b.val
          (if extFlags op.val = 2 ∨ extFlags op.val = 4 then x else 0) / 2 ^ 32 % 2 ^ 32 := by
  obtain ⟨hop, ha, off, hoff, x, hx, hoaf, hb, hc0, hc1⟩ := h
  -- the offset and flags, read back without wrapping
  have e : (j : ZMod p) + 8 * (f1 + 2 * f2 + 4 * f4 + 8 * f8) =
      ((j + 8 * (f1.val + 2 * f2.val + 4 * f4.val + 8 * f8.val) : ℕ) : ZMod p) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [e, val_natCast_of_lt (by omega)] at hoaf
  have hoj : off = j := by omega
  subst hoj
  exact ⟨hop, ha, by omega, x, hx, hb, hc0, hc1⟩

/-- Binary Extension is sound in every system that gives the operation bus, the binary extension
table bus and the 24-bit range bus their meanings.

Binary Extension relies on the table and the range bus, and its spec is `True`, so its soundness
reduces to its interactions meeting their requirements, given that its lookups are rows of the
table and its range check holds where it is on. On each row it makes eight lookups, a range check
and one operation push, and each instance makes one padding term:

* The lookups and the range check are pulls, with no requirement: the range check's selector,
  `op_is_shift`, is a bit.
* The operation push must establish the operation's meaning. With the flag columns bits, each
  lookup decodes (`decode_lookup`) to the part of the byte at its offset, and the flags to the
  operation's family (`ext_cases`).
  - Families 1, 8 and 0 (`laneOps`): the byte chains are off, so the parts take no count, and the
    high half of the result is the sum of the high halves. In family 1, `a` is the bytes and `b`
    the shift amount, whose low 6 bits are `free_in_b`, since its bits 8 to 31 are range-checked
    below `2²⁴` and it does not wrap around; in family 8, the packs, the low halves of `a` and `b`
    are the low and the high four bytes, and their high halves `b[0]`, `b[1]` are free, but a pack
    does not read them; in family 0, `b` is the bytes. The parts make what the operation computes
    (`lane_ext`), each half below `2³²`, so their sums do not wrap around either, since `p > 2³²`.
  - Families 2 and 4, the zero counts (`chainOps`): `b` is the bytes, and each part carries the
    byte's count in its low half and the count entering the byte in its high half. The chain
    constraints of the family that is on tie the counts from byte to byte
    (`binaryExtensionAir_row_chains`), and along the chain the counts add up to what the operation
    computes (`chain_ext`); the high half of the result is 0.
* The padding term carries `SIGNEXTEND_B(0, 0) = 0` with flag 0, which is true whatever its
  multiplicity. -/
theorem binaryExtensionAir_soundness [Fact p.Prime] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (hp : 2 ^ 32 < p) :
    binaryExtensionAir.Soundness channels
      [BINARY_EXTENSION_TABLE_BUS_ID, rangeBusId 0 (2 ^ 24 - 1)] fun _ _ => True := by
  open BinaryExtension in
  apply Air.soundness_of_rows
  · intro publics inst hc hg i hi x hx
    have hp8 : 2 ^ 8 < p := by omega
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have ht' := (List.mem_filter.1 ht).1
    simp only [binaryExtensionAir, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at ht'
    -- the flag columns are bits
    obtain ⟨b26, b27, b28, b29, b30, b31⟩ := binaryExtensionAir_row_bits hc hi
    rcases ht' with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · -- the lookups are pulls, with no requirement
      exact extLookup_requirements h_table _ _ _ _ _ _ _ _
    · -- the range check is a pull, its selector a bit
      exact rangeCheck_requirements_sel h_range _ _ _ _
        (by simpa [isShift, Air.eval_witness_cur _ _ hi] using b26)
    · show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
      rw [h_op]
      intro _ _ _
      simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, proveOp, lookupProves]
      have : Fact (1 < p) := ⟨by omega⟩
      have ev (c : ℕ) : (Expr.witness c 0).eval (binaryExtensionAir.env publics inst) i =
          inst.witness c i := Air.eval_witness_cur _ _ hi
      intro hm _ _ _ _
      rw [show op.eval (binaryExtensionAir.env publics inst) i = inst.witness 0 i from ev 0] at hm ⊢
      -- the lookups, decoded
      have hv (c : ℕ) (h : inst.witness c i = 0 ∨ inst.witness c i = 1) :
          (inst.witness c i).val ≤ 1 := by
        rcases h with h | h <;> simp [h, ZMod.val_one]
      have d (j : ℕ) (hj : j < 8) := decode_lookup hp8 hj (hv 26 b26) (hv 30 b30) (hv 31 b31)
        (hv 27 b27) (binaryExtensionAir_row_lookups h_table hg (by simp) hi j hj)
      obtain ⟨hext, -, hF, x0, hx0, hb0, -⟩ := d 0 (by norm_num)
      have z (c : ℕ) (h : inst.witness c i = 0 ∨ inst.witness c i = 1) (h0 : (inst.witness c i).val = 0) :
          inst.witness c i = 0 := (ZMod.val_eq_zero _).1 h0
      have o (c : ℕ) (h : inst.witness c i = 0 ∨ inst.witness c i = 1) (h1 : (inst.witness c i).val = 1) :
          inst.witness c i = 1 := h.resolve_left fun h0 => by rw [h0, ZMod.val_zero] at h1; omega
      have v26 := hv 26 b26
      have v27 := hv 27 b27
      have v30 := hv 30 b30
      have v31 := hv 31 b31
      -- the shift amount, below `2⁶`
      set s := (inst.witness 9 i).val with hs_def
      have hs : s < 64 := by split_ifs at hb0 <;> omega
      -- the bytes and the halves of the parts
      set av : ℕ → ℕ := fun j => (inst.witness (1 + j) i).val with hav
      set c0 : ℕ → ℕ := fun j => (inst.witness (10 + 2 * j) i).val with hc0
      set c1 : ℕ → ℕ := fun j => (inst.witness (10 + 2 * j + 1) i).val with hc1
      have ha (j : ℕ) (hj : j < 8) : av j < 256 := (d j hj).2.1
      -- the field elements the message carries
      have eA0 : (aHalf 0).eval (binaryExtensionAir.env publics inst) i =
          inst.witness 1 i + 256 * inst.witness 2 i + 65536 * inst.witness 3 i +
            16777216 * inst.witness 4 i := by simp [aHalf, freeA, ev]
      have eA1 : (aHalf 1).eval (binaryExtensionAir.env publics inst) i =
          inst.witness 5 i + 256 * inst.witness 6 i + 65536 * inst.witness 7 i +
            16777216 * inst.witness 8 i := by simp [aHalf, freeA, ev]
      have bytes (j : ℕ) (hj : j < 8) : (inst.witness (1 + j) i).val < 2 ^ 8 := ha j hj
      have vA0 : (inst.witness 1 i + 256 * inst.witness 2 i + 65536 * inst.witness 3 i +
          16777216 * inst.witness 4 i).val = av 0 + 256 * av 1 + 65536 * av 2 + 16777216 * av 3 :=
        val_bytes4 hp (bytes 0 (by norm_num)) (bytes 1 (by norm_num)) (bytes 2 (by norm_num))
          (bytes 3 (by norm_num))
      have vA1 : (inst.witness 5 i + 256 * inst.witness 6 i + 65536 * inst.witness 7 i +
          16777216 * inst.witness 8 i).val = av 4 + 256 * av 5 + 65536 * av 6 + 16777216 * av 7 :=
        val_bytes4 hp (bytes 4 (by norm_num)) (bytes 5 (by norm_num)) (bytes 6 (by norm_num))
          (bytes 7 (by norm_num))
      have eBytes : bytesN av 8 = av 0 + 256 * av 1 + 65536 * av 2 + 16777216 * av 3 +
          2 ^ 32 * (av 4 + 256 * av 5 + 65536 * av 6 + 16777216 * av 7) := by
        simp only [bytesN]; ring
      have eC0 : (cSum 0).eval (binaryExtensionAir.env publics inst) i = inst.witness 10 i +
          inst.witness 12 i + inst.witness 14 i + inst.witness 16 i + inst.witness 18 i +
          inst.witness 20 i + inst.witness 22 i + inst.witness 24 i := by simp [cSum, freeC, ev]
      -- no operation of the table is `PUBOUT`
      have hpub : (inst.witness 0 i).val ≠ OP_PUBOUT := fun h => by
        rw [h] at hext
        exact absurd hext (by decide)
      rcases ext_cases hext with ⟨hlane, hF01⟩ | ⟨hchain, hF24⟩
      · -- an operation whose result is the sum of its parts: no byte chain
        have h30 := z 30 b30 (by omega)
        have h31 := z 31 b31 (by omega)
        rw [h30, h31, ZMod.val_zero] at hF
        simp only [mul_zero, add_zero] at hF
        -- the parts take no count
        have hpart (j : ℕ) (hj : j < 8) :
            c0 j = extOut (inst.witness 0 i).val j (av j) s 0 % 2 ^ 32 ∧
              c1 j = extOut (inst.witness 0 i).val j (av j) s 0 / 2 ^ 32 % 2 ^ 32 := by
          obtain ⟨-, -, -, x, -, -, e0, e1⟩ := d j hj
          have hacc : (if extFlags (inst.witness 0 i).val = 2 ∨ extFlags (inst.witness 0 i).val = 4
              then x else 0) = 0 := ite_eq_right (by omega)
          rw [hacc] at e0 e1
          exact ⟨e0, e1⟩
        -- the operands, by family
        have hAB : if extFlags (inst.witness 0 i).val = 1 then
            limbs (opA0.eval (binaryExtensionAir.env publics inst) i)
              (opA1.eval (binaryExtensionAir.env publics inst) i) = bytesN av 8 ∧
            limbs (opB0.eval (binaryExtensionAir.env publics inst) i)
              (opB1.eval (binaryExtensionAir.env publics inst) i) % 64 = s
          else if extFlags (inst.witness 0 i).val = 8 then
            limbs (opA0.eval (binaryExtensionAir.env publics inst) i)
              (opA1.eval (binaryExtensionAir.env publics inst) i) % 2 ^ 32 = bytesN av 4 ∧
            limbs (opB0.eval (binaryExtensionAir.env publics inst) i)
              (opB1.eval (binaryExtensionAir.env publics inst) i) % 2 ^ 32 =
                bytesN (fun j => av (j + 4)) 4
          else limbs (opB0.eval (binaryExtensionAir.env publics inst) i)
              (opB1.eval (binaryExtensionAir.env publics inst) i) = bytesN av 8 := by
          obtain hE | hE | hE := hF01
          · -- a sign extension, `REV8`, `ORC_B` or a population count: `b` is the bytes
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            have h26 : inst.witness 26 i = 0 := z 26 b26 (by omega)
            have h27 : inst.witness 27 i = 0 := z 27 b27 (by omega)
            have eB0 : opB0.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 0).eval (binaryExtensionAir.env publics inst) i := by
              simp [opB0, isShift, isCombine, ev, h26, h27]
            have eB1 : opB1.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 1).eval (binaryExtensionAir.env publics inst) i := by
              simp [opB1, isShift, isCombine, ev, h26, h27]
            rw [limbs, eB0, eB1, eA0, eA1, vA0, vA1, eBytes]
          · -- a shift: `a` is the bytes, and the low 6 bits of `b` are `free_in_b`
            rw [ite_eq_left hE]
            have h26 : inst.witness 26 i = 1 := o 26 b26 (by omega)
            have h27 : inst.witness 27 i = 0 := z 27 b27 (by omega)
            have eA0' : opA0.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 0).eval (binaryExtensionAir.env publics inst) i := by
              simp [opA0, isShift, isCombine, ev, h26, h27]
            have eA1' : opA1.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 1).eval (binaryExtensionAir.env publics inst) i := by
              simp [opA1, isShift, isCombine, ev, h26, h27]
            have eB0 : opB0.eval (binaryExtensionAir.env publics inst) i = inst.witness 9 i +
                inst.witness 28 i * 64 + inst.witness 29 i * 128 + 256 * inst.witness 32 i := by
              simp [opB0, shiftModeB, isShift, isCombine, freeB, bit6, bit7, bHalf, ev, h26, h27]
            have eB1 : opB1.eval (binaryExtensionAir.env publics inst) i = inst.witness 33 i := by
              simp [opB1, isShift, isCombine, bHalf, ev, h26, h27]
            -- bits 8 to 31 of the shift amount, range-checked where `op_is_shift` is 1
            have hr := rangeCheck_guarantees_sel h_range (e := bHalf 0) (sel := isShift)
              (by simp [isShift, ev, h26]) (Air.guarantees_of_rowTerm hg (t := rangeB0)
                (List.mem_filter.2 ⟨by simp [binaryExtensionAir], by simp [rangeB0]⟩)
                (by simp [rangeB0]) hi)
            simp only [bHalf, ev, Nat.add_zero] at hr
            have v28 := hv 28 b28
            have v29 := hv 29 b29
            have vB0 : (inst.witness 9 i + inst.witness 28 i * 64 + inst.witness 29 i * 128 +
                256 * inst.witness 32 i).val = s + (inst.witness 28 i).val * 64 +
                  (inst.witness 29 i).val * 128 + 256 * (inst.witness 32 i).val := by
              rw [← val_natCast_of_lt (p := p) (show s + (inst.witness 28 i).val * 64 +
                (inst.witness 29 i).val * 128 + 256 * (inst.witness 32 i).val < p by omega)]
              congr 1
              push_cast
              simp only [hs_def, ZMod.natCast_zmod_val]
            refine ⟨by rw [limbs, eA0', eA1', eA0, eA1, vA0, vA1, eBytes], ?_⟩
            rw [limbs, eB0, eB1, vB0]
            omega
          · -- a pack: the low halves of `a` and `b` are the low and the high four bytes
            rw [ite_eq_right (by omega), ite_eq_left hE]
            have h26 : inst.witness 26 i = 0 := z 26 b26 (by omega)
            have h27 : inst.witness 27 i = 1 := o 27 b27 (by omega)
            have eA0' : opA0.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 0).eval (binaryExtensionAir.env publics inst) i := by
              simp [opA0, isShift, isCombine, ev, h26, h27]
            have eB0 : opB0.eval (binaryExtensionAir.env publics inst) i =
                (aHalf 1).eval (binaryExtensionAir.env publics inst) i := by
              simp [opB0, isShift, isCombine, ev, h26, h27]
            have e4 : bytesN av 4 = av 0 + 256 * av 1 + 65536 * av 2 + 16777216 * av 3 := by
              simp only [bytesN]; ring
            have e4' : bytesN (fun j => av (j + 4)) 4 =
                av 4 + 256 * av 5 + 65536 * av 6 + 16777216 * av 7 := by
              simp only [bytesN]; ring
            have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
            have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
            have := ha 6 (by norm_num); have := ha 7 (by norm_num)
            refine ⟨?_, ?_⟩
            · rw [limbs, eA0', eA0, vA0, e4]; omega
            · rw [limbs, eB0, eA1, vA1, e4']; omega
        -- the lane
        obtain ⟨l0, l1, l⟩ := laneOk_sums (lane_ext hlane ha hs hAB) (c0 := c0) (c1 := c1)
          (fun j hj => (hpart j hj).1) (fun j hj => (hpart j hj).2)
        simp only [hc0, hc1, Nat.reduceMul, Nat.reduceAdd] at l0 l1 l
        have eC1 : cRes1.eval (binaryExtensionAir.env publics inst) i = inst.witness 11 i +
            inst.witness 13 i + inst.witness 15 i + inst.witness 17 i + inst.witness 19 i +
            inst.witness 21 i + inst.witness 23 i + inst.witness 25 i := by
          simp [cRes1, cSum, freeC, isChain, isChainRev, ev, h30, h31]
        rw [eC0, eC1, val_sum8 (by omega), val_sum8 (by omega)]
        refine ⟨l0, l1, ?_, ?_, opPublic_of_ne hpub⟩
        · rw [limbs, val_sum8 (by omega), val_sum8 (by omega), l, (opResult_of_ext hext).1]
        · rw [(opResult_of_ext hext).2, Nat.cast_zero]
      · -- a zero count: no shift amount, and `b` is the bytes
        have h26 := z 26 b26 (by omega)
        have h27 := z 27 b27 (by omega)
        have hs0 : s = 0 := by rw [hb0, ite_eq_right (by omega)]
        -- each part: its count in the low half, and the count entering the byte in the high half
        have hpart (j : ℕ) (hj : j < 8) : c1 j < 64 ∧ c0 j ≤ 8 ∧
            c0 j = extOut (inst.witness 0 i).val j (av j) 0 (c1 j) % 2 ^ 32 := by
          obtain ⟨-, -, -, x, hx, -, e0, e1⟩ := d j hj
          rw [ite_eq_left hF24, hs0] at e0 e1
          obtain ⟨h1, h2⟩ := chain_part hchain (j := j) (b := 0) (ha j hj) hx
          have hx' : c1 j = x := e1.trans h1
          refine ⟨by omega, show (inst.witness (10 + 2 * j) i).val ≤ 8 by rw [e0]; exact h2, ?_⟩
          rw [hx']
          exact e0
        -- the chain: from 0 at its start, each count is the one before plus the part before
        obtain ⟨cf0, cf, cr7, cr⟩ := binaryExtensionAir_row_chains hc hi
        have hch : if extFlags (inst.witness 0 i).val = 2 then
            c1 0 = 0 ∧ ∀ k < 7, c1 (k + 1) = c1 k + c0 k
          else c1 7 = 0 ∧ ∀ k < 7, c1 k = c1 (k + 1) + c0 (k + 1) := by
          rcases hF24 with hE | hE
          · rw [ite_eq_left hE]
            have h30 : inst.witness 30 i = 1 := o 30 b30 (by omega)
            simp only [h30, one_mul] at cf0 cf
            refine ⟨show (inst.witness 11 i).val = 0 by rw [cf0, ZMod.val_zero], fun k hk => ?_⟩
            have e := cf k hk
            rw [sub_sub, sub_eq_zero] at e
            have := hpart k (by omega)
            show (inst.witness (10 + 2 * (k + 1) + 1) i).val =
              (inst.witness (10 + 2 * k + 1) i).val + (inst.witness (10 + 2 * k) i).val
            rw [e, ZMod.val_add_of_lt (by simp only [hc0, hc1] at this; omega)]
          · rw [ite_eq_right (by omega)]
            have h31 : inst.witness 31 i = 1 := o 31 b31 (by omega)
            simp only [h31, one_mul] at cr7 cr
            refine ⟨show (inst.witness 25 i).val = 0 by rw [cr7, ZMod.val_zero], fun k hk => ?_⟩
            have e := cr k hk
            rw [sub_sub, sub_eq_zero] at e
            have := hpart (k + 1) (by omega)
            show (inst.witness (10 + 2 * k + 1) i).val =
              (inst.witness (10 + 2 * (k + 1) + 1) i).val + (inst.witness (10 + 2 * (k + 1)) i).val
            rw [e, ZMod.val_add_of_lt (by simp only [hc0, hc1] at this; omega)]
        -- `b` is the bytes
        have eB0 : opB0.eval (binaryExtensionAir.env publics inst) i =
            (aHalf 0).eval (binaryExtensionAir.env publics inst) i := by
          simp [opB0, isShift, isCombine, ev, h26, h27]
        have eB1 : opB1.eval (binaryExtensionAir.env publics inst) i =
            (aHalf 1).eval (binaryExtensionAir.env publics inst) i := by
          simp [opB1, isShift, isCombine, ev, h26, h27]
        have hB : limbs (opB0.eval (binaryExtensionAir.env publics inst) i)
            (opB1.eval (binaryExtensionAir.env publics inst) i) = bytesN av 8 := by
          rw [limbs, eB0, eB1, eA0, eA1, vA0, vA1, eBytes]
        have hsum := chain_ext hchain
          (A := limbs (opA0.eval (binaryExtensionAir.env publics inst) i)
          (opA1.eval (binaryExtensionAir.env publics inst) i)) ha hB hch fun k hk =>
            (hpart k hk).2.2
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, Nat.reduceMul,
          Nat.reduceAdd] at hsum
        -- the high half of the result is 0: one of the chains is on
        have eC1 : cRes1.eval (binaryExtensionAir.env publics inst) i = 0 := by
          have h3031 : inst.witness 30 i + inst.witness 31 i = 1 := by
            rcases hF24 with hE | hE
            · rw [o 30 b30 (by omega), z 31 b31 (by omega), add_zero]
            · rw [z 30 b30 (by omega), o 31 b31 (by omega), zero_add]
          simp only [cRes1, isChain, isChainRev, Expr.eval_mul, Expr.eval_sub, Expr.eval_one, ev]
          rw [sub_sub, h3031, sub_self, zero_mul]
        have hle (k : ℕ) (hk : k < 8) : (inst.witness (10 + 2 * k) i).val ≤ 8 := (hpart k hk).2.1
        have := hle 0 (by norm_num); have := hle 1 (by norm_num); have := hle 2 (by norm_num)
        have := hle 3 (by norm_num); have := hle 4 (by norm_num); have := hle 5 (by norm_num)
        have := hle 6 (by norm_num); have := hle 7 (by norm_num)
        simp only [Nat.reduceMul, Nat.reduceAdd] at *
        rw [eC0, eC1, val_sum8 (by omega), ZMod.val_zero]
        refine ⟨by omega, by norm_num, ?_, ?_, opPublic_of_ne hpub⟩
        · rw [limbs, val_sum8 (by omega), ZMod.val_zero, mul_zero, add_zero, hsum,
            (opResult_of_ext hext).1]
        · rw [(opResult_of_ext hext).2, Nat.cast_zero]
    · -- the padding is an instance term
      simp [padding, Air.rowTerms] at ht
  · -- the padding: it pulls `padding_size` copies of `SIGNEXTEND_B(0, 0) = 0`; whatever its
    -- multiplicity, that message is true
    intro _ inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, binaryExtensionAir, lookupByte, rangeB0,
      proveOp, padding] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    intro _
    have h := opResult_of_ext (op := OP_SIGNEXTEND_B) (a := 0) (b := 0) (by simp [extOps])
    exact (opSpec_iff (by omega) (by simp [modelledOps, extOps])).2
      ⟨by rw [h.1]; simp [extResult, sextBits, opcodes], by rw [h.2]; simp,
        opPublic_of_ne (by simp [opcodes])⟩
  · -- the spec is `True`
    intros
    trivial

/-- Binary Extension relies on the binary extension table and the 24-bit range bus, and adds
requirements to the operation bus only: its lookups and its range check are pulls. -/
def binaryExtensionFormal [Fact p.Prime] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_EXTENSION_TABLE_BUS_ID = binaryExtensionTable.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 24 - 1)) = (rangeChannel 0 (2 ^ 24 - 1)).toRaw)
    (hp : 2 ^ 32 < p) : FormalAir (ZMod p) channels where
  air := binaryExtensionAir
  guaranteeBuses := [BINARY_EXTENSION_TABLE_BUS_ID, rangeBusId 0 (2 ^ 24 - 1)]
  soundness := binaryExtensionAir_soundness channels h_op h_table h_range hp
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ _ inst hc i hi
    simp only [binaryExtensionAir, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · exact extLookup_requirements h_table _ _ _ _ _ _ _ _
    · have hi : i < binaryExtensionAir.N := hi rfl
      exact rangeCheck_requirements_sel h_range _ _ _ _
        (by simpa [BinaryExtension.isShift, Air.eval_witness_cur _ _ hi] using
          (binaryExtensionAir_row_bits hc hi).1)
    all_goals simp [BinaryExtension.proveOp, BinaryExtension.padding] at hQ)

end Zisk
