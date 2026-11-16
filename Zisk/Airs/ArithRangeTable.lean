import Mathlib.Tactic.IntervalCases
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.Operations

/-!
# The arithmetic range table

ZisK's `state-machines/arith/pil/arith_range_table.pil`: the ranges Arith checks its chunks and
carries against.

```
const int ARITH_RANGE_CARRY = 100;

airtemplate ArithRangeTable(const int N) {
    const int MIN_CARRY_RANGE = -262142;
    const int MAX_CARRY_RANGE = 262142;
    const int CARRY_RANGE_SIZE = MAX_CARRY_RANGE - MIN_CARRY_RANGE + 1;

    const int FULL = 2**16;
    const int POS = 2**15;
    const int NEG = 2**15;

    const int FULL_RANGES = 12;
    const int POS_RANGES = 3;
    const int NEG_RANGES = 5;

    const int ROWS = FULL_RANGES * FULL + POS_RANGES * POS + NEG_RANGES * NEG + CARRY_RANGE_SIZE;

    col fixed RANGE_ID = [1:FULL, 3:FULL..6:FULL, 8:FULL, 10:FULL..12:FULL, 14:FULL, 16:FULL, 18:FULL,
                          9:POS, 13:POS, 15:POS,
                          0:NEG, 2:NEG, 7:NEG, 17:NEG, 19:NEG,
                          ARITH_RANGE_CARRY...];

    col fixed RANGE_VALUES = [[0x0000..0xFFFF]:FULL_RANGES,
                              [0x0000..0x7FFF]:POS_RANGES,
                              [0x8000..0xFFFF]:NEG_RANGES,
                              [MIN_CARRY_RANGE..MAX_CARRY_RANGE]...];

    col witness multiplicity;

    lookup_proves(ARITH_RANGE_TABLE_ID, [RANGE_ID, RANGE_VALUES], multiplicity);
}

function arith_range_table_assumes(const expr range_type, const expr value) {
    lookup_assumes(ARITH_RANGE_TABLE_ID, [range_type, value]);
}
```

The table has 20 *slots*, each a range: `FULL` (a 16-bit chunk), `POS` (a 16-bit chunk with its
top bit clear) or `NEG` (one with its top bit set), and one carry range, signed. Arith reads the
range of a chunk at a slot it computes from its flags (`Zisk.Arith`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- `ARITH_RANGE_CARRY`: the range id of the carries. -/
def ARITH_RANGE_CARRY : ℕ := 100

/-- `ARITH_RANGE_16_BITS`: a slot whose range is `FULL`. -/
def ARITH_RANGE_16_BITS : ℕ := 3

/-- `MAX_CARRY_RANGE`, and `-MIN_CARRY_RANGE`: the bound of a carry. -/
def MAX_CARRY : ℕ := 262142

/-- The range of each slot: `0` for `FULL`, `1` for `POS`, `2` for `NEG`. -/
def rangeSlots : List ℕ := [2, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 2]

/-- The range of slot `s`. -/
def slotRange (s : ℕ) : ℕ := rangeSlots.getD s 0

/-- `v` is in range `r`: below `2¹⁵` for `POS`, in `[2¹⁵, 2¹⁶)` for `NEG`, below `2¹⁶` for
`FULL`. -/
def InArithRange : ℕ → ℕ → Prop
  | 1, v => v < 2 ^ 15
  | 2, v => 2 ^ 15 ≤ v ∧ v < 2 ^ 16
  | _, v => v < 2 ^ 16

/-- A value in any range is a 16-bit chunk. -/
theorem InArithRange.lt {r v : ℕ} (h : InArithRange r v) : v < 2 ^ 16 := by
  unfold InArithRange at h
  split at h <;> omega

/-- Messages `[rid, v]` of the arithmetic range table: `v` is in the range of slot `rid`, or, for
`rid = ARITH_RANGE_CARRY`, a carry between `MIN_CARRY_RANGE` and `MAX_CARRY_RANGE`. -/
def arithRange : Channel (ZMod p) where
  name := "arith range"
  arity := 2
  Predicate _ v := (v[0].val < 20 ∧ InArithRange (slotRange v[0].val) v[1].val) ∨
    (v[0].val = ARITH_RANGE_CARRY ∧
      ∃ c : ℤ, -(MAX_CARRY : ℤ) ≤ c ∧ c ≤ MAX_CARRY ∧ v[1] = (c : ZMod p))

/-! ## Looking up the table -/

/-- `arith_range_table_assumes(range_type, value)` -/
@[simp] def arithRangeCheck (rangeType value : Expr) : BusTerm :=
  lookupAssumes ARITH_RANGE_TABLE_ID [rangeType, value]

/-- What a range check lets its AIR assume: the value is in the range of its slot, or a carry. -/
theorem arithRangeCheck_guarantees {channels : Channels (ZMod p)}
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw)
    {rid v : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((arithRangeCheck rid v).eval env i).Guarantees (channels ARITH_RANGE_TABLE_ID) publics) :
    ((rid.eval env i).val < 20 ∧ InArithRange (slotRange (rid.eval env i).val) (v.eval env i).val) ∨
      ((rid.eval env i).val = ARITH_RANGE_CARRY ∧
        ∃ c : ℤ, -(MAX_CARRY : ℤ) ≤ c ∧ c ≤ MAX_CARRY ∧ v.eval env i = (c : ZMod p)) := by
  simpa [arithRange] using
    BusTerm.assumes_guarantees (t := arithRangeCheck ..) h_range rfl (by simp) rfl g

/-- A range check is a pull: it adds no requirement. -/
theorem arithRangeCheck_requirements {channels : Channels (ZMod p)}
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) (rid v : Expr)
    (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((arithRangeCheck rid v).eval env i).Requirements (channels ARITH_RANGE_TABLE_ID) publics :=
  BusTerm.assumes_requirements (t := arithRangeCheck ..) h_range rfl (by simp)

/-- A check at a slot whose range is known: the value is in it. -/
theorem InArithRange.of_slot {rid v : ZMod p} {s : ℕ} (hp : 2 ^ 7 < p) (hs : s < 20)
    (hrid : rid = (s : ZMod p))
    (h : (rid.val < 20 ∧ InArithRange (slotRange rid.val) v.val) ∨
      (rid.val = ARITH_RANGE_CARRY ∧
        ∃ c : ℤ, -(MAX_CARRY : ℤ) ≤ c ∧ c ≤ MAX_CARRY ∧ v = (c : ZMod p))) :
    InArithRange (slotRange s) v.val := by
  rw [hrid, val_natCast_of_lt (by omega)] at h
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · simp [ARITH_RANGE_CARRY] at h; omega

/-- A check against the carry range: the value is a carry. -/
theorem carry_of_check {rid v : ZMod p} (hp : 2 ^ 7 < p) (hrid : rid = (ARITH_RANGE_CARRY : ZMod p))
    (h : (rid.val < 20 ∧ InArithRange (slotRange rid.val) v.val) ∨
      (rid.val = ARITH_RANGE_CARRY ∧
        ∃ c : ℤ, -(MAX_CARRY : ℤ) ≤ c ∧ c ≤ MAX_CARRY ∧ v = (c : ZMod p))) :
    ∃ c : ℤ, -(MAX_CARRY : ℤ) ≤ c ∧ c ≤ MAX_CARRY ∧ v = (c : ZMod p) := by
  rw [hrid, val_natCast_of_lt (by simp [ARITH_RANGE_CARRY]; omega)] at h
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · simp [ARITH_RANGE_CARRY] at h
  · exact h

/-! ## The table -/

/-- The slots whose range is `FULL`, in the order of the table. -/
def fullSlots : List ℕ := [1, 3, 4, 5, 6, 8, 10, 11, 12, 14, 16, 18]

/-- The slots whose range is `POS`, in the order of the table. -/
def posSlots : List ℕ := [9, 13, 15]

/-- The slots whose range is `NEG`, in the order of the table. -/
def negSlots : List ℕ := [0, 2, 7, 17, 19]

/-- The end of the rows of the `FULL` ranges, `12 · 2¹⁶`: `2¹⁶` rows each. -/
def FULL_END : ℕ := 786432

/-- The end of the rows of the `POS` ranges, `FULL_END + 3 · 2¹⁵`: `2¹⁵` rows each, after the
`FULL` ones. -/
def POS_END : ℕ := 884736

/-- The end of the rows of the `NEG` ranges, `POS_END + 5 · 2¹⁵ = 2²⁰`: `2¹⁵` rows each, after
the `POS` ones. The carries follow. -/
def NEG_END : ℕ := 1048576

/-- Column `RANGE_ID` on row `i`. -/
def rangeTableId (i : ℕ) : ℕ :=
  if i < FULL_END then fullSlots.getD (i / 2 ^ 16) 0
  else if i < POS_END then posSlots.getD ((i - FULL_END) / 2 ^ 15) 0
  else if i < NEG_END then negSlots.getD ((i - POS_END) / 2 ^ 15) 0
  else ARITH_RANGE_CARRY

/-- Column `RANGE_VALUES` on row `i`. -/
def rangeTableValue (i : ℕ) : ℤ :=
  if i < FULL_END then ((i % 2 ^ 16 : ℕ) : ℤ)
  else if i < POS_END then (((i - FULL_END) % 2 ^ 15 : ℕ) : ℤ)
  else if i < NEG_END then ((2 ^ 15 + (i - POS_END) % 2 ^ 15 : ℕ) : ℤ)
  else -(MAX_CARRY : ℤ) + ((min (i - NEG_END) (2 * MAX_CARRY) : ℕ) : ℤ)

/-- The table: one row per value of each slot's range, then one per carry. -/
def arithRangeTableAir : Air where
  name := "ArithRangeTable"
  N := NEG_END + (2 * MAX_CARRY + 1)
  witness := ["multiplicity"]
  fixed := [{ name := "RANGE_ID", value := fun i => (rangeTableId i : ℤ) },
    { name := "RANGE_VALUES", value := rangeTableValue }]
  busTerms := [lookupProves ARITH_RANGE_TABLE_ID [.fixed 0 0, .fixed 1 0] (.witness 0 0)]

/-- Row `i` of the table is in the range it names: a value of the range of its slot, or a
carry. -/
theorem arithRangeTable_row (i : ℕ) :
    (rangeTableId i < 20 ∧ ∃ v : ℕ, rangeTableValue i = v ∧ InArithRange (slotRange (rangeTableId i)) v) ∨
      (rangeTableId i = ARITH_RANGE_CARRY ∧
        -(MAX_CARRY : ℤ) ≤ rangeTableValue i ∧ rangeTableValue i ≤ MAX_CARRY) := by
  have hfull : ∀ k < 12, fullSlots.getD k 0 < 20 ∧ slotRange (fullSlots.getD k 0) = 0 := by
    intro k hk; interval_cases k <;> decide
  have hpos : ∀ k < 3, posSlots.getD k 0 < 20 ∧ slotRange (posSlots.getD k 0) = 1 := by
    intro k hk; interval_cases k <;> decide
  have hneg : ∀ k < 5, negSlots.getD k 0 < 20 ∧ slotRange (negSlots.getD k 0) = 2 := by
    intro k hk; interval_cases k <;> decide
  unfold rangeTableId rangeTableValue
  unfold FULL_END POS_END NEG_END
  split_ifs with h1 h2 h3
  · -- a `FULL` slot
    obtain ⟨hlt, hr⟩ := hfull (i / 2 ^ 16) (by omega)
    refine .inl ⟨hlt, _, rfl, ?_⟩
    rw [hr]
    simp only [InArithRange]
    omega
  · -- a `POS` slot
    obtain ⟨hlt, hr⟩ := hpos ((i - 786432) / 2 ^ 15) (by omega)
    refine .inl ⟨hlt, _, rfl, ?_⟩
    rw [hr]
    simp only [InArithRange]
    omega
  · -- a `NEG` slot
    obtain ⟨hlt, hr⟩ := hneg ((i - 884736) / 2 ^ 15) (by omega)
    refine .inl ⟨hlt, _, rfl, ?_⟩
    rw [hr]
    simp only [InArithRange]
    omega
  · -- the carries
    refine .inr ⟨rfl, ?_, ?_⟩ <;> simp only [MAX_CARRY] <;> omega

/-- The table is sound in every system that gives its bus the meaning `arithRange`: row `i`
pushes `[RANGE_ID, RANGE_VALUES]`, a value in the range of its slot, or a carry, whatever its
multiplicity. Its slots and values are natural numbers read back from the field, below `2¹⁶`. -/
theorem arithRangeTableAir_soundness (channels : Channels (ZMod p))
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) (hp : 2 ^ 16 < p) :
    arithRangeTableAir.Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, arithRangeTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_range rfl rfl
    intro _
    have r : rowAt arithRangeTableAir.N i 0 = i := rowAt_zero hi
    simp only [arithRangeTableAir] at r
    simp only [arithRange, BusTerm.msgOn_getElem]
    simp [Air.env, r]
    rcases arithRangeTable_row i with ⟨hlt, v, hv, hr⟩ | ⟨hc, h1, h2⟩
    · -- a slot: its id and value are read back from the field
      left
      have hvp : v < p := by have := hr.lt; omega
      rw [hv, Int.cast_natCast, val_natCast_of_lt hvp, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hlt, hr⟩
    · -- the carry range
      right
      rw [Nat.mod_eq_of_lt (by rw [hc]; simp [ARITH_RANGE_CARRY]; omega)]
      exact ⟨hc, _, h1, h2, rfl⟩
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, arithRangeTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning `arithRange`. -/
def arithRangeTableFormal (channels : Channels (ZMod p))
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) (hp : 2 ^ 16 < p) :
    FormalAir (ZMod p) channels where
  air := arithRangeTableAir
  guaranteeBuses := []
  soundness := arithRangeTableAir_soundness channels h_range hp

end Zisk
