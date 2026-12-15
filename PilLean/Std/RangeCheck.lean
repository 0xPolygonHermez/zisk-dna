import Mathlib.Data.Nat.Pairing
import PilLean.Std.Lookup

/-!
# Range Checks

The table that proves a range is `PilLean.Std.rangeTableAir`.
-/

namespace PilLean.Std

/-- Bus IDs from here on belong to ranges. -/
def RANGE_BUS_ID_BASE : ℕ := 2 ^ 20

/-- The bus ID of the range `[min, max]`. -/
def rangeBusId (min max : ℕ) : ℕ := RANGE_BUS_ID_BASE + Nat.pair min max

/-- The range a range bus ID belongs to. -/
def rangeOf (busId : ℕ) : ℕ × ℕ := Nat.unpair (busId - RANGE_BUS_ID_BASE)

/-- The range of the bus ID of `[min, max]` is `[min, max]`. -/
@[simp] lemma rangeOf_rangeBusId (min max : ℕ) : rangeOf (rangeBusId min max) = (min, max) := by
  simp [rangeOf, rangeBusId]

/-- A range bus ID is always greater than or equal to `RANGE_BUS_ID_BASE`. -/
lemma le_rangeBusId (min max : ℕ) : RANGE_BUS_ID_BASE ≤ rangeBusId min max :=
  Nat.le_add_right _ _

/-- Different ranges have different bus IDs. -/
lemma rangeBusId_injective {min max min' max' : ℕ}
    (h : rangeBusId min max = rangeBusId min' max') : min = min' ∧ max = max' := by
  have := congrArg rangeOf h
  simpa using this

/-- A bus ID below `RANGE_BUS_ID_BASE` is not a range bus ID. -/
lemma rangeBusId_ne_of_lt {busId : ℕ} (h : busId < RANGE_BUS_ID_BASE) (min max : ℕ) :
    rangeBusId min max ≠ busId := by
  have := le_rangeBusId min max
  omega

/-- `range_check(expression, min, max, sel)` -/
@[simp] def rangeCheck (expression : Expr) (min max : ℕ) (sel : Expr := 1) : BusTerm :=
  lookupAssumes (rangeBusId min max) [expression] sel

/-- `range_check(expression, min, max)` of an expression of air values and constants alone. -/
@[simp] def rangeCheckOnce (expression : Expr) (min max : ℕ) : BusTerm :=
  { rangeCheck expression min max with scope := .instance }

end PilLean.Std
