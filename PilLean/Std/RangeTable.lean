import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeCheck

/-!
# Range Tables

What a range bus means, and the generic table AIR that proves any range.

```pil
airtemplate RangeTable(const int N, const int min, const int max) {
    col fixed RANGE = [min..max-1, max...];
    col witness mul;
    lookup_proves(rangeBusId(min, max), [RANGE], mul);
}
```

Row `i` proves `[min + min(i, max - min)]`: the values `min, …, max` in order, then `max` on every
remaining row. Every message it proves is in the range, which needs `min ≤ max < p`. The table
is complete when `N > max - min`, so that every value of the range has a row.
-/

namespace PilLean.Std

variable {p : ℕ}

/-- Messages `[x]` with `min ≤ x ≤ max`. -/
def rangeChannel (min max : ℕ) : Channel (ZMod p) where
  name := "range"
  arity := 1
  Predicate _ v := min ≤ v[0].val ∧ v[0].val ≤ max

/-- A channel assignment that gives every range bus ID its range's meaning, and every other bus
the meaning `other` gives it. -/
def withRanges (other : ℕ → Channel (ZMod p)) (busId : ℕ) : Channel (ZMod p) :=
  if RANGE_BUS_ID_BASE ≤ busId then rangeChannel (rangeOf busId).1 (rangeOf busId).2
  else other busId

/-- `withRanges` gives the bus ID of `[min, max]` the range channel of `[min, max]`. -/
@[simp] lemma withRanges_rangeBusId (other : ℕ → Channel (ZMod p)) (min max : ℕ) :
    withRanges other (rangeBusId min max) = rangeChannel min max := by
  simp [withRanges, le_rangeBusId]

/-- `withRanges` gives a bus ID below `RANGE_BUS_ID_BASE` the channel `other` gives it. -/
lemma withRanges_of_lt (other : ℕ → Channel (ZMod p)) {busId : ℕ}
    (h : busId < RANGE_BUS_ID_BASE) : withRanges other busId = other busId := by
  simp [withRanges, Nat.not_le.2 h]

/-- What a range check lets its AIR assume: the checked value is in the range. -/
lemma rangeCheck_guarantees {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    {e : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((rangeCheck e min max).eval env i).Guarantees (channels (rangeCheck e min max).busId)
      publics) :
    min ≤ (e.eval env i).val ∧ (e.eval env i).val ≤ max := by
  simpa [rangeChannel] using BusTerm.assumes_guarantees h_channel rfl (by simp) rfl g

/-- A range check is a pull: it adds no requirement. -/
lemma rangeCheck_requirements {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (e : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((rangeCheck e min max).eval env i).Requirements (channels (rangeCheck e min max).busId)
      publics :=
  BusTerm.assumes_requirements h_channel rfl (by simp)

/-- What a range check with a selector lets its AIR assume where the selector is 1. -/
lemma rangeCheck_guarantees_sel {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    {e sel : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (hsel : sel.eval env i = 1)
    (g : ((rangeCheck e min max sel).eval env i).Guarantees
      (channels (rangeCheck e min max sel).busId) publics) :
    min ≤ (e.eval env i).val ∧ (e.eval env i).val ≤ max := by
  simpa [rangeChannel] using BusTerm.assumes_guarantees h_channel rfl (by simpa using hsel) rfl g

/-- A range check whose selector is 0 or 1 is a pull: it adds no requirement. -/
lemma rangeCheck_requirements_sel {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (e sel : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p}
    (hsel : sel.eval env i = 0 ∨ sel.eval env i = 1) :
    ((rangeCheck e min max sel).eval env i).Requirements
      (channels (rangeCheck e min max sel).busId) publics :=
  BusTerm.assumes_requirements h_channel rfl (by simpa using hsel)

/-- What a range check sent once per instance lets its AIR assume. -/
lemma rangeCheckOnce_guarantees {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    {e : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((rangeCheckOnce e min max).eval env i).Guarantees
      (channels (rangeCheckOnce e min max).busId) publics) :
    min ≤ (e.eval env i).val ∧ (e.eval env i).val ≤ max := by
  simpa [rangeChannel] using BusTerm.assumes_guarantees h_channel rfl (by simp) rfl g

/-- A range check sent once per instance is a pull. -/
lemma rangeCheckOnce_requirements {min max : ℕ} {channels : Channels (ZMod p)}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (e : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((rangeCheckOnce e min max).eval env i).Requirements
      (channels (rangeCheckOnce e min max).busId) publics :=
  BusTerm.assumes_requirements h_channel rfl (by simp)

/-- The value of `RANGE` on row `i`: `min, …, max`, then `max` on every remaining row. -/
def rangeValue (min max i : ℕ) : ℕ := min + Min.min i (max - min)

/-- When `min ≤ max`, the value of `RANGE` on every row is in `[min, max]`. -/
lemma rangeValue_mem {min max : ℕ} (h : min ≤ max) (i : ℕ) :
    min ≤ rangeValue min max i ∧ rangeValue min max i ≤ max := by
  simp only [rangeValue]
  omega

/-- The table proving `[min, max]`, on `N` rows. -/
def rangeTableAir (min max N : ℕ) : Air where
  name := "RangeTable"
  N := N
  witness := ["mul"]
  fixed := [{ name := "RANGE", value := fun i => (rangeValue min max i : ℤ) }]
  busTerms := [lookupProves (rangeBusId min max) [.fixed 0 0] (.witness 0 0)]

/-- The table is sound in every system that gives its bus the range's meaning. -/
theorem rangeTableAir_soundness (min max N : ℕ) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p))
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (h_le : min ≤ max) (hp : max < p) :
    (rangeTableAir min max N).Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · -- each row's push needs nothing: its value is in the range by construction
    intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, rangeTableAir] at hx
    subst hx
    show Interaction.Requirements (channels (rangeBusId min max)) _ _
    rw [h_channel]
    intro _ _ _
    have hi : i < N := hi
    have r : rowAt N i 0 = i := rowAt_zero hi
    have hmem := rangeValue_mem h_le i
    have hlt : rangeValue min max i < p := by omega
    simp [BusTerm.eval, Channel.toRaw, rangeChannel, Interaction.msgVector, Air.env, r,
      Nat.mod_eq_of_lt hlt, hmem]
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, rangeTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the range's meaning. -/
def rangeTableFormal (min max N : ℕ) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (h_le : min ≤ max) (hp : max < p) : FormalAir (ZMod p) channels commitment where
  air := rangeTableAir min max N
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    rangeTableAir_soundness min max N channels rank h_channel h_le hp

end PilLean.Std
