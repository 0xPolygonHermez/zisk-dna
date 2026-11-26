import PilLean.Security.Air
import PilLean.Std.Fixed

/-!
# A Counter

Constraints across rows: a column that starts at 0 and counts up by one on every row.

```pil
airtemplate Counter(const int N = 2**4) {
    col fixed L1 = [1, 0...];
    col witness x;
    L1 * x === 0;                     // the first row is 0
    (x' - x - 1) * (1 - L1') === 0;   // every row is one more than the one before
}
```

The second constraint links each row to the next, so no single row says what `x` is: the proof
is an induction over the rows, from the first. On the last row `L1'` is 1, so the constraint does
not wrap around to the first row. Unlike the other isolated AIRs, the proof is not row-local
(`Air.soundness_of_rows` still splits the goal, but the spec needs the whole instance).
-/

namespace Examples.Counter

open PilLean

open PilLean.Std

namespace CounterAir

/-! Witness columns: `x` (0). Fixed columns: `L1` (0). -/

def x : Expr := .witness 0 0
/-- `x'`: the next row. -/
def x' : Expr := .witness 0 1
/-- `col fixed L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `L1'`: 1 on the last row only. -/
def L1' : Expr := .fixed 0 1

end CounterAir

open CounterAir in
def counterAir : Air where
  name := "Counter"
  N := 16  -- `2**4`
  witness := ["x"]
  fixed := [firstRow]
  constraints := [
    .sub (.mul L1 x) (.const 0),
    .sub (.mul (.sub (.sub x' x) (.const 1)) (.sub (.const 1) L1')) (.const 0) ]

variable {F : Type} [Field F]

/-- What an instance establishes: row `r` holds `r`. -/
def CounterSpec (inst : Instance F) : Prop :=
  ∀ r < 16, inst.witness 0 r = r

open CounterAir in
/-- The counter is sound over any field: its constraints give `x = r` on row `r`, by induction
from the first row. -/
theorem counterAir_soundness (channels : Channels F) (rank : Rank F) :
    counterAir.Soundness channels rank fun _ => CounterSpec := by
  have hL1 : counterAir.fixed[0]? = some firstRow := rfl
  have hN : counterAir.N = 16 := rfl
  apply Air.soundness_of_rows
  · intro _ inst _ r _ y hy _
    simp [Air.rowInteractions, Air.rowTerms, counterAir] at hy
  · intro _ inst _ y hy _
    simp [Air.instanceInteractions, Air.instanceTerms, counterAir] at hy
  · intro _ inst hc _ r
    induction r with
    | zero =>
      -- the first row is 0
      intro h0
      have h0' : 0 < counterAir.N := by rw [hN]; omega
      have h := hc (.sub (.mul L1 x) (.const 0)) (by simp [counterAir]) 0 h0'
      simp [Expr.eval, L1, x, firstRow_fixed hL1, rowAt_zero h0'] at h
      simpa using h
    | succ r ih =>
      -- each row is one more than the one before
      intro hr
      have hr' : r + 1 < counterAir.N := by rw [hN]; omega
      have h := hc (.sub (.mul (.sub (.sub x' x) (.const 1)) (.sub (.const 1) L1')) (.const 0))
        (by simp [counterAir]) r (by omega)
      simp [Expr.eval, L1', x, x', firstRow_fixed hL1, rowAt_zero (show r < counterAir.N by omega),
        rowAt_one hr', sub_eq_zero] at h
      rw [eq_add_of_sub_eq h, ih (by omega)]
      push_cast
      ring

end Examples.Counter
