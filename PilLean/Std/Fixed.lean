import PilLean.Semantics.Air

/-!
# Fixed columns

Fixed columns that AIRs share, with what they read on each row. So far:

* `firstRow`, the column `L1 = [1, 0...]`, which singles out the first row, and through `L1'` the
  last one.
-/

namespace PilLean.Std

/-- `col fixed L1 = [1, 0...]`: 1 on the first row only. -/
def firstRow : FixedColumn := { name := "L1", value := fun r => if r = 0 then 1 else 0 }

variable {F : Type} [CommRing F] {air : Air} {publics : ℕ → F} {inst : Instance F} {c r : ℕ}

/-- The column `L1` on row `r`: 1 on the first row. Together with `rowAt_zero`, `rowAt_one` and
`rowAt_last_one`, this is what `simp` needs to read `L1` and `L1'` once `Expr.eval` is unfolded. -/
theorem firstRow_fixed (hc : air.fixed[c]? = some firstRow) (r : ℕ) :
    (air.env publics inst).fixed c r = if r = 0 then 1 else 0 := by
  simp [Air.env, hc, firstRow]

/-- `L1` is 1 on the first row and 0 on the others. -/
theorem eval_firstRow (hc : air.fixed[c]? = some firstRow) (hr : r < air.N) :
    (Expr.fixed c 0).eval (air.env publics inst) r = if r = 0 then 1 else 0 := by
  simp [Air.env, hc, firstRow, rowAt_zero hr]

/-- `L1'` is 1 on the last row and 0 on the others: offset 1 on the last row wraps around to the
first. -/
theorem eval_firstRow_next (hc : air.fixed[c]? = some firstRow) (hr : r < air.N) :
    (Expr.fixed c 1).eval (air.env publics inst) r = if r = air.N - 1 then 1 else 0 := by
  by_cases h : r + 1 < air.N
  · have e : rowAt air.N r 1 = r + 1 := rowAt_of_lt h
    simp [Air.env, hc, firstRow, e, show r ≠ air.N - 1 by omega]
  · have hr' : r = air.N - 1 := by omega
    subst hr'
    have e : rowAt air.N (air.N - 1) 1 = 0 := rowAt_last_one (by omega)
    simp [Air.env, hc, firstRow, e]

end PilLean.Std
