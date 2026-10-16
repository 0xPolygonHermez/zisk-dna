import PilLean.IR.Air

/-!
# Lookups
-/

namespace PilLean.Examples.Std

/-- `lookup_proves(busid, expressions, mul)` -/
@[simp] def lookupProves (busid : ℕ) (expressions : List Expr) (mul : Expr := 1) : BusTerm :=
  { kind := .proves, busId := busid, mult := mul, msg := expressions }

/-- `lookup_assumes(busid, expressions, sel)` -/
@[simp] def lookupAssumes (busid : ℕ) (expressions : List Expr) (sel : Expr := 1) : BusTerm :=
  { kind := .assumes, busId := busid, mult := sel, msg := expressions }

end PilLean.Examples.Std
