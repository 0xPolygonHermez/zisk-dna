import PilLean.IR.Air

/-!
# Direct updates
-/

namespace PilLean.Examples.Std

/-- `direct_update_proves(busid, expressions, mul)` -/
@[simp] def directUpdateProves (busid : ℕ) (expressions : List Expr) (mul : Expr := 1) :
    BusTerm :=
  { kind := .proves, busId := busid, scope := .instance, mult := mul, msg := expressions }

/-- `direct_update_assumes(busid, expressions, sel)` -/
@[simp] def directUpdateAssumes (busid : ℕ) (expressions : List Expr) (sel : Expr := 1) :
    BusTerm :=
  { kind := .assumes, busId := busid, scope := .instance, mult := sel, msg := expressions }

end PilLean.Examples.Std
