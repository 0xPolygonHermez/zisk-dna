import PilLean.IR.Air

/-!
# Permutations

In a permutation both sides have a selector, and every row that proves a message matches one row
that assumes it. As bus terms they are the same as lookups: a lookup only differs in that the
proving side has a free multiplicity, so that one row can serve many. What the verifier checks
is the same balance.
-/

namespace PilLean.Examples.Std

/-- `permutation_proves(busid, expressions, sel)` -/
@[simp] def permutationProves (busid : ℕ) (expressions : List Expr) (sel : Expr := 1) : BusTerm :=
  { kind := .proves, busId := busid, mult := sel, msg := expressions }

/-- `permutation_assumes(busid, expressions, sel)` -/
@[simp] def permutationAssumes (busid : ℕ) (expressions : List Expr) (sel : Expr := 1) :
    BusTerm :=
  { kind := .assumes, busId := busid, mult := sel, msg := expressions }

end PilLean.Examples.Std
