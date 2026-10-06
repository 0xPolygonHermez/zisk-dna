import Mathlib.Data.Int.Notation
import Mathlib.Order.Basic

/-!
# Expressions

The constraint language of a PIL2 AIR, as data. Constants are integers, as PIL literals are, so
the IR does not depend on a field; `PilLean.Semantics` evaluates it in any commutative ring.

Column references carry a signed row offset: `witness c k` reads witness column `c` at row
`i + k` (cyclically), which is PIL's `c'` for `k = 1` and `'c` for `k = -1`.
-/

namespace PilLean

inductive Expr where
  | const (c : ℤ)
  /-- witness column `col`, read `offset` rows away from the current row -/
  | witness (col : ℕ) (offset : ℤ)
  /-- fixed column `col`, read `offset` rows away from the current row -/
  | fixed (col : ℕ) (offset : ℤ)
  /-- air value `idx`: one value per instance, chosen by the prover -/
  | airval (idx : ℕ)
  /-- public input `idx` (PIL's `public x;`): one value per proof, given to the verifier and
  shared by every instance of every AIR -/
  | pub (idx : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving Repr, Inhabited, DecidableEq

namespace Expr

instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance : Neg Expr := ⟨neg⟩
instance (n : ℕ) : OfNat Expr n := ⟨const n⟩
instance : IntCast Expr := ⟨const⟩
instance : NatCast Expr := ⟨fun n => const n⟩

/-- Witness column `col` on the current row. -/
abbrev col (c : ℕ) : Expr := witness c 0

/-- The PIL degree: columns have degree 1, constants, air values and public inputs degree 0. -/
def degree : Expr → ℕ
  | const _ => 0
  | witness _ _ => 1
  | fixed _ _ => 1
  | airval _ => 0
  | pub _ => 0
  | add a b => max a.degree b.degree
  | sub a b => max a.degree b.degree
  | mul a b => a.degree + b.degree
  | neg a => a.degree

/-- Every column and air value the expression reads is within the declared counts. -/
def WellScoped (numWitness numFixed numAirvals : ℕ) : Expr → Prop
  | const _ => True
  | pub _ => True
  | witness c _ => c < numWitness
  | fixed c _ => c < numFixed
  | airval a => a < numAirvals
  | add a b => a.WellScoped numWitness numFixed numAirvals ∧ b.WellScoped numWitness numFixed numAirvals
  | sub a b => a.WellScoped numWitness numFixed numAirvals ∧ b.WellScoped numWitness numFixed numAirvals
  | mul a b => a.WellScoped numWitness numFixed numAirvals ∧ b.WellScoped numWitness numFixed numAirvals
  | neg a => a.WellScoped numWitness numFixed numAirvals

end Expr

end PilLean
