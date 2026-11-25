import Mathlib.Data.Int.Notation
import Mathlib.Order.Basic

/-!
# Expressions

The constraint language of an AIR, as data. Constants are integers, so the IR does not depend
on a field.

Column references carry a signed row offset: `witness c k` reads witness column `c` at row
`i + k`, wrapping around the table.
-/

namespace PilLean

/-- An expression of the constraint language: integer constants, columns read at a row offset, air
values and public inputs, combined by addition, subtraction, multiplication and negation. -/
inductive Expr where
  /-- The integer constant `c`. -/
  | const (c : ℤ)
  /-- Witness column `col`, read `offset` rows away from the current row -/
  | witness (col : ℕ) (offset : ℤ)
  /-- Fixed column `col`, read `offset` rows away from the current row -/
  | fixed (col : ℕ) (offset : ℤ)
  /-- Cached column `col`, read `offset` rows away from the current row -/
  | cached (col : ℕ) (offset : ℤ)
  /-- Air value `idx`: one value per instance, chosen by the prover -/
  | airval (idx : ℕ)
  /-- Public input `idx`: one value per proof, given to the verifier and
  shared by every instance of every AIR -/
  | pub (idx : ℕ)
  /-- The sum `a + b`. -/
  | add (a b : Expr)
  /-- The difference `a - b`. -/
  | sub (a b : Expr)
  /-- The product `a * b`. -/
  | mul (a b : Expr)
  /-- The negation `-a`. -/
  | neg (a : Expr)
  deriving Repr, Inhabited, DecidableEq

namespace Expr

/-- Expressions are added with `+`. -/
instance : Add Expr := ⟨add⟩
/-- Expressions are subtracted with `-`. -/
instance : Sub Expr := ⟨sub⟩
/-- Expressions are multiplied with `*`. -/
instance : Mul Expr := ⟨mul⟩
/-- Expressions are negated with `-`. -/
instance : Neg Expr := ⟨neg⟩
/-- A numeral is the constant expression of that value. -/
instance (n : ℕ) : OfNat Expr n := ⟨const n⟩
/-- An integer is the constant expression of that value. -/
instance : IntCast Expr := ⟨const⟩
/-- A natural number is the constant expression of that value. -/
instance : NatCast Expr := ⟨fun n => const n⟩

/-- The degree: columns have degree 1, constants, air values and public inputs degree 0. -/
def degree : Expr → ℕ
  | const _ => 0
  | witness _ _ => 1
  | fixed _ _ => 1
  | cached _ _ => 1
  | airval _ => 0
  | pub _ => 0
  | add a b => max a.degree b.degree
  | sub a b => max a.degree b.degree
  | mul a b => a.degree + b.degree
  | neg a => a.degree

/-- Every column and air value the expression reads is within the declared counts. -/
def WellScoped (numWitness numFixed numCached numAirvals : ℕ) : Expr → Prop
  | const _ => True
  | pub _ => True
  | witness c _ => c < numWitness
  | fixed c _ => c < numFixed
  | cached c _ => c < numCached
  | airval a => a < numAirvals
  | add a b => a.WellScoped numWitness numFixed numCached numAirvals ∧
      b.WellScoped numWitness numFixed numCached numAirvals
  | sub a b => a.WellScoped numWitness numFixed numCached numAirvals ∧
      b.WellScoped numWitness numFixed numCached numAirvals
  | mul a b => a.WellScoped numWitness numFixed numCached numAirvals ∧
      b.WellScoped numWitness numFixed numCached numAirvals
  | neg a => a.WellScoped numWitness numFixed numCached numAirvals

end Expr

end PilLean
