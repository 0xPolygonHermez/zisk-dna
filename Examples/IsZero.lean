import PilLean.Security.Air

/-!
# IsZero

Pure constraints, with no bus: a column `z` that is 1 where `x` is 0 and 0 elsewhere, with the
help of a witness `inv`.

```pil
airtemplate IsZero(const int N = 2**4) {
    col witness x, inv, z;
    z === 1 - x * inv;
    x * z === 0;
}
```

Where `x = 0`, the first constraint gives `z = 1`. Elsewhere `x` has an inverse, so the second
gives `z = 0`, whatever `inv` the prover chose. The proof uses nothing but the field: the AIR is
sound over any field, for any meaning of the buses, since it has none.
-/

namespace Examples.IsZero

open PilLean

namespace IsZeroAir

/-! Witness columns: `x` (0), `inv` (1), `z` (2). -/

def x : Expr := .witness 0 0
def inv : Expr := .witness 1 0
def z : Expr := .witness 2 0

end IsZeroAir

open IsZeroAir in
def isZeroAir : Air where
  name := "IsZero"
  N := 16  -- `2**4`
  witness := ["x", "inv", "z"]
  constraints := [
    .sub z (.sub (.const 1) (.mul x inv)),
    .sub (.mul x z) (.const 0) ]

variable {F : Type} [Field F] [DecidableEq F]

/-- What an instance establishes: on every row, `z` is 1 where `x` is 0, and 0 elsewhere. -/
def IsZeroSpec (inst : Instance F) : Prop :=
  ∀ r < 16, inst.witness 2 r = if inst.witness 0 r = 0 then 1 else 0

open IsZeroAir in
/-- IsZero is sound over any field: its constraints alone give the spec. -/
theorem isZeroAir_soundness (channels : Channels F) (rank : Rank F) :
    isZeroAir.Soundness channels rank fun _ => IsZeroSpec := by
  apply Air.soundness_of_rows
  · intro _ inst _ r _ y hy _
    simp [Air.rowInteractions, Air.rowTerms, isZeroAir] at hy
  · intro _ inst _ y hy _
    simp [Air.instanceInteractions, Air.instanceTerms, isZeroAir] at hy
  · intro _ inst hc _ r hr
    have h1 := hc (.sub z (.sub (.const 1) (.mul x inv))) (by simp [isZeroAir]) r hr
    have h2 := hc (.sub (.mul x z) (.const 0)) (by simp [isZeroAir]) r hr
    have e : rowAt 16 r 0 = r := rowAt_zero hr
    simp [Expr.eval, Air.env, isZeroAir, x, inv, z, e, sub_eq_zero] at h1 h2
    split_ifs with h0
    · -- `x = 0`: the first constraint gives `z = 1`
      rw [h1, h0, zero_mul, sub_zero]
    · -- `x ≠ 0`: the second constraint gives `z = 0`
      exact h2.resolve_left h0

end Examples.IsZero
