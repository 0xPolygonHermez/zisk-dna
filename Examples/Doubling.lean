import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# Two AIRs on One Bus

The smallest system: one AIR proves facts on a bus, another assumes them.

```pil
airtemplate Doubler(const int N = 4) {
    col witness x, y, mul;
    y === 2 * x;
    lookup_proves(DOUBLE_ID, [x, y], mul);
}

airtemplate User(const int N = 4) {
    col witness a, b;
    lookup_assumes(DOUBLE_ID, [a, b]);
}
```

A message `[u, v]` on the bus means `v = 2u` (`doubleChannel`). `Doubler` proves it: each row
pushes `[x, y]`, with any multiplicity `mul`, and its constraint gives `y = 2x`
(`doublerAir_soundness`). `User` has no constraint at all; every row pulls `[a, b]`, and the
guarantee of the pull is its spec, `b = 2a` (`userAir_soundness`).

Each proof is about one AIR and the meaning of the bus, never about the other AIR. Neither needs
a guarantee for its pushes: `Doubler`'s follow from its constraint, and `User` only pulls. So both
are sound for any rank, and the system ranks every message 0. Then in every accepted witness,
every row of every `User` instance has `b = 2a` (`doubling_correct`), however many instances of
each AIR the prover used, and whatever multiplicities `Doubler` declared.
-/

namespace Examples.Doubling

open PilLean

open PilLean.Std

/-- The bus of doublings. -/
def DOUBLE_BUS_ID : ℕ := 1

variable {F : Type} [Field F]

/-- Messages `[u, v]` of the bus: `v` is twice `u`. -/
def doubleChannel : Channel F where
  name := "double"
  arity := 2
  Predicate _ v := v[1] = 2 * v[0]

/-! ## Doubler -/

namespace Doubler

/-! Witness columns: `x` (0), `y` (1), `mul` (2). -/

def x : Expr := .witness 0 0
def y : Expr := .witness 1 0
def mul : Expr := .witness 2 0

/-- `lookup_proves(DOUBLE_ID, [x, y], mul)` -/
def push : BusTerm := lookupProves DOUBLE_BUS_ID [x, y] mul

end Doubler

open Doubler in
/-- The AIR that proves doublings. -/
def doublerAir : Air where
  name := "Doubler"
  N := 4
  witness := ["x", "y", "mul"]
  constraints := [.sub y (.mul (.const 2) x)]
  busTerms := [push]

open Doubler in
/-- Doubler is sound in every system that gives its bus the meaning `doubleChannel`: each row's
constraint, `y = 2x`, is what its push must establish, whatever its multiplicity. -/
theorem doublerAir_soundness (channels : Channels F) (rank : Rank F)
    (h : channels DOUBLE_BUS_ID = doubleChannel.toRaw) :
    doublerAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · -- the push of row `r`: its constraint gives `y = 2x`
    intro _ inst hc r hr z hz _
    simp [Air.rowInteractions, Air.rowTerms, doublerAir, push] at hz
    subst hz
    have e : rowAt 4 r 0 = r := rowAt_zero hr
    have hy := hc (.sub y (.mul (.const 2) x)) (by simp [doublerAir]) r hr
    simp [Expr.eval, Air.env, doublerAir, x, y, e, sub_eq_zero] at hy
    refine BusTerm.proves_requirements h rfl rfl fun _ => ?_
    simpa [doubleChannel, push, x, y, Air.env, doublerAir, e] using hy
  · -- no once-per-instance term
    intro _ inst _ z hz _
    simp [Air.instanceInteractions, Air.instanceTerms, doublerAir, push] at hz
  · intros
    trivial

/-! ## User -/

namespace User

/-! Witness columns: `a` (0), `b` (1). -/

def a : Expr := .witness 0 0
def b : Expr := .witness 1 0

/-- `lookup_assumes(DOUBLE_ID, [a, b])` -/
def pull : BusTerm := lookupAssumes DOUBLE_BUS_ID [a, b]

end User

open User in
/-- The AIR that uses doublings: it has no constraint, and pulls `[a, b]` on every row. -/
def userAir : Air where
  name := "User"
  N := 4
  witness := ["a", "b"]
  busTerms := [pull]

/-- What a User instance establishes: on every row, `b` is twice `a`. -/
def UserSpec (inst : Instance F) : Prop :=
  ∀ r < userAir.N, inst.witness 1 r = 2 * inst.witness 0 r

open User in
/-- User is sound in every system that gives its bus the meaning `doubleChannel`: its pulls add
no requirement, and their guarantees are its spec. -/
theorem userAir_soundness (channels : Channels F) (rank : Rank F)
    (h : channels DOUBLE_BUS_ID = doubleChannel.toRaw) :
    userAir.Soundness channels rank fun _ => UserSpec := by
  apply Air.soundness_of_rows
  · -- a pull adds no requirement
    intro _ inst _ r _ z hz _
    simp [Air.rowInteractions, Air.rowTerms, userAir, pull] at hz
    subst hz
    exact BusTerm.assumes_requirements h rfl (by simp)
  · intro _ inst _ z hz _
    simp [Air.instanceInteractions, Air.instanceTerms, userAir, pull] at hz
  · -- the guarantee of the pull of row `r` is `b = 2a` there
    intro _ inst _ hg r hr
    have g := BusTerm.assumes_guarantees h rfl (by simp [pull]) rfl
      (Air.guarantees_of_rowTerm hg (t := pull) (by simp [Air.rowTerms, userAir, pull]) hr
        trivial)
    simpa [doubleChannel, pull, a, b, Air.eval_witness_cur _ _ hr] using g

/-! ## The System -/

variable [DecidableEq F]

/-- Doubler: it needs nothing of the rank, as its pushes follow from its constraint. -/
def doublerFormal : FormalAir F fun _ => doubleChannel.toRaw where
  air := doublerAir
  soundness rank _ := doublerAir_soundness _ rank rfl

/-- User: it needs nothing of the rank, as it only pulls. -/
def userFormal : FormalAir F fun _ => doubleChannel.toRaw where
  air := userAir
  Spec _ := UserSpec
  soundness rank _ := userAir_soundness _ rank rfl

/-- The system. -/
def doublingSystem : FormalSystem F where
  channels := fun _ => doubleChannel.toRaw
  rank := fun _ _ => 0
  airs := [doublerFormal, userFormal]
  ranked := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> trivial
  arity := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> intro t ht <;>
      simp [doublerFormal, userFormal, doublerAir, userAir, Doubler.push, User.pull] at ht <;>
      subst ht <;> rfl
  normal _ := inferInstanceAs (Channel.toRaw _).Normal

/-- In every accepted witness, every row of every User instance holds a doubling: `b = 2a`. User
alone could pull anything; the bus, balanced, and Doubler's constraint make it true. -/
theorem doubling_correct (publics : ℕ → F) (w : (doublingSystem (F := F)).system.Witness F)
    (accepts : (doublingSystem (F := F)).system.Accepts publics w) :
    ∀ inst ∈ w.instances ⟨1, by simp [FormalSystem.system, doublingSystem]⟩, UserSpec inst :=
  fun inst h => (doublingSystem.soundness publics w accepts).2.1 _ inst h

end Examples.Doubling
