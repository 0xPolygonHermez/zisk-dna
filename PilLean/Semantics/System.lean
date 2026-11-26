import PilLean.Semantics.Air

/-!
# Systems of AIRs

A system is a list of AIRs, each of which the prover may instantiate any number of times,
together with global bus terms, which belong to the proof as a whole. The verifier also holds a
commitment to the cached columns, made once per program in a preprocessing step. Both are assumed
correct. The verifier accepts a witness when every instance satisfies its AIR's constraints and
opens the commitment, and every bus balances, global terms included (`System.Accepts`).

Not modelled yet: airgroups, proof values and global constraints.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

/-- The AIRs of a build. -/
structure System where
  /-- The AIRs of the system. -/
  airs : List Air
  /-- Bus terms of the proof as a whole, added once. -/
  globalTerms : List BusTerm := []

namespace System

/-- What global terms can read. -/
def globalEnv (publics : ℕ → F) : Env F where
  N := 1
  fixed _ _ := 0
  cached _ _ := 0
  witness _ _ := 0
  airval _ := 0
  publics := publics

/-- What the global terms add to the buses. -/
def globalInteractions (sys : System) (publics : ℕ → F) : List (Interaction F) :=
  sys.globalTerms.map (·.eval (globalEnv publics) 0)

/-- What the prover commits to. -/
structure Witness (sys : System) (F : Type) where
  /-- The instances of each AIR of the system. -/
  instances : Fin sys.airs.length → List (Instance F)

variable {sys : System}

namespace Witness

/-- Everything the instances of the witness add to the buses. -/
def airInteractions (w : sys.Witness F) (publics : ℕ → F) : List (Interaction F) :=
  (List.finRange sys.airs.length).flatMap fun k =>
    (w.instances k).flatMap (sys.airs[k].interactions publics)

/-- All interactions of the witness. -/
def interactions (w : sys.Witness F) (publics : ℕ → F) : List (Interaction F) :=
  sys.globalInteractions publics ++ w.airInteractions publics

omit [DecidableEq F] in
/-- An interaction is on the buses exactly when a global term adds it or an instance of some AIR of
the system does. -/
lemma mem_interactions {w : sys.Witness F} {publics : ℕ → F} {x : Interaction F} :
    x ∈ w.interactions publics ↔ x ∈ sys.globalInteractions publics ∨
      ∃ k, ∃ inst ∈ w.instances k, x ∈ sys.airs[k].interactions publics inst := by
  simp [interactions, airInteractions]

omit [DecidableEq F] in
/-- How many interactions of the witness have a property. -/
lemma countP_interactions (w : sys.Witness F) (publics : ℕ → F) (q : Interaction F → Bool) :
    (w.interactions publics).countP q = (sys.globalInteractions publics).countP q +
      ((List.finRange sys.airs.length).map fun k =>
        ((w.instances k).map fun inst =>
          (sys.airs[k].interactions publics inst).countP q).sum).sum := by
  simp [interactions, airInteractions, List.countP_append, List.countP_flatMap, Function.comp_def]

/-- What it means for the witness to satisfy all constraints. -/
def ConstraintsHold (w : sys.Witness F) (publics : ℕ → F) : Prop :=
  ∀ k, ∀ inst ∈ w.instances k, sys.airs[k].ConstraintsHold publics inst

/-- Every instance's cached columns open the commitment. -/
def Opens (w : sys.Witness F) (commitment : Commitment) : Prop :=
  ∀ k, ∀ inst ∈ w.instances k, sys.airs[k].Opens commitment inst

/-- Every bus balances: on each bus, every message has total multiplicity zero. -/
def Balanced (w : sys.Witness F) (publics : ℕ → F) : Prop :=
  ∀ bus : ℕ, BalancedInteractions ((w.interactions publics).filter (·.busId = bus))

end Witness

/-- What the verifier checks: every instance satisfies its AIR's constraints, every bus balances and
opens the commitment. -/
def Accepts (publics : ℕ → F) (w : sys.Witness F) (commitment : Commitment := fun _ _ => 0) :
    Prop :=
  w.ConstraintsHold publics ∧ w.Balanced publics ∧ w.Opens commitment

end System

end PilLean
