import PilLean.Semantics.Air

/-!
# Systems of AIRs

A system is a list of AIRs, each of which the prover may instantiate any number of times,
together with global bus terms, which belong to the proof as a whole and read only the public
inputs. The verifier accepts a witness when every instance satisfies its AIR's constraints and
every bus balances, global terms included (`System.Accepts`). Balance is what a lookup argument
such as LogUp establishes; here it is part of what the verifier checks.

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

/-- What global terms can read: the public inputs. -/
def globalEnv (publics : ℕ → F) : Env F where
  N := 1
  fixed _ _ := 0
  witness _ _ := 0
  airval _ := 0
  publics := publics

/-- What the global terms add to the buses, given the public inputs. -/
def globalInteractions (sys : System) (publics : ℕ → F) : List (Interaction F) :=
  sys.globalTerms.map (·.eval (globalEnv publics) 0)

/-- What the prover commits to: a list of instances for each AIR of the system. -/
structure Witness (sys : System) (F : Type) where
  /-- The instances of each AIR of the system. -/
  instances : Fin sys.airs.length → List (Instance F)

variable {sys : System}

namespace Witness

/-- Everything the instances of the witness add to the buses. -/
def airInteractions (w : sys.Witness F) : List (Interaction F) :=
  (List.finRange sys.airs.length).flatMap fun k => (w.instances k).flatMap sys.airs[k].interactions

/-- Everything on the buses: the global terms, then every instance's interactions. -/
def interactions (w : sys.Witness F) (publics : ℕ → F) : List (Interaction F) :=
  sys.globalInteractions publics ++ w.airInteractions

omit [DecidableEq F] in
/-- An interaction is on the buses exactly when a global term adds it or an instance of some AIR of
the system does. -/
theorem mem_interactions {w : sys.Witness F} {publics : ℕ → F} {x : Interaction F} :
    x ∈ w.interactions publics ↔ x ∈ sys.globalInteractions publics ∨
      ∃ k, ∃ inst ∈ w.instances k, x ∈ sys.airs[k].interactions inst := by
  simp [interactions, airInteractions]

omit [DecidableEq F] in
/-- How many interactions of the witness have a property: those of the global terms, and those of
every instance of every AIR. -/
theorem countP_interactions (w : sys.Witness F) (publics : ℕ → F) (q : Interaction F → Bool) :
    (w.interactions publics).countP q = (sys.globalInteractions publics).countP q +
      ((List.finRange sys.airs.length).map fun k =>
        ((w.instances k).map fun inst => (sys.airs[k].interactions inst).countP q).sum).sum := by
  simp [interactions, airInteractions, List.countP_append, List.countP_flatMap, Function.comp_def]

/-- Every instance satisfies its AIR's constraints. -/
def ConstraintsHold (w : sys.Witness F) : Prop :=
  ∀ k, ∀ inst ∈ w.instances k, sys.airs[k].ConstraintsHold inst

/-- Every bus balances: on each bus, every message has total multiplicity zero,
and there are fewer interactions than the characteristic. -/
def Balanced (w : sys.Witness F) (publics : ℕ → F) : Prop :=
  ∀ bus : ℕ, BalancedInteractions ((w.interactions publics).filter (·.busId = bus))

end Witness

/-- What the verifier checks: every instance satisfies its AIR constraints, all instances agree
on the specified public inputs, and every bus balances. -/
def Accepts (publics : ℕ → F) (w : sys.Witness F) : Prop :=
  w.ConstraintsHold ∧ w.Balanced publics ∧ ∀ k, ∀ inst ∈ w.instances k, inst.publics = publics

end System

end PilLean
