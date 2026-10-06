import PilLean.Bus.Balance
import PilLean.Security.Air

/-!
# Soundness of a system of AIRs

A system is what a PIL2 build produces: several AIRs, each of which the prover may instantiate
any number of times. The verifier accepts a witness when every instance satisfies its AIR's
constraints and every bus balances (`System.Accepts`). Balance is what the std library's
LogUp argument establishes; here it is part of what the verifier checks.

A system is *sound* when every witness the verifier accepts meets every channel guarantee and
every AIR's spec: whatever an AIR assumed from a bus is true.

Not modelled yet: airgroups, public inputs, proof values and global constraints. With public
inputs, `Soundness` becomes a statement about them, as in Clean's `Ensemble.Soundness`.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

/-- The AIRs of a build. -/
structure System where
  /-- The AIRs of the system. -/
  airs : List Air
  /-- The AIRs every proof must instantiate at least once, by position in `airs`. -/
  required : List ℕ := []

namespace System

/-- What the prover commits to: a list of instances for each AIR of the system. -/
structure Witness (sys : System) (F : Type) where
  instances : Fin sys.airs.length → List (Instance F)

variable {sys : System}

namespace Witness

/-- Everything the witness adds to the buses. -/
def interactions (w : sys.Witness F) : List (Interaction F) :=
  (List.finRange sys.airs.length).flatMap fun k => (w.instances k).flatMap sys.airs[k].interactions

omit [DecidableEq F] in
theorem mem_interactions {w : sys.Witness F} {x : Interaction F} :
    x ∈ w.interactions ↔ ∃ k, ∃ inst ∈ w.instances k, x ∈ sys.airs[k].interactions inst := by
  simp [interactions]

/-- Every instance satisfies its AIR's constraints. -/
def ConstraintsHold (w : sys.Witness F) : Prop :=
  ∀ k, ∀ inst ∈ w.instances k, sys.airs[k].ConstraintsHold inst

/-- Every bus balances: on each opid, every message has total multiplicity zero, and there are
fewer interactions than the characteristic. -/
def Balanced (w : sys.Witness F) : Prop :=
  ∀ bus : ℕ, BalancedInteractions (w.interactions.filter (·.busId = bus))

end Witness

/-- What the verifier checks: every instance satisfies its AIR's constraints and sees
these public inputs, every bus balances, and every required AIR has an instance. -/
def Accepts (publics : ℕ → F) (w : sys.Witness F) : Prop :=
  w.ConstraintsHold ∧ w.Balanced ∧ (∀ k, ∀ inst ∈ w.instances k, inst.publics = publics) ∧
    ∀ k : Fin sys.airs.length, k.val ∈ sys.required → w.instances k ≠ []

/-- A system is sound with respect to `channels` and a spec for each of its AIRs when every
accepted witness meets the guarantees of all its interactions and the spec of every instance. -/
def Soundness (channels : Channels F) (sys : System) (Spec : Fin sys.airs.length → Instance F → Prop) :
    Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w →
    (∀ x ∈ w.interactions, x.Guarantees (channels x.busId)) ∧
    (∀ k, ∀ inst ∈ w.instances k, Spec k inst)

end System

/-- A system whose AIRs are each proved sound against one channel assignment.

This is not yet enough for `System.Soundness`. Local soundness only says that guarantees
imply requirements, and balance can be met by circular reasoning: an AIR that assumes `[x]`
and proves `[x]` on every row balances by itself and is locally sound for any predicate,
true or not. Global soundness needs an order in which every guarantee is backed by
requirements already established. -/
structure FormalSystem (F : Type) [Field F] [DecidableEq F] where
  /-- The channels of the formal system. -/
  channels : Channels F
  /-- The AIRs of the formal system. -/
  airs : List (FormalAir F channels)
  /-- Every message on a bus has its channel's arity. -/
  arity : ∀ a ∈ airs, a.air.RespectsArity fun bus => (channels bus).arity
  /-- Every channel is normal: a push's requirements imply the matching pull's guarantees. -/
  normal : ∀ bus, (channels bus).Normal
  /-- The AIRs every proof must instantiate, by position in `airs`. -/
  required : List ℕ := []

namespace FormalSystem

def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)
  required := fs.required

/-- The formal AIR at position `k`. -/
def formal (fs : FormalSystem F) (k : Fin fs.system.airs.length) : FormalAir F fs.channels :=
  fs.airs[k.val]'(by simpa [system] using k.2)

@[simp] theorem formal_air (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    (fs.formal k).air = fs.system.airs[k] := by
  exact (List.getElem_map (f := (·.air)) (l := fs.airs) (h := k.2)).symm

/-- Every AIR that relies on a bus's guarantees comes after every AIR that may add
requirements to it. This rules out circular reasoning: a guarantee an AIR relies on is always
backed by requirements that are proved first.

In particular no AIR may both rely on a bus's guarantees and add requirements to it. State
buses, where an AIR pulls one state and pushes the next, are not ordered; they need the
argument of `guarantees_of_requirements_of_requirements_of_guarantees` instead. -/
def Ordered (fs : FormalSystem F) : Prop :=
  ∀ i j : Fin fs.system.airs.length, ∀ bus ∈ (fs.formal i).guaranteeBuses,
    bus ∈ (fs.formal j).requirementBuses → j < i

/-- An ordered system of sound AIRs is sound.

The proof has two phases. First, by induction over the AIRs in order, every instance meets
its requirements and its spec: the guarantees an AIR relies on follow, by balance, from the
requirements of every interaction on the same bus, which come from earlier AIRs or from
constraints alone. Then every requirement holds, so by balance every guarantee holds, also
on the buses no AIR relied on. -/
theorem soundness (fs : FormalSystem F) (ordered : fs.Ordered) :
    fs.system.Soundness fs.channels fun k => (fs.formal k).Spec := by
  intro _ w ⟨constraints, balanced, _, _⟩
  -- on any bus, the requirements of all interactions give the guarantees of all of them
  have guarantees_of_requirements : ∀ bus,
      (∀ y ∈ w.interactions.filter (·.busId = bus), y.Requirements (fs.channels bus)) →
      ∀ x ∈ w.interactions, x.busId = bus → x.Guarantees (fs.channels bus) := by
    intro bus requirements x hx h_bus
    have := fs.normal bus
    exact (RawChannel.consistent_of_normal (fs.channels bus)).consistent _ (balanced bus)
      requirements x (List.mem_filter.2 ⟨hx, decide_eq_true h_bus⟩)
  -- phase 1: every instance of the AIR at position `k` meets its requirements and its spec,
  -- by strong induction on `k`
  have key : ∀ n (k : Fin fs.system.airs.length), k.val = n → ∀ inst ∈ w.instances k,
      fs.system.airs[k].Requirements fs.channels inst ∧ (fs.formal k).Spec inst := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk inst h_inst
    have guarantees :
        fs.system.airs[k].Guarantees fs.channels (fs.formal k).guaranteeBuses inst := by
      intro x hx h_relied
      apply guarantees_of_requirements x.busId _ x
        (System.Witness.mem_interactions.2 ⟨k, inst, h_inst, hx⟩) rfl
      intro y hy
      rw [List.mem_filter, decide_eq_true_eq] at hy
      obtain ⟨hy, hy_bus⟩ := hy
      obtain ⟨k', inst', h_inst', hy'⟩ := System.Witness.mem_interactions.1 hy
      rw [← hy_bus]
      by_cases h_req : y.busId ∈ (fs.formal k').requirementBuses
      · -- an AIR that adds requirements to this bus comes earlier
        have hlt := ordered k k' x.busId h_relied (by rwa [← hy_bus])
        exact (ih k'.val (hk ▸ hlt) k' rfl inst' h_inst').1 y hy'
      · -- any other AIR meets them by its constraints alone
        exact (fs.formal k').requirementBuses_complete inst' (by
          rw [formal_air]; exact constraints k' inst' h_inst') y (by rwa [formal_air]) h_req
    have sound := (fs.formal k).soundness
    rw [formal_air] at sound
    exact sound inst (constraints k inst h_inst) guarantees
  -- phase 2: every requirement holds, so every guarantee does
  refine ⟨fun x hx => ?_, fun k inst h_inst => (key _ k rfl inst h_inst).2⟩
  apply guarantees_of_requirements x.busId _ x hx rfl
  intro y hy
  rw [List.mem_filter, decide_eq_true_eq] at hy
  obtain ⟨k, inst, h_inst, hy'⟩ := System.Witness.mem_interactions.1 hy.1
  rw [← hy.2]
  exact (key _ k rfl inst h_inst).1 y hy'

end FormalSystem

end PilLean
