import PilLean.Semantics.System
import PilLean.Security.Air

/-!
# Soundness of a system of AIRs

A system is *sound* when every witness the verifier accepts (`System.Accepts`) meets every
channel guarantee and every AIR's spec: whatever an AIR assumed from a bus is true.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

namespace System

/-- A system is sound with respect to `channels` and a spec for each of its AIRs when every
accepted witness meets the guarantees of all its interactions and the spec of every instance. -/
def Soundness (channels : Channels F) (sys : System) (Spec : Fin sys.airs.length → Instance F → Prop) :
    Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w →
    (∀ x ∈ w.interactions publics, x.Guarantees (channels x.busId) publics) ∧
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
  /-- Every channel is normal. -/
  normal : ∀ bus, (channels bus).Normal
  /-- The global terms of the system. -/
  globalTerms : List BusTerm := []
  /-- Every message of a global term has its channel's arity. -/
  globalArity : ∀ t ∈ globalTerms, t.msg.length = (channels t.busId).arity := by
    intros; simp_all
  /-- The global terms meet their requirements. They rely on no guarantee,
  so they act as an AIR placed before all the others. -/
  globalRequirements : ∀ (publics : ℕ → F), ∀ t ∈ globalTerms,
      (t.eval (System.globalEnv publics) 0).Requirements (channels t.busId) publics := by
    intros; simp_all

namespace FormalSystem

def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)
  globalTerms := fs.globalTerms

/-- The formal AIR at position `k`. -/
def formal (fs : FormalSystem F) (k : Fin fs.system.airs.length) : FormalAir F fs.channels :=
  fs.airs[k.val]'(by simpa [system] using k.2)

@[simp] theorem formal_air (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    (fs.formal k).air = fs.system.airs[k] := by
  exact (List.getElem_map (f := (·.air)) (l := fs.airs) (h := k.2)).symm

/-- Every AIR that relies on a bus's guarantees comes after every AIR that may add
requirements to it. This rules out circular reasoning: a guarantee an AIR relies on is always
backed by requirements that are proved first.

In particular no AIR may both rely on a bus's guarantees and add requirements to it. -/
def Ordered (fs : FormalSystem F) : Prop :=
  ∀ i j : Fin fs.system.airs.length, ∀ bus ∈ (fs.formal i).guaranteeBuses,
    bus ∈ (fs.formal j).requirementBuses → j < i

/-- An ordered system of sound AIRs is sound.

The proof has two phases. First, by induction over the AIRs in order, every instance meets
its requirements and its spec. A guarantee an AIR relies on follows, by balance, from the
requirements of the pushes of the same message, which come from the global terms, from earlier
AIRs or from constraints alone. Then every requirement holds, so by balance every guarantee
holds, also on the buses no AIR relied on. -/
theorem soundness (fs : FormalSystem F) (ordered : fs.Ordered) :
    fs.system.Soundness fs.channels fun k => (fs.formal k).Spec := by
  intro publics w ⟨constraints, balanced, hpub⟩
  -- the global terms meet their requirements
  have global : ∀ y ∈ fs.system.globalInteractions publics,
      y.Requirements (fs.channels y.busId) publics := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact fs.globalRequirements publics t ht
  -- an interaction gets its guarantee once the pushes of its message meet their requirements
  have guarantees_of_pushes : ∀ x ∈ w.interactions publics,
      (∀ y ∈ w.interactions publics, y.busId = x.busId → y.msg = x.msg → y.mult ≠ 0 →
        y.mult ≠ -1 → y.Requirements (fs.channels x.busId) publics) →
      x.Guarantees (fs.channels x.busId) publics := by
    intro x hx reqs
    have := fs.normal x.busId
    apply RawChannel.guarantees_of_pushes _ _ _ (balanced x.busId) x
      (List.mem_filter.2 ⟨hx, decide_eq_true rfl⟩)
    intro y hy
    rw [List.mem_filter, decide_eq_true_eq] at hy
    exact reqs y hy.1 hy.2
  -- phase 1: every instance of the AIR at position `k` meets its requirements and its spec,
  -- by strong induction on `k`
  have key : ∀ n (k : Fin fs.system.airs.length), k.val = n → ∀ inst ∈ w.instances k,
      fs.system.airs[k].Requirements fs.channels inst ∧ (fs.formal k).Spec inst := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk
    have sound := (fs.formal k).soundness
    rw [formal_air] at sound
    -- the requirements of an interaction on a bus AIR `k` relies on: it comes from the global
    -- terms, from an earlier AIR or from an AIR that meets them by its constraints alone
    have reqs : ∀ y ∈ w.interactions publics, y.busId ∈ (fs.formal k).guaranteeBuses →
        y.Requirements (fs.channels y.busId) publics := by
      intro y hy h_relied
      rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k', inst', h_inst', hy'⟩
      · exact global y hy'
      rw [← hpub k' inst' h_inst']
      by_cases h_req : y.busId ∈ (fs.formal k').requirementBuses
      · -- an AIR that adds requirements to this bus comes earlier
        exact (ih k'.val (hk ▸ ordered k k' y.busId h_relied h_req) k' rfl inst' h_inst').1 y hy'
      · -- any other AIR meets them by its constraints alone
        exact (fs.formal k').requirementBuses_complete inst' (by
          rw [formal_air]; exact constraints k' inst' h_inst') y (by rwa [formal_air]) h_req
    intro inst h_inst
    refine sound inst (constraints k inst h_inst) ?_
    intro x hx h_relied
    rw [hpub k inst h_inst]
    apply guarantees_of_pushes x (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩))
    intro y hy hy_bus _ _ _
    rw [← hy_bus]
    exact reqs y hy (by rw [hy_bus]; exact h_relied)
  -- phase 2: every requirement holds, so every guarantee does
  refine ⟨fun x hx => ?_, fun k inst h_inst => (key _ k rfl inst h_inst).2⟩
  apply guarantees_of_pushes x hx
  intro y hy hy_bus _ _ _
  rw [← hy_bus]
  rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k, inst, h_inst, hy'⟩
  · exact global y hy'
  · rw [← hpub k inst h_inst]
    exact (key _ k rfl inst h_inst).1 y hy'

end FormalSystem

end PilLean
