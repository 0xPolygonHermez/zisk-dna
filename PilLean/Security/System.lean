import PilLean.Semantics.System
import PilLean.Security.Air

/-!
# Soundness of a system of AIRs

A system is *sound* when every witness the verifier accepts (`System.Accepts`) meets every
channel guarantee and every AIR's spec: whatever an AIR assumed from a bus is true. On its counted
buses, which carry no predicate, it pushes the messages it pulls, up to order: what the AIRs declare
there is consistent across the whole witness.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

/-- Joining one list per index, all empty but the one at `k`, gives that one. -/
theorem flatMap_finRange_of_eq_nil {α : Type} {n : ℕ} (f : Fin n → List α) (k : Fin n)
    (h : ∀ j, j ≠ k → f j = []) : (List.finRange n).flatMap f = f k := by
  obtain ⟨s, t, hst⟩ := List.mem_iff_append.1 (List.mem_finRange k)
  have nd := List.nodup_finRange n
  rw [hst] at nd ⊢
  rw [List.perm_middle.nodup_iff, List.nodup_cons] at nd
  have hne : ∀ j ∈ s ++ t, f j = [] := fun j hj => h j fun e => nd.1 (e ▸ hj)
  rw [List.flatMap_append, List.flatMap_cons,
    List.flatMap_eq_nil_iff.2 fun j hj => hne j (List.mem_append_left _ hj),
    List.flatMap_eq_nil_iff.2 fun j hj => hne j (List.mem_append_right _ hj)]
  simp

namespace System

namespace Witness

variable {sys : System}

/-- The messages a witness pushes on `bus`. -/
def pushed (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F)) : List (Array F) :=
  pushesOn bus (sys.globalInteractions publics) ++
    (List.finRange sys.airs.length).flatMap fun k => (w.instances k).flatMap (pushes k)

/-- The messages a witness pulls from `bus`. -/
def pulled (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F)) : List (Array F) :=
  pullsOn bus (sys.globalInteractions publics) ++
    (List.finRange sys.airs.length).flatMap fun k => (w.instances k).flatMap (pulls k)

/-- If only the instances of AIR `k` push on `bus`, the witness pushes what the global terms push,
then what they push. -/
theorem pushed_eq_single (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F)) (k : Fin sys.airs.length)
    (h : ∀ j, j ≠ k → ∀ inst, pushes j inst = []) :
    w.pushed publics bus pushes =
      pushesOn bus (sys.globalInteractions publics) ++ (w.instances k).flatMap (pushes k) := by
  rw [pushed, flatMap_finRange_of_eq_nil _ k fun j hj => by simp [h j hj]]

/-- If only the instances of AIR `k` pull from `bus`, the witness pulls what the global terms pull,
then what they pull. -/
theorem pulled_eq_single (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F)) (k : Fin sys.airs.length)
    (h : ∀ j, j ≠ k → ∀ inst, pulls j inst = []) :
    w.pulled publics bus pulls =
      pullsOn bus (sys.globalInteractions publics) ++ (w.instances k).flatMap (pulls k) := by
  rw [pulled, flatMap_finRange_of_eq_nil _ k fun j hj => by simp [h j hj]]

end Witness

/-- A system is sound with respect to `channels`, a spec for each of its AIRs and, on its counted
buses `counted`, what an instance of each AIR pushes and pulls there, when every accepted witness
meets the guarantees of all its interactions and the spec of every instance, and on every counted
bus pushes the messages it pulls, up to order, fewer than the characteristic. -/
def Soundness (channels : Channels F) (sys : System) (Spec : Fin sys.airs.length → Instance F → Prop)
    (counted : List ℕ := [])
    (pushes : Fin sys.airs.length → ℕ → Instance F → List (Array F) := fun _ _ _ => [])
    (pulls : Fin sys.airs.length → ℕ → Instance F → List (Array F) := fun _ _ _ => []) : Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w →
    (∀ x ∈ w.interactions publics, x.Guarantees (channels x.busId) publics) ∧
    (∀ k, ∀ inst ∈ w.instances k, Spec k inst) ∧
    ∀ bus ∈ counted,
      (w.pushed publics bus fun k => pushes k bus).Perm (w.pulled publics bus fun k => pulls k bus) ∧
      ((w.pulled publics bus fun k => pulls k bus).length < ringChar F ∨ ringChar F = 0)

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
  /-- Every AIR that uses a bus another AIR counts counts it too, and so declares what it pushes
  and pulls there: nothing reaches a counted bus outside the ledgers. -/
  counted : ∀ a ∈ airs, ∀ bus ∈ airs.flatMap (·.countedBuses), bus ∈ a.air.buses →
      bus ∈ a.countedBuses := by
    intro _ _ _ h
    exact absurd h List.not_mem_nil
  /-- On a counted bus, the global terms have multiplicities `0`, `1` and `-1` only. -/
  globalUnitMults : ∀ (publics : ℕ → F), ∀ bus ∈ airs.flatMap (·.countedBuses),
      UnitMultsOn bus (globalTerms.map (·.eval (System.globalEnv publics) 0)) := by
    intro _ _ h
    exact absurd h List.not_mem_nil

namespace FormalSystem

def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)
  globalTerms := fs.globalTerms

/-- The counted buses of the system. -/
def countedBuses (fs : FormalSystem F) : List ℕ :=
  fs.airs.flatMap (·.countedBuses)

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

/-- On every counted bus of a witness whose constraints hold and whose buses balance, the messages
pushed are the messages pulled, up to order, as the global terms and the AIRs' ledgers give them. -/
theorem matched (fs : FormalSystem F) (publics : ℕ → F) (w : fs.system.Witness F)
    (constraints : w.ConstraintsHold) (balanced : w.Balanced publics) {bus : ℕ}
    (h_bus : bus ∈ fs.countedBuses) :
    (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus).Perm
        (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus) ∧
      ((w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus).length < ringChar F ∨
        ringChar F = 0) := by
  -- an AIR that uses the bus counts it
  have h_counted : ∀ k, bus ∈ fs.system.airs[k].buses → bus ∈ (fs.formal k).countedBuses := by
    intro k h
    rw [← formal_air] at h
    exact fs.counted _ (List.getElem_mem _) bus h_bus h
  -- its constraints give its ledger
  have ledger : ∀ k, bus ∈ (fs.formal k).countedBuses → ∀ inst ∈ w.instances k,
      UnitMultsOn bus (fs.system.airs[k].interactions inst) ∧
      (pushesOn bus (fs.system.airs[k].interactions inst)).Perm
        ((fs.formal k).ledgerPushes bus inst) ∧
      (pullsOn bus (fs.system.airs[k].interactions inst)).Perm
        ((fs.formal k).ledgerPulls bus inst) := by
    intro k hk inst h_inst
    have := (fs.formal k).ledger bus hk inst (by rw [formal_air]; exact constraints k inst h_inst)
    rw [formal_air] at this
    simpa [FormalAir.ledgerPushes, FormalAir.ledgerPulls, hk] using this
  -- an instance of an AIR that does not count the bus does not use it
  have unused : ∀ k, bus ∉ (fs.formal k).countedBuses → ∀ inst : Instance F,
      ∀ x ∈ fs.system.airs[k].interactions inst, x.busId ≠ bus :=
    fun k hk inst x hx hxb => hk (h_counted k (hxb ▸ Air.bus_mem_buses hx))
  -- every multiplicity on the bus is `0`, `1` or `-1`
  have unit : UnitMultsOn bus (w.interactions publics) := by
    intro x hx hxb
    rcases System.Witness.mem_interactions.1 hx with hg | ⟨k, inst, h_inst, hx⟩
    · exact fs.globalUnitMults publics bus h_bus x hg hxb
    · by_cases hk : bus ∈ (fs.formal k).countedBuses
      · exact (ledger k hk inst h_inst).1 x hx hxb
      · exact absurd hxb (unused k hk inst x hx)
  -- the bus, as the global terms' interactions, then every instance's, given by the ledgers
  have epush : (pushesOn bus (w.interactions publics)).Perm
      (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus) := by
    rw [System.Witness.interactions, pushesOn_append, System.Witness.airInteractions,
      pushesOn_flatMap, System.Witness.pushed]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pushesOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).countedBuses
    · exact (ledger k hk inst h_inst).2.1
    · rw [FormalAir.ledgerPushes_of_not_mem _ hk, pushesOn_eq_nil (unused k hk inst)]
  have epull : (pullsOn bus (w.interactions publics)).Perm
      (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus) := by
    rw [System.Witness.interactions, pullsOn_append, System.Witness.airInteractions,
      pullsOn_flatMap, System.Witness.pulled]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pullsOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).countedBuses
    · exact (ledger k hk inst h_inst).2.2
    · rw [FormalAir.ledgerPulls_of_not_mem _ hk, pullsOn_eq_nil (unused k hk inst)]
  -- balance, read as counts
  refine ⟨epush.symm.trans ((pushesOn_perm_pullsOn (balanced bus) unit).trans epull), ?_⟩
  rw [← epull.length_eq]
  exact length_pullsOn_lt (balanced bus)

/-- An ordered system of sound AIRs is sound.

The proof has two phases. First, by induction over the AIRs in order, every instance meets
its requirements and its spec. A guarantee an AIR relies on follows, by balance, from the
requirements of the pushes of the same message, which come from the global terms, from earlier
AIRs or from constraints alone. Then every requirement holds, so by balance every guarantee
holds, also on the buses no AIR relied on. On the counted buses, balance gives the rest
(`matched`). -/
theorem soundness (fs : FormalSystem F) (ordered : fs.Ordered) :
    fs.system.Soundness fs.channels (fun k => (fs.formal k).Spec) fs.countedBuses
      (fun k => (fs.formal k).ledgerPushes) (fun k => (fs.formal k).ledgerPulls) := by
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
  refine ⟨fun x hx => ?_, fun k inst h_inst => (key _ k rfl inst h_inst).2,
    fun bus h_bus => fs.matched publics w constraints balanced h_bus⟩
  apply guarantees_of_pushes x hx
  intro y hy hy_bus _ _ _
  rw [← hy_bus]
  rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k, inst, h_inst, hy'⟩
  · exact global y hy'
  · rw [← hpub k inst h_inst]
    exact (key _ k rfl inst h_inst).1 y hy'

end FormalSystem

end PilLean
