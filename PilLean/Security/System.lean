import PilLean.Bus.Balance
import PilLean.Security.Air

/-!
# Soundness of a system of AIRs

A system is a list of AIRs, each of which the prover may instantiate any number of times,
together with global bus terms, which belong to the proof as a whole and read only the public
inputs. The verifier accepts a witness when every instance satisfies its AIR's constraints and
every bus balances, global terms included (`System.Accepts`). Balance is what a lookup argument
such as LogUp establishes; here it is part of what the verifier checks.

A system is *sound* when every witness the verifier accepts meets every channel guarantee and
every AIR's spec: whatever an AIR assumed from a bus is true.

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
theorem mem_interactions {w : sys.Witness F} {publics : ℕ → F} {x : Interaction F} :
    x ∈ w.interactions publics ↔ x ∈ sys.globalInteractions publics ∨
      ∃ k, ∃ inst ∈ w.instances k, x ∈ sys.airs[k].interactions inst := by
  simp [interactions, airInteractions]

/-- Every instance satisfies its AIR's constraints. -/
def ConstraintsHold (w : sys.Witness F) : Prop :=
  ∀ k, ∀ inst ∈ w.instances k, sys.airs[k].ConstraintsHold inst

/-- Every bus balances: on each bus, every message has total multiplicity zero,
and there are fewer interactions than the characteristic. -/
def Balanced (w : sys.Witness F) (publics : ℕ → F) : Prop :=
  ∀ bus : ℕ, BalancedInteractions ((w.interactions publics).filter (·.busId = bus))

end Witness

/-- What the verifier checks: every instance satisfies its AIR's constraints and sees
these public inputs, and every bus balances, global terms included. -/
def Accepts (publics : ℕ → F) (w : sys.Witness F) : Prop :=
  w.ConstraintsHold ∧ w.Balanced publics ∧ ∀ k, ∀ inst ∈ w.instances k, inst.publics = publics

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
requirements to it, except on its own state buses. This rules out circular reasoning: a
guarantee an AIR relies on is always backed by requirements that are proved first, or, on a
state bus, by requirements of the same AIR at a lower rank (`FormalAir.rank_lt`).

In particular an AIR may both rely on a bus's guarantees and add requirements to it only if it
is one of its state buses, and then no other AIR may rely on that bus and add requirements to
it. -/
def Ordered (fs : FormalSystem F) : Prop :=
  ∀ i j : Fin fs.system.airs.length, ∀ bus ∈ (fs.formal i).guaranteeBuses,
    bus ∈ (fs.formal j).requirementBuses → j < i ∨ (j = i ∧ bus ∈ (fs.formal i).stateBuses)

/-- An ordered system of sound AIRs is sound.

The proof has two phases. First, by induction over the AIRs in order, every instance meets
its requirements and its spec. A guarantee an AIR relies on follows, by balance, from the
requirements of the pushes of the same message, which come from the global terms, from earlier
AIRs or from constraints alone; on the AIR's own state buses, they come from instances of the
same AIR, whose pulls have lower ranks, and an inner induction on the rank applies. Then every
requirement holds, so by balance every guarantee holds, also on the buses no AIR relied on. -/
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
  -- an interaction that is not a pull is guaranteed nothing
  have not_pull : ∀ x : Interaction F, x.mult ≠ -1 →
      x.Guarantees (fs.channels x.busId) publics := by
    intro x hx _
    have := fs.normal x.busId
    exact RawChannel.Normal.grts_of_ne_neg_one _ _ _ hx
  -- phase 1: every instance of the AIR at position `k` meets its requirements and its spec,
  -- by strong induction on `k`
  have key : ∀ n (k : Fin fs.system.airs.length), k.val = n → ∀ inst ∈ w.instances k,
      fs.system.airs[k].Requirements fs.channels inst ∧ (fs.formal k).Spec inst := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk
    have sound := (fs.formal k).soundness
    have rank_lt := (fs.formal k).rank_lt
    rw [formal_air] at sound rank_lt
    -- the requirements of an interaction on a bus AIR `k` relies on: it comes from the global
    -- terms, from an earlier AIR or from an AIR that meets them by its constraints alone, or
    -- else from an instance of AIR `k` itself on one of its state buses
    have reqs : ∀ y ∈ w.interactions publics, y.busId ∈ (fs.formal k).guaranteeBuses →
        (∀ inst ∈ w.instances k, y ∈ fs.system.airs[k].interactions inst →
          y.busId ∈ (fs.formal k).stateBuses → y.Requirements (fs.channels y.busId) publics) →
        y.Requirements (fs.channels y.busId) publics := by
      intro y hy h_relied h_self
      rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k', inst', h_inst', hy'⟩
      · exact global y hy'
      rw [← hpub k' inst' h_inst']
      by_cases h_req : y.busId ∈ (fs.formal k').requirementBuses
      · rcases ordered k k' y.busId h_relied h_req with hlt | ⟨rfl, h_state⟩
        · -- an AIR that adds requirements to this bus comes earlier
          exact (ih k'.val (hk ▸ hlt) k' rfl inst' h_inst').1 y hy'
        · rw [hpub k' inst' h_inst']
          exact h_self inst' h_inst' hy' h_state
      · -- any other AIR meets them by its constraints alone
        exact (fs.formal k').requirementBuses_complete inst' (by
          rw [formal_air]; exact constraints k' inst' h_inst') y (by rwa [formal_air]) h_req
    -- the guarantees on the buses AIR `k` relies on, other than its state buses
    have others : ∀ inst ∈ w.instances k, fs.system.airs[k].Guarantees fs.channels
        ((fs.formal k).guaranteeBuses.filter (· ∉ (fs.formal k).stateBuses)) inst := by
      intro inst h_inst x hx h_bus
      rw [List.mem_filter, decide_eq_true_eq] at h_bus
      rw [hpub k inst h_inst]
      apply guarantees_of_pushes x
        (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩))
      intro y hy hy_bus _ _ _
      rw [← hy_bus]
      refine reqs y hy (by rw [hy_bus]; exact h_bus.1) fun _ _ _ h => ?_
      exact absurd (by rwa [hy_bus] at h) h_bus.2
    -- the guarantees on AIR `k`'s state buses, by strong induction on the rank: a pull is
    -- matched by a push of the same message, and if an instance of AIR `k` made that push,
    -- the pulls it relied on have lower ranks
    have state : ∀ r, ∀ x ∈ w.interactions publics, x.busId ∈ (fs.formal k).stateBuses →
        (fs.formal k).rank x.busId x.msg < r → x.Guarantees (fs.channels x.busId) publics := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih_rank =>
      intro x hx h_state h_rank
      apply guarantees_of_pushes x hx
      intro y hy hy_bus hy_msg hy_zero hy_pull
      rw [← hy_bus]
      refine reqs y hy (by rw [hy_bus]; exact (fs.formal k).stateBuses_relied _ h_state) ?_
      intro inst h_inst hy' _
      rw [← hpub k inst h_inst]
      refine (sound inst (constraints k inst h_inst) ?_).1 y hy'
      intro z hz h_relied
      rw [hpub k inst h_inst]
      by_cases hz_state : z.busId ∈ (fs.formal k).stateBuses
      · by_cases hz_pull : z.mult = -1
        · apply ih_rank _ h_rank z
            (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hz⟩)) hz_state
          have := rank_lt inst (constraints k inst h_inst) (others inst h_inst) z hz y hy'
            hz_state (by rw [hy_bus]; exact h_state) hz_pull hy_zero hy_pull
          rwa [hy_bus, hy_msg] at this
        · exact not_pull z hz_pull
      · rw [← hpub k inst h_inst]
        exact others inst h_inst z hz (List.mem_filter.2 ⟨h_relied, decide_eq_true hz_state⟩)
    intro inst h_inst
    refine sound inst (constraints k inst h_inst) ?_
    intro x hx h_relied
    by_cases h_state : x.busId ∈ (fs.formal k).stateBuses
    · rw [hpub k inst h_inst]
      exact state _ x (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩)) h_state
        (Nat.lt_succ_self _)
    · exact others inst h_inst x hx (List.mem_filter.2 ⟨h_relied, decide_eq_true h_state⟩)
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
