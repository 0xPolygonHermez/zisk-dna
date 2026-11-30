import PilLean.Semantics.System
import PilLean.Security.Air
import PilLean.Utils.List

/-!
# Soundness of a System of AIRs

The verifier checks only that every instance satisfies its constraints and that every bus
balances (`System.Accepts`). Soundness says what that buys, measured against what a proof claims:
a meaning for each bus (`Channels`), a spec for each AIR, and, on the counted buses, what each AIR
pushes and pulls there. A system is *sound* (`System.Soundness`) when, for any public inputs,
every witness the verifier accepts has these three properties:

* Every interaction gets its guarantee: whatever an AIR pulled from a bus has the bus's meaning.
* Every instance of every AIR meets its AIR's spec.
* On every counted bus, the messages pushed are the messages pulled, up to order, as the AIRs
  declare them.

A `FormalSystem` packs AIRs that are each proved sound on their own with a rank that meets what
each of them needs. `FormalSystem.soundness` proves that every formal system is sound.
-/

namespace PilLean

open PilLean.Utils

variable {F : Type} [Field F] [DecidableEq F]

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
lemma pushed_eq_single (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F)) (k : Fin sys.airs.length)
    (h : ∀ j, j ≠ k → ∀ inst, pushes j inst = []) :
    w.pushed publics bus pushes =
      pushesOn bus (sys.globalInteractions publics) ++ (w.instances k).flatMap (pushes k) := by
  rw [pushed, flatMap_finRange_of_eq_nil _ k fun j hj => by simp [h j hj]]

/-- If only the instances of AIR `k` pull from `bus`, the witness pulls what the global terms pull,
then what they pull. -/
lemma pulled_eq_single (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F)) (k : Fin sys.airs.length)
    (h : ∀ j, j ≠ k → ∀ inst, pulls j inst = []) :
    w.pulled publics bus pulls =
      pullsOn bus (sys.globalInteractions publics) ++ (w.instances k).flatMap (pulls k) := by
  rw [pulled, flatMap_finRange_of_eq_nil _ k fun j hj => by simp [h j hj]]

/-- If only the instances of AIRs `k` and `k'` push on `bus`, the witness pushes, up to order, what
the global terms push, then what they push. -/
lemma pushed_perm_pair (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F)) {k k' : Fin sys.airs.length}
    (hkk : k ≠ k') (h : ∀ j, j ≠ k → j ≠ k' → ∀ inst, pushes j inst = []) :
    (w.pushed publics bus pushes).Perm (pushesOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pushes k) ++ (w.instances k').flatMap (pushes k'))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_pair _ hkk fun j hj hj' => by simp [h j hj hj'])

/-- If only the instances of AIRs `k` and `k'` pull from `bus`, the witness pulls, up to order, what
the global terms pull, then what they pull. -/
lemma pulled_perm_pair (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F)) {k k' : Fin sys.airs.length}
    (hkk : k ≠ k') (h : ∀ j, j ≠ k → j ≠ k' → ∀ inst, pulls j inst = []) :
    (w.pulled publics bus pulls).Perm (pullsOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pulls k) ++ (w.instances k').flatMap (pulls k'))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_pair _ hkk fun j hj hj' => by simp [h j hj hj'])

/-- If only the instances of AIRs `k`, `k'` and `k''` push on `bus`, the witness pushes, up to
order, what the global terms push, then what they push. -/
lemma pushed_perm_triple (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F))
    {k k' k'' : Fin sys.airs.length} (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k' ≠ k'')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → ∀ inst, pushes j inst = []) :
    (w.pushed publics bus pushes).Perm (pushesOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pushes k) ++ ((w.instances k').flatMap (pushes k') ++
        (w.instances k'').flatMap (pushes k'')))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_triple _ h1 h2 h3 fun j hj hj' hj'' => by
    simp [h j hj hj' hj''])

/-- If only the instances of AIRs `k`, `k'` and `k''` pull from `bus`, the witness pulls, up to
order, what the global terms pull, then what they pull. -/
lemma pulled_perm_triple (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F))
    {k k' k'' : Fin sys.airs.length} (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k' ≠ k'')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → ∀ inst, pulls j inst = []) :
    (w.pulled publics bus pulls).Perm (pullsOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pulls k) ++ ((w.instances k').flatMap (pulls k') ++
        (w.instances k'').flatMap (pulls k'')))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_triple _ h1 h2 h3 fun j hj hj' hj'' => by
    simp [h j hj hj' hj''])

/-- If only the instances of four AIRs push on `bus`, the witness pushes, up to order, what the
global terms push, then what they push. -/
lemma pushed_perm_quad (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F))
    {k k' k'' k''' : Fin sys.airs.length} (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k ≠ k''')
    (h4 : k' ≠ k'') (h5 : k' ≠ k''') (h6 : k'' ≠ k''')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → j ≠ k''' → ∀ inst, pushes j inst = []) :
    (w.pushed publics bus pushes).Perm (pushesOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pushes k) ++ ((w.instances k').flatMap (pushes k') ++
        ((w.instances k'').flatMap (pushes k'') ++ (w.instances k''').flatMap (pushes k'''))))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_quad _ h1 h2 h3 h4 h5 h6
    fun j hj hj' hj'' hj''' => by simp [h j hj hj' hj'' hj'''])

/-- If only the instances of four AIRs pull from `bus`, the witness pulls, up to order, what the
global terms pull, then what they pull. -/
lemma pulled_perm_quad (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F))
    {k k' k'' k''' : Fin sys.airs.length} (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k ≠ k''')
    (h4 : k' ≠ k'') (h5 : k' ≠ k''') (h6 : k'' ≠ k''')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → j ≠ k''' → ∀ inst, pulls j inst = []) :
    (w.pulled publics bus pulls).Perm (pullsOn bus (sys.globalInteractions publics) ++
      ((w.instances k).flatMap (pulls k) ++ ((w.instances k').flatMap (pulls k') ++
        ((w.instances k'').flatMap (pulls k'') ++ (w.instances k''').flatMap (pulls k'''))))) :=
  List.Perm.append_left _ (flatMap_finRange_perm_quad _ h1 h2 h3 h4 h5 h6
    fun j hj hj' hj'' hj''' => by simp [h j hj hj' hj'' hj'''])

/-- If only the instances of the AIRs `ks`, without repetition, push on `bus`, the witness pushes,
up to order, what the global terms push, then what they push. -/
lemma pushed_perm_list (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pushes : Fin sys.airs.length → Instance F → List (Array F))
    (ks : List (Fin sys.airs.length)) (hks : ks.Nodup)
    (h : ∀ j, j ∉ ks → ∀ inst, pushes j inst = []) :
    (w.pushed publics bus pushes).Perm (pushesOn bus (sys.globalInteractions publics) ++
      ks.flatMap fun k => (w.instances k).flatMap (pushes k)) :=
  List.Perm.append_left _ (flatMap_finRange_perm_list _ ks hks fun j hj => by simp [h j hj])

/-- If only the instances of the AIRs `ks`, without repetition, pull from `bus`, the witness pulls,
up to order, what the global terms pull, then what they pull. -/
lemma pulled_perm_list (w : sys.Witness F) (publics : ℕ → F) (bus : ℕ)
    (pulls : Fin sys.airs.length → Instance F → List (Array F))
    (ks : List (Fin sys.airs.length)) (hks : ks.Nodup)
    (h : ∀ j, j ∉ ks → ∀ inst, pulls j inst = []) :
    (w.pulled publics bus pulls).Perm (pullsOn bus (sys.globalInteractions publics) ++
      ks.flatMap fun k => (w.instances k).flatMap (pulls k)) :=
  List.Perm.append_left _ (flatMap_finRange_perm_list _ ks hks fun j hj => by simp [h j hj])

end Witness

/-! ## Formal Systems -/

/-- What it means for a system to be sound, given what a proof claims about it: the meaning of
each bus (`channels`), a spec for each AIR (`Spec`), and on each counted bus (`counted`) what an
instance of each AIR pushes there (`pushes`) and pulls from it (`pulls`).

The system is sound when, for any public inputs, every witness the verifier accepts has three
properties:

1. **Guarantees.** Every interaction gets its guarantee: whatever an AIR pulls from a bus has the
   bus's meaning.
2. **Specs.** Every instance of every AIR meets its AIR's spec.
3. **Counted buses.** On every counted bus, the messages the witness pushes are the messages it
   pulls, up to order, as `pushes` and `pulls` give them, together with the global terms. -/
def Soundness (channels : Channels F) (sys : System)
    (Spec : Fin sys.airs.length → (ℕ → F) → Instance F → Prop)
    (counted : List ℕ := [])
    (pushes : Fin sys.airs.length → ℕ → (ℕ → F) → Instance F → List (Array F) :=
      fun _ _ _ _ => [])
    (pulls : Fin sys.airs.length → ℕ → (ℕ → F) → Instance F → List (Array F) :=
      fun _ _ _ _ => [])
    (commitment : Commitment := fun _ _ => 0) : Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w commitment →
    (∀ x ∈ w.interactions publics, x.Guarantees (channels x.busId) publics) ∧
    (∀ k, ∀ inst ∈ w.instances k, Spec k publics inst) ∧
    ∀ bus ∈ counted,
      (w.pushed publics bus fun k => pushes k bus publics).Perm
        (w.pulled publics bus fun k => pulls k bus publics) ∧
      ((w.pulled publics bus fun k => pulls k bus publics).length < ringChar F ∨ ringChar F = 0)

end System

/-- A system whose AIRs are each proved sound against one channel assignment, and a rank on
messages that meets what every AIR needs of it. Every formal system is sound
(`FormalSystem.soundness`). -/
structure FormalSystem (F : Type) [Field F] [DecidableEq F] where
  /-- The channels of the formal system. -/
  channels : Channels F
  /-- The rank of every message: a push is justified only by guarantees of lower rank. -/
  rank : Rank F
  /-- The commitment to the cached columns, made once per program. -/
  commitment : Commitment := fun _ _ => 0
  /-- The AIRs of the formal system. -/
  airs : List (FormalAir F channels commitment)
  /-- The rank meets what every AIR needs of it. -/
  ranked : ∀ a ∈ airs, a.ranks rank
  /-- Every message on a bus has its channel's arity. -/
  arity : ∀ a ∈ airs, a.air.RespectsArity fun bus => (channels bus).arity
  /-- Every channel is normal. -/
  normal : ∀ bus, (channels bus).Normal
  /-- The global terms of the system. -/
  globalTerms : List BusTerm := []
  /-- Every message of a global term has its channel's arity. -/
  globalArity : ∀ t ∈ globalTerms, t.msg.length = (channels t.busId).arity := by
    intros; simp_all
  /-- The global terms meet their requirements, without any guarantee. -/
  globalRequirements : ∀ (publics : ℕ → F), ∀ t ∈ globalTerms,
      (t.eval (System.globalEnv publics) 0).Requirements (channels t.busId) publics := by
    intros; simp_all
  /-- Every AIR that uses a bus another AIR counts counts it too, and so declares what it pushes
  and pulls there: nothing reaches a counted bus outside the ledgers. -/
  counted : ∀ a ∈ airs, ∀ bus ∈ airs.flatMap (·.ledger.buses), bus ∈ a.air.buses →
      bus ∈ a.ledger.buses := by
    intro _ _ _ h
    exact absurd h List.not_mem_nil
  /-- On a counted bus, the global terms have multiplicities `0`, `1` and `-1` only. -/
  globalUnitMults : ∀ (publics : ℕ → F), ∀ bus ∈ airs.flatMap (·.ledger.buses),
      UnitMultsOn bus (globalTerms.map (·.eval (System.globalEnv publics) 0)) := by
    intro _ _ h
    exact absurd h List.not_mem_nil

namespace FormalSystem

/-- The system the verifier sees. -/
def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)
  globalTerms := fs.globalTerms

/-- The counted buses of the system. -/
def countedBuses (fs : FormalSystem F) : List ℕ :=
  fs.airs.flatMap (·.ledger.buses)

/-- The formal AIR at position `k`. -/
def formal (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    FormalAir F fs.channels fs.commitment :=
  fs.airs[k.val]'(by simpa [system] using k.2)

/-- The AIR of the formal AIR at position `k` is the AIR of the system at position `k`. -/
@[simp] lemma formal_air (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    (fs.formal k).air = fs.system.airs[k] := by
  exact (List.getElem_map (f := (·.air)) (l := fs.airs) (h := k.2)).symm

/-- The formal AIR at position `k` is sound for the system's rank. -/
lemma formal_soundness (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    (fs.formal k).air.Soundness fs.channels fs.rank (fs.formal k).Spec fs.commitment :=
  (fs.formal k).soundness fs.rank (fs.ranked _ (List.getElem_mem _))

/-- On every counted bus of a witness whose constraints hold, whose buses balance, and whose
instances get their guarantees, the messages pushed are the messages pulled, up to order, as the
global terms and the AIRs' ledgers give them. -/
theorem matched (fs : FormalSystem F) (publics : ℕ → F) (w : fs.system.Witness F)
    (constraints : w.ConstraintsHold publics) (balanced : w.Balanced publics)
    (opens : w.Opens fs.commitment)
    (hguar : ∀ k, ∀ inst ∈ w.instances k, (fs.formal k).air.Guarantees fs.channels publics inst)
    {bus : ℕ} (h_bus : bus ∈ fs.countedBuses) :
    (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus publics).Perm
        (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics) ∧
      ((w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics).length < ringChar F ∨
        ringChar F = 0) := by
  -- an AIR that uses the bus counts it
  have h_counted : ∀ k, bus ∈ fs.system.airs[k].buses → bus ∈ (fs.formal k).ledger.buses := by
    intro k h
    rw [← formal_air] at h
    exact fs.counted _ (List.getElem_mem _) bus h_bus h
  -- its constraints and its guarantees give its ledger
  have ledger : ∀ k, bus ∈ (fs.formal k).ledger.buses → ∀ inst ∈ w.instances k,
      UnitMultsOn bus (fs.system.airs[k].interactions publics inst) ∧
      (pushesOn bus (fs.system.airs[k].interactions publics inst)).Perm
        ((fs.formal k).ledgerPushes bus publics inst) ∧
      (pullsOn bus (fs.system.airs[k].interactions publics inst)).Perm
        ((fs.formal k).ledgerPulls bus publics inst) := by
    intro k hk inst h_inst
    have := (fs.formal k).ledger.holds bus hk publics inst
      (by rw [formal_air]; exact constraints k inst h_inst)
      (by rw [formal_air]; exact opens k inst h_inst)
      (hguar k inst h_inst)
    rw [← formal_air]
    simpa [FormalAir.ledgerPushes, FormalAir.ledgerPulls, hk] using this
  -- an instance of an AIR that does not count the bus does not use it
  have unused : ∀ k, bus ∉ (fs.formal k).ledger.buses → ∀ inst : Instance F,
      ∀ x ∈ fs.system.airs[k].interactions publics inst, x.busId ≠ bus :=
    fun k hk inst x hx hxb => hk (h_counted k (hxb ▸ Air.bus_mem_buses hx))
  -- every multiplicity on the bus is `0`, `1` or `-1`
  have unit : UnitMultsOn bus (w.interactions publics) := by
    intro x hx hxb
    rcases System.Witness.mem_interactions.1 hx with hg | ⟨k, inst, h_inst, hx⟩
    · exact fs.globalUnitMults publics bus h_bus x hg hxb
    · by_cases hk : bus ∈ (fs.formal k).ledger.buses
      · exact (ledger k hk inst h_inst).1 x hx hxb
      · exact absurd hxb (unused k hk inst x hx)
  -- the bus, as the global terms' interactions, then every instance's, given by the ledgers
  have epush : (pushesOn bus (w.interactions publics)).Perm
      (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus publics) := by
    rw [System.Witness.interactions, pushesOn_append, System.Witness.airInteractions,
      pushesOn_flatMap, System.Witness.pushed]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pushesOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).ledger.buses
    · exact (ledger k hk inst h_inst).2.1
    · rw [FormalAir.ledgerPushes_of_not_mem _ hk publics, pushesOn_eq_nil (unused k hk inst)]
  have epull : (pullsOn bus (w.interactions publics)).Perm
      (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics) := by
    rw [System.Witness.interactions, pullsOn_append, System.Witness.airInteractions,
      pullsOn_flatMap, System.Witness.pulled]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pullsOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).ledger.buses
    · exact (ledger k hk inst h_inst).2.2
    · rw [FormalAir.ledgerPulls_of_not_mem _ hk publics, pullsOn_eq_nil (unused k hk inst)]
  -- balance, read as counts
  refine ⟨epush.symm.trans ((pushesOn_perm_pullsOn (balanced bus) unit).trans epull), ?_⟩
  rw [← epull.length_eq]
  exact length_pullsOn_lt (balanced bus)

/-- Every formal system is sound.

By strong induction on the rank: if every interaction of rank below `n` gets its guarantee, so
does every interaction of rank `n`. By balance, its guarantee follows from the requirements of
the pushes of its message, of the same rank; each comes from a global term, which needs nothing,
or from an instance whose soundness gives it from guarantees of rank below `n`. Then every
guarantee holds, so every spec does; on the counted buses, balance gives the rest (`matched`). -/
theorem soundness (fs : FormalSystem F) :
    fs.system.Soundness fs.channels (fun k => (fs.formal k).Spec) fs.countedBuses
      (fun k => (fs.formal k).ledgerPushes) (fun k => (fs.formal k).ledgerPulls)
      fs.commitment := by
  intro publics w ⟨constraints, balanced, opens⟩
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
  -- by strong induction, every interaction of rank below `n` gets its guarantee
  have below : ∀ n, ∀ x ∈ w.interactions publics, fs.rank x.busId x.msg < n →
      x.Guarantees (fs.channels x.busId) publics := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · exact ih x hx h
      -- an interaction of rank `n`: every push of its message meets its requirement
      apply guarantees_of_pushes x hx
      intro y hy hy_bus hy_msg _ _
      rw [← hy_bus]
      rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k, inst, h_inst, hy'⟩
      · exact global y hy'
      -- from its instance's soundness, with the guarantees of rank below `n`
      have sound := fs.formal_soundness k
      rw [formal_air] at sound
      refine (sound publics inst (constraints k inst h_inst) (opens k inst h_inst)).1 y hy'
        fun z hz hzr => ?_
      rw [hy_bus, hy_msg, h] at hzr
      exact ih z (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hz⟩)) hzr
  -- so every interaction gets its guarantee
  have all : ∀ x ∈ w.interactions publics, x.Guarantees (fs.channels x.busId) publics :=
    fun x hx => below _ x hx (Nat.lt_succ_self _)
  have hguar : ∀ k, ∀ inst ∈ w.instances k,
      (fs.formal k).air.Guarantees fs.channels publics inst := by
    intro k inst h_inst x hx _
    rw [formal_air] at hx
    exact all x (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩))
  refine ⟨all, fun k inst h_inst => ?_,
    fun bus h_bus => fs.matched publics w constraints balanced opens hguar h_bus⟩
  -- every spec, from all the guarantees of its instance
  exact (fs.formal_soundness k publics inst
    (by rw [formal_air]; exact constraints k inst h_inst)
    (by rw [formal_air]; exact opens k inst h_inst)).2 (hguar k inst h_inst)

end FormalSystem

end PilLean
