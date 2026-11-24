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
lemma flatMap_finRange_of_eq_nil {α : Type} {n : ℕ} (f : Fin n → List α) (k : Fin n)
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

/-- A flat map of two lists at each place is, up to order, the two flat maps. -/
lemma flatMap_append_perm {α β : Type} (l : List β) (g h : β → List α) :
    (l.flatMap fun j => g j ++ h j).Perm (l.flatMap g ++ l.flatMap h) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (g a) ?_
    refine (List.Perm.append_left (h a) ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- A flat map that is empty but at two places is, up to order, those two lists. -/
lemma flatMap_finRange_perm_pair {α : Type} {n : ℕ} (f : Fin n → List α) {k k' : Fin n}
    (hkk : k ≠ k') (h : ∀ j, j ≠ k → j ≠ k' → f j = []) :
    ((List.finRange n).flatMap f).Perm (f k ++ f k') := by
  have e : (List.finRange n).flatMap f = (List.finRange n).flatMap fun j =>
      (if j = k' then [] else f j) ++ (if j = k' then f k' else []) := by
    congr 1; funext j; split_ifs with hj <;> simp [hj]
  rw [e]
  refine (flatMap_append_perm _ _ _).trans ?_
  rw [flatMap_finRange_of_eq_nil _ k fun j hj => by
      split_ifs with hj'
      · rfl
      · exact h j hj hj',
    flatMap_finRange_of_eq_nil _ k' fun j hj => by simp [hj]]
  simp [hkk]

/-- A flat map that is empty but at three places is, up to order, those three lists. -/
lemma flatMap_finRange_perm_triple {α : Type} {n : ℕ} (f : Fin n → List α) {k k' k'' : Fin n}
    (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k' ≠ k'')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → f j = []) :
    ((List.finRange n).flatMap f).Perm (f k ++ (f k' ++ f k'')) := by
  have e : (List.finRange n).flatMap f = (List.finRange n).flatMap fun j =>
      (if j = k'' then [] else f j) ++ (if j = k'' then f k'' else []) := by
    congr 1; funext j; split_ifs with hj <;> simp [hj]
  rw [e]
  refine (flatMap_append_perm _ _ _).trans ?_
  rw [flatMap_finRange_of_eq_nil (fun j => if j = k'' then f k'' else []) k'' fun j hj => by
    simp [hj]]
  have hp := flatMap_finRange_perm_pair (fun j => if j = k'' then [] else f j) h1
    fun j hj hj' => by
      split_ifs with hj''
      · rfl
      · exact h j hj hj' hj''
  simp only [h2, h3, ite_false] at hp
  simpa [List.append_assoc] using hp.append_right (f k'')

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

end Witness

/-! ## Soundness of a system -/

/-- A system is sound with respect to `channels`, a spec for each of its AIRs and, on its counted
buses `counted`, what an instance of each AIR pushes and pulls there, when every accepted witness
meets the guarantees of all its interactions and the spec of every instance, and on every counted
bus pushes the messages it pulls, up to order, fewer than the characteristic. -/
def Soundness (channels : Channels F) (sys : System)
    (Spec : Fin sys.airs.length → (ℕ → F) → Instance F → Prop)
    (counted : List ℕ := [])
    (pushes : Fin sys.airs.length → ℕ → (ℕ → F) → Instance F → List (Array F) :=
      fun _ _ _ _ => [])
    (pulls : Fin sys.airs.length → ℕ → (ℕ → F) → Instance F → List (Array F) :=
      fun _ _ _ _ => []) : Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w →
    (∀ x ∈ w.interactions publics, x.Guarantees (channels x.busId) publics) ∧
    (∀ k, ∀ inst ∈ w.instances k, Spec k publics inst) ∧
    ∀ bus ∈ counted,
      (w.pushed publics bus fun k => pushes k bus publics).Perm
        (w.pulled publics bus fun k => pulls k bus publics) ∧
      ((w.pulled publics bus fun k => pulls k bus publics).length < ringChar F ∨ ringChar F = 0)

end System

/-! ## Formal systems -/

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

/-- The system the verifier sees: the AIRs of the formal system and its global terms, without the
proofs. -/
def system (fs : FormalSystem F) : System where
  airs := fs.airs.map (·.air)
  globalTerms := fs.globalTerms

/-- The counted buses of the system. -/
def countedBuses (fs : FormalSystem F) : List ℕ :=
  fs.airs.flatMap (·.countedBuses)

/-- The formal AIR at position `k`. -/
def formal (fs : FormalSystem F) (k : Fin fs.system.airs.length) : FormalAir F fs.channels :=
  fs.airs[k.val]'(by simpa [system] using k.2)

/-- The AIR of the formal AIR at position `k` is the AIR of the system at position `k`. -/
@[simp] lemma formal_air (fs : FormalSystem F) (k : Fin fs.system.airs.length) :
    (fs.formal k).air = fs.system.airs[k] := by
  exact (List.getElem_map (f := (·.air)) (l := fs.airs) (h := k.2)).symm

/-- A bus is *grounded* when every AIR whose requirements there may depend on guarantees relies
on no bus at all. Its guarantees then hold in every accepted witness without any ordering
argument: every push there comes from the global terms or from an AIR that meets its requirements
by its constraints alone. The tables are the typical providers of grounded buses. -/
def Grounded (fs : FormalSystem F) (bus : ℕ) : Prop :=
  ∀ k, bus ∈ (fs.formal k).requirementBuses → (fs.formal k).guaranteeBuses = []

/-- Every AIR that relies on the guarantees of a message comes after every AIR that may add
requirements to the same message. This rules out circular reasoning: a guarantee an AIR relies on
is always backed by requirements that are proved first.

The order is per message, not per bus: an AIR may rely on some messages of a bus
and add requirements to others, as long as the two sets are disjoint. The buses an AIR uses to
narrow its requirements to some messages must be grounded. -/
structure Ordered (fs : FormalSystem F) : Prop where
  /-- A message relied on comes after the AIRs that may add requirements to it. -/
  order : ∀ i j : Fin fs.system.airs.length, ∀ bus ∈ (fs.formal i).guaranteeBuses,
    bus ∈ (fs.formal j).requirementBuses → ∀ msg, (fs.formal i).guaranteeMsgs bus msg →
      (fs.formal j).requirementMsgs bus msg → j < i
  /-- The buses AIRs use to narrow their requirements are grounded. -/
  grounded : ∀ k, ∀ bus ∈ (fs.formal k).groundBuses, fs.Grounded bus

/-! ## Ordered systems are sound -/

/-- On every counted bus of a witness whose constraints hold, whose buses balance, and whose
instances get their guarantees on their grounded buses, the messages pushed are the messages
pulled, up to order, as the global terms and the AIRs' ledgers give them. -/
theorem matched (fs : FormalSystem F) (publics : ℕ → F) (w : fs.system.Witness F)
    (constraints : w.ConstraintsHold publics) (balanced : w.Balanced publics)
    (hground : ∀ k, ∀ inst ∈ w.instances k,
      (fs.formal k).air.Guarantees fs.channels (fs.formal k).groundBuses publics inst)
    {bus : ℕ} (h_bus : bus ∈ fs.countedBuses) :
    (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus publics).Perm
        (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics) ∧
      ((w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics).length < ringChar F ∨
        ringChar F = 0) := by
  -- an AIR that uses the bus counts it
  have h_counted : ∀ k, bus ∈ fs.system.airs[k].buses → bus ∈ (fs.formal k).countedBuses := by
    intro k h
    rw [← formal_air] at h
    exact fs.counted _ (List.getElem_mem _) bus h_bus h
  -- its constraints and its grounded guarantees give its ledger
  have ledger : ∀ k, bus ∈ (fs.formal k).countedBuses → ∀ inst ∈ w.instances k,
      UnitMultsOn bus (fs.system.airs[k].interactions publics inst) ∧
      (pushesOn bus (fs.system.airs[k].interactions publics inst)).Perm
        ((fs.formal k).ledgerPushes bus publics inst) ∧
      (pullsOn bus (fs.system.airs[k].interactions publics inst)).Perm
        ((fs.formal k).ledgerPulls bus publics inst) := by
    intro k hk inst h_inst
    have := (fs.formal k).ledger bus hk publics inst
      (by rw [formal_air]; exact constraints k inst h_inst)
      (hground k inst h_inst)
    rw [formal_air] at this
    simpa [FormalAir.ledgerPushes, FormalAir.ledgerPulls, hk] using this
  -- an instance of an AIR that does not count the bus does not use it
  have unused : ∀ k, bus ∉ (fs.formal k).countedBuses → ∀ inst : Instance F,
      ∀ x ∈ fs.system.airs[k].interactions publics inst, x.busId ≠ bus :=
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
      (w.pushed publics bus fun k => (fs.formal k).ledgerPushes bus publics) := by
    rw [System.Witness.interactions, pushesOn_append, System.Witness.airInteractions,
      pushesOn_flatMap, System.Witness.pushed]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pushesOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).countedBuses
    · exact (ledger k hk inst h_inst).2.1
    · rw [FormalAir.ledgerPushes_of_not_mem _ hk publics, pushesOn_eq_nil (unused k hk inst)]
  have epull : (pullsOn bus (w.interactions publics)).Perm
      (w.pulled publics bus fun k => (fs.formal k).ledgerPulls bus publics) := by
    rw [System.Witness.interactions, pullsOn_append, System.Witness.airInteractions,
      pullsOn_flatMap, System.Witness.pulled]
    refine List.Perm.append_left _ (List.Perm.flatMap_left _ fun k _ => ?_)
    rw [pullsOn_flatMap]
    refine List.Perm.flatMap_left _ fun inst h_inst => ?_
    by_cases hk : bus ∈ (fs.formal k).countedBuses
    · exact (ledger k hk inst h_inst).2.2
    · rw [FormalAir.ledgerPulls_of_not_mem _ hk publics, pullsOn_eq_nil (unused k hk inst)]
  -- balance, read as counts
  refine ⟨epush.symm.trans ((pushesOn_perm_pullsOn (balanced bus) unit).trans epull), ?_⟩
  rw [← epull.length_eq]
  exact length_pullsOn_lt (balanced bus)

/-- An ordered system of sound AIRs is sound.

The proof has three phases. 1] First, the guarantees of the grounded buses hold: the pushes there
come from the global terms or from AIRs that rely on nothing. 2] Then, by induction over the AIRs in
order, every instance meets its requirements and its spec. A guarantee an AIR relies on follows,
by balance, from the requirements of the pushes of the same message, which come from the global
terms, from earlier AIRs, or from AIRs that meet them by their constraints alone, helped by the
grounded buses for the messages they leave out. 3] Finally every requirement holds, so by balance
every guarantee holds, also on the buses no AIR relied on. On the counted buses, balance gives
the rest (`matched`). -/
theorem soundness (fs : FormalSystem F) (ordered : fs.Ordered) :
    fs.system.Soundness fs.channels (fun k => (fs.formal k).Spec) fs.countedBuses
      (fun k => (fs.formal k).ledgerPushes) (fun k => (fs.formal k).ledgerPulls) := by
  intro publics w ⟨constraints, balanced⟩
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
  -- an AIR that relies on nothing meets its requirements by its constraints alone
  have unguarded : ∀ k, (fs.formal k).guaranteeBuses = [] → ∀ inst ∈ w.instances k,
      fs.system.airs[k].Requirements fs.channels publics inst := by
    intro k hk inst h_inst
    have sound := (fs.formal k).soundness
    rw [formal_air] at sound
    refine (sound publics inst (constraints k inst h_inst) fun x _ h => ?_).1
    rw [hk] at h
    exact absurd h List.not_mem_nil
  -- phase 0: the guarantees of a grounded bus hold, as every push there comes from the global
  -- terms, from an AIR that relies on nothing or from one that meets them by its constraints alone
  have grounded : ∀ x ∈ w.interactions publics, fs.Grounded x.busId →
      x.Guarantees (fs.channels x.busId) publics := by
    intro x hx h_ground
    apply guarantees_of_pushes x hx
    intro y hy hy_bus _ _ _
    rw [← hy_bus]
    rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k', inst', h_inst', hy'⟩
    · exact global y hy'
    by_cases h_req : y.busId ∈ (fs.formal k').requirementBuses
    · exact unguarded k' (h_ground k' (hy_bus ▸ h_req)) inst' h_inst' y hy'
    · exact (fs.formal k').requirementBuses_complete publics inst' (by
        rw [formal_air]; exact constraints k' inst' h_inst') y (by rwa [formal_air]) h_req
  -- phase 1: every instance of the AIR at position `k` meets its requirements and its spec,
  -- by strong induction on `k`
  have key : ∀ n (k : Fin fs.system.airs.length), k.val = n → ∀ inst ∈ w.instances k,
      fs.system.airs[k].Requirements fs.channels publics inst ∧
        (fs.formal k).Spec publics inst := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k hk
    have sound := (fs.formal k).soundness
    rw [formal_air] at sound
    -- the requirements of an interaction with a message AIR `k` relies on: it comes from the
    -- global terms, from an earlier AIR or from an AIR that meets them without that message's
    -- guarantees
    have reqs : ∀ y ∈ w.interactions publics, y.busId ∈ (fs.formal k).guaranteeBuses →
        (fs.formal k).guaranteeMsgs y.busId y.msg →
        y.Requirements (fs.channels y.busId) publics := by
      intro y hy h_relied h_msg
      rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k', inst', h_inst', hy'⟩
      · exact global y hy'
      have hc : (fs.formal k').air.ConstraintsHold publics inst' := by
        rw [formal_air]; exact constraints k' inst' h_inst'
      have hy'' : y ∈ (fs.formal k').air.interactions publics inst' := by rwa [formal_air]
      by_cases h_req : y.busId ∈ (fs.formal k').requirementBuses
      · by_cases h_req_msg : (fs.formal k').requirementMsgs y.busId y.msg
        · -- an AIR that may add requirements to this message comes earlier
          exact (ih k'.val (hk ▸ ordered.order k k' y.busId h_relied h_req y.msg h_msg h_req_msg)
            k' rfl inst' h_inst').1 y hy'
        · -- an AIR that leaves the message out meets them with its grounded guarantees
          refine (fs.formal k').requirementMsgs_complete publics inst' hc
            (fun x hx h_bus _ => ?_) y hy'' h_req h_req_msg
          rw [formal_air] at hx
          exact grounded x (System.Witness.mem_interactions.2 (.inr ⟨k', inst', h_inst', hx⟩))
            (ordered.grounded k' x.busId h_bus)
      · -- any other AIR meets them by its constraints alone
        exact (fs.formal k').requirementBuses_complete publics inst' hc y hy'' h_req
    intro inst h_inst
    refine sound publics inst (constraints k inst h_inst) ?_
    intro x hx h_relied h_msg
    apply guarantees_of_pushes x (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩))
    intro y hy hy_bus hy_msg _ _
    rw [← hy_bus]
    exact reqs y hy (by rw [hy_bus]; exact h_relied) (by rw [hy_bus, hy_msg]; exact h_msg)
  -- phase 2: every requirement holds, so every guarantee does
  -- every instance gets its guarantees on its grounded buses
  have hground : ∀ k, ∀ inst ∈ w.instances k,
      (fs.formal k).air.Guarantees fs.channels (fs.formal k).groundBuses publics inst := by
    intro k inst h_inst x hx h_bus _
    rw [formal_air] at hx
    exact grounded x (System.Witness.mem_interactions.2 (.inr ⟨k, inst, h_inst, hx⟩))
      (ordered.grounded k x.busId h_bus)
  refine ⟨fun x hx => ?_, fun k inst h_inst => (key _ k rfl inst h_inst).2,
    fun bus h_bus => fs.matched publics w constraints balanced hground h_bus⟩
  apply guarantees_of_pushes x hx
  intro y hy hy_bus _ _ _
  rw [← hy_bus]
  rcases System.Witness.mem_interactions.1 hy with hy' | ⟨k, inst, h_inst, hy'⟩
  · exact global y hy'
  · exact (key _ k rfl inst h_inst).1 y hy'

end FormalSystem

end PilLean
