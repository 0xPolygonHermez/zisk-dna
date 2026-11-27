import PilLean.Semantics.Air
import PilLean.Security.Channel

/-!
# Soundness of One AIR

What it means for one AIR to be secure on its own.

The buses carry the meaning: a proof assigns a channel to every fact (`Channels`), and every
AIR of a system is checked against the same assignment. Facts on the buses are proved from
smaller facts: the system ranks every message (`Rank`), and an AIR is *sound* when, on every
instance whose constraints hold, each of its pushes meets its requirement as soon as the AIR's
pulls of strictly lower rank get their guarantees, and its `Spec` holds once all its guarantees
do.

The statement is about a whole instance, not a row: constraints with row offsets read
neighbouring rows, and air values and once-per-instance terms belong to the instance.
`Air.soundness_of_rows` recovers the row-by-row proof for AIRs whose argument is local.
-/

namespace PilLean

variable {F : Type} [CommRing F]

/-- The meaning a proof gives to every bus, by opid. -/
abbrev Channels (F : Type) := ℕ → RawChannel F

/-- A rank on messages: the level of a message on a bus. A push may only be justified by the
guarantees of messages of strictly lower rank. -/
abbrev Rank (F : Type) := ℕ → Array F → ℕ

namespace Air

/-- The interactions of the instance that `sel` selects get their channel's guarantees. -/
def Guarantees (channels : Channels F) (air : Air) (publics : ℕ → F) (inst : Instance F)
    (sel : Interaction F → Prop := fun _ => True) : Prop :=
  ∀ x ∈ air.interactions publics inst, sel x → x.Guarantees (channels x.busId) publics

/-- Every interaction of the instance meets its channel's requirements. -/
def Requirements (channels : Channels F) (air : Air) (publics : ℕ → F) (inst : Instance F) :
    Prop :=
  ∀ x ∈ air.interactions publics inst, x.Requirements (channels x.busId) publics

/-- An AIR is sound with respect to `channels`, the rank `rank`, `Spec` and `commitment` when, on
every instance whose constraints hold and whose cached columns open the commitment:

* Each interaction meets its requirement once the instance's interactions of strictly lower rank
  get their guarantees.
* The spec holds once all of the instance's guarantees do. -/
def Soundness (channels : Channels F) (air : Air) (rank : Rank F)
    (Spec : (ℕ → F) → Instance F → Prop) (commitment : Commitment := fun _ _ => 0) : Prop :=
  ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
    air.Opens commitment inst →
    (∀ x ∈ air.interactions publics inst,
      air.Guarantees channels publics inst (fun y => rank y.busId y.msg < rank x.busId x.msg) →
      x.Requirements (channels x.busId) publics) ∧
    (air.Guarantees channels publics inst → Spec publics inst)

/-! ## Proving Soundness Row by Row -/

/-- Fewer guarantees: those of the interactions a narrower selector selects. -/
lemma Guarantees.mono {channels : Channels F} {air : Air} {publics : ℕ → F} {inst : Instance F}
    {sel sel' : Interaction F → Prop} (h : air.Guarantees channels publics inst sel)
    (h_sub : ∀ x, sel' x → sel x) :
    air.Guarantees channels publics inst sel' :=
  fun x hx hsel => h x hx (h_sub x hsel)

/-- The guarantee of a row term on row `i`, if the selector selects its interaction. -/
lemma guarantees_of_rowTerm {channels : Channels F} {air : Air} {publics : ℕ → F}
    {inst : Instance F} {sel : Interaction F → Prop} (h : air.Guarantees channels publics inst sel)
    {t : BusTerm} (ht : t ∈ air.rowTerms) {i : ℕ} (hi : i < air.N)
    (hsel : sel (t.eval (air.env publics inst) i)) :
    (t.eval (air.env publics inst) i).Guarantees (channels t.busId) publics :=
  h _ (air.mem_interactions_of_row inst hi (List.mem_map.2 ⟨t, ht, rfl⟩)) hsel

/-- The guarantee of an instance term, if the selector selects its interaction. -/
lemma guarantees_of_instanceTerm {channels : Channels F} {air : Air} {publics : ℕ → F}
    {inst : Instance F} {sel : Interaction F → Prop} (h : air.Guarantees channels publics inst sel)
    {t : BusTerm} (ht : t ∈ air.instanceTerms) (hsel : sel (t.eval (air.env publics inst) 0)) :
    (t.eval (air.env publics inst) 0).Guarantees (channels t.busId) publics :=
  h _ (air.mem_interactions_of_instance inst (List.mem_map.2 ⟨t, ht, rfl⟩)) hsel

/-- Every interaction comes from one of the AIR's bus terms. -/
lemma exists_busTerm_of_mem_interactions {air : Air} {publics : ℕ → F} {inst : Instance F}
    {x : Interaction F}
    (hx : x ∈ air.interactions publics inst) :
    ∃ t ∈ air.busTerms, x.busId = t.busId := by
  simp only [interactions, rowInteractions, instanceInteractions, rowTerms, instanceTerms,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨_, _, t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, _⟩, rfl⟩ <;> exact ⟨t, ht, rfl⟩

/-- Every interaction of an instance is on one of the AIR's buses. -/
lemma bus_mem_buses {air : Air} {publics : ℕ → F} {inst : Instance F} {x : Interaction F}
    (hx : x ∈ air.interactions publics inst) : x.busId ∈ air.buses := by
  obtain ⟨t, ht, hbus⟩ := exists_busTerm_of_mem_interactions hx
  exact List.mem_map.2 ⟨t, ht, hbus.symm⟩

/-- An AIR adds nothing to a bus it does not use. -/
lemma countP_interactions_eq_zero {air : Air} {publics : ℕ → F} {inst : Instance F} {bus : ℕ}
    (hbus : bus ∉ air.buses) {q : Interaction F → Bool} (hq : ∀ x, q x = true → x.busId = bus) :
    (air.interactions publics inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  exact hbus (hq x hqx ▸ bus_mem_buses hx)

/-- Every interaction is one of the AIR's bus terms, evaluated on a row: a row-scope term on some
row of the trace, or an instance-scope term, evaluated once. -/
lemma mem_interactions_terms {air : Air} {publics : ℕ → F} {inst : Instance F} {x : Interaction F}
    (hx : x ∈ air.interactions publics inst) :
    ∃ t ∈ air.busTerms, (t.scope = .row ∧ ∃ r < air.N, x = t.eval (air.env publics inst) r) ∨
      (t.scope = .instance ∧ x = t.eval (air.env publics inst) 0) := by
  simp only [interactions, rowInteractions, instanceInteractions, rowTerms, instanceTerms,
    List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hx
  rcases hx with ⟨r, hr, t, ⟨ht, hs⟩, rfl⟩ | ⟨t, ⟨ht, hs⟩, rfl⟩
  · exact ⟨t, ht, .inl ⟨hs, r, hr, rfl⟩⟩
  · exact ⟨t, ht, .inr ⟨hs, rfl⟩⟩

/-- The requirements of an AIR's interactions, term by term: it is enough that each bus term
meets its requirement, by the constraints alone, on every row of the trace (a row-scope term) or
once (an instance-scope term, on row 0). -/
lemma requirements_of_terms {channels : Channels F} {air : Air}
    (h : ∀ t ∈ air.busTerms, ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst →
      ∀ r, (t.scope = .row → r < air.N) →
        (t.eval (air.env publics inst) r).Requirements (channels t.busId) publics) :
    ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      air.Requirements channels publics inst := by
  intro publics inst hc x hx
  obtain ⟨t, ht, ⟨-, r, hr, rfl⟩ | ⟨hs, rfl⟩⟩ := mem_interactions_terms hx
  · exact h t ht publics inst hc r fun _ => hr
  · exact h t ht publics inst hc 0 fun h' => absurd (h'.symm.trans hs) (by decide)

/-- Soundness from a proof for each row and one for the once-per-instance terms.

`Air.Soundness` asks, for every instance whose constraints hold, that each interaction meets its
requirement given the guarantees of lower rank, and that the spec holds given all guarantees. The
interactions of an instance are those of its row-scope terms on each row, followed by those of its
instance-scope terms, so this theorem splits the goal into three:

* `rows`: on each row `i`, the interactions of that row meet their requirements.
* `inst_terms`: the once-per-instance interactions meet their requirements.
* `spec`: the spec holds.

Each of the three may use the constraints of the whole instance, and the guarantees it is given,
not only those of its own row. -/
theorem soundness_of_rows (channels : Channels F) (air : Air) (rank : Rank F)
    (Spec : (ℕ → F) → Instance F → Prop) {commitment : Commitment}
    (rows : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      ∀ i < air.N, ∀ x ∈ air.rowInteractions publics inst i,
        air.Guarantees channels publics inst (fun y => rank y.busId y.msg < rank x.busId x.msg) →
        x.Requirements (channels x.busId) publics)
    (inst_terms : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      ∀ x ∈ air.instanceInteractions publics inst,
        air.Guarantees channels publics inst (fun y => rank y.busId y.msg < rank x.busId x.msg) →
        x.Requirements (channels x.busId) publics)
    (spec : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      air.Guarantees channels publics inst → Spec publics inst) :
    air.Soundness channels rank Spec commitment := by
  intro publics inst h_constraints _
  refine ⟨?_, spec publics inst h_constraints⟩
  -- each interaction comes from a row or from the once-per-instance terms
  intro x hx
  simp only [interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, hx⟩ | hx
  · exact rows publics inst h_constraints i hi x hx
  · exact inst_terms publics inst h_constraints x hx

end Air

/-- An AIR without cached columns sound for one commitment is sound for every commitment: its
instances open them all. -/
theorem Air.soundness_of_cached_nil {channels : Channels F} {air : Air} {rank : Rank F}
    {Spec : (ℕ → F) → Instance F → Prop} {commitment commitment' : Commitment}
    (h : air.cached = []) (hs : air.Soundness channels rank Spec commitment) :
    air.Soundness channels rank Spec commitment' :=
  fun publics inst hc _ => hs publics inst hc (Air.opens_of_nil h _ _)

/-! ## Formal AIRs -/

/-- What an AIR declares on its counted buses, the buses whose meaning comes from counting their
messages rather than from a predicate (`Channel.counted`): on each, what its instances push and
pull, and the proof that they do. -/
structure Ledger (F : Type) [CommRing F] [DecidableEq F] (channels : Channels F) (air : Air)
    (commitment : Commitment := fun _ _ => 0) where
  /-- The counted buses. -/
  buses : List ℕ := []
  /-- The messages an instance pushes on each counted bus. -/
  pushes : ℕ → (ℕ → F) → Instance F → List (Array F) := fun _ _ _ => []
  /-- The messages an instance pulls from each counted bus. -/
  pulls : ℕ → (ℕ → F) → Instance F → List (Array F) := fun _ _ _ => []
  /-- On each counted bus, an instance whose constraints and guarantees hold, and that opens the
  commitment, has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what `pushes`
  and `pulls` say, up to order. -/
  holds : ∀ bus ∈ buses, ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst → air.Opens commitment inst →
      air.Guarantees channels publics inst →
      UnitMultsOn bus (air.interactions publics inst) ∧
      (pushesOn bus (air.interactions publics inst)).Perm (pushes bus publics inst) ∧
      (pullsOn bus (air.interactions publics inst)).Perm (pulls bus publics inst) := by
    intros; simp_all

/-- An AIR with its soundness proof.

The rank belongs to the system, which must order every message the same way for every AIR; an AIR
only says what it needs of it (`ranks`): which messages must be below which, for the guarantees
its pushes use. -/
structure FormalAir (F : Type) [CommRing F] [DecidableEq F] (channels : Channels F)
    (commitment : Commitment := fun _ _ => 0) where
  /-- The AIR being formalized. -/
  air : Air
  /-- What the AIR establishes about its instances beyond its bus requirements. -/
  Spec : (ℕ → F) → Instance F → Prop := fun _ _ => True
  /-- What the AIR needs of the system's rank. -/
  ranks : Rank F → Prop := fun _ => True
  /-- The soundness proof of the AIR for every appropriate rank. -/
  soundness : ∀ rank, ranks rank → air.Soundness channels rank Spec commitment
  /-- What it pushes and pulls on its counted buses. -/
  ledger : Ledger F channels air commitment := {}

namespace FormalAir

variable [DecidableEq F] {channels : Channels F} {commitment : Commitment}

/-- What an instance pushes on a bus, by the AIR's ledger. -/
def ledgerPushes (a : FormalAir F channels commitment) (bus : ℕ) (publics : ℕ → F) (inst : Instance F) :
    List (Array F) :=
  if bus ∈ a.ledger.buses then a.ledger.pushes bus publics inst else []

/-- What an instance pulls from a bus, by the AIR's ledger. -/
def ledgerPulls (a : FormalAir F channels commitment) (bus : ℕ) (publics : ℕ → F) (inst : Instance F) :
    List (Array F) :=
  if bus ∈ a.ledger.buses then a.ledger.pulls bus publics inst else []

/-- An AIR pushes nothing, by its ledger, on a bus it does not count. -/
lemma ledgerPushes_of_not_mem (a : FormalAir F channels commitment) {bus : ℕ} (h : bus ∉ a.ledger.buses)
    (publics : ℕ → F) (inst : Instance F) : a.ledgerPushes bus publics inst = [] := by
  simp [ledgerPushes, h]

/-- An AIR pulls nothing, by its ledger, from a bus it does not count. -/
lemma ledgerPulls_of_not_mem (a : FormalAir F channels commitment) {bus : ℕ} (h : bus ∉ a.ledger.buses)
    (publics : ℕ → F) (inst : Instance F) : a.ledgerPulls bus publics inst = [] := by
  simp [ledgerPulls, h]

end FormalAir

end PilLean
