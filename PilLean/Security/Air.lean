import PilLean.Semantics.Air
import PilLean.Security.Channel

/-!
# Soundness of one AIR

What it means for one AIR to be secure on its own.

The buses carry the meaning: a proof assigns a channel to every opid (`Channels`), and every
AIR of a system is checked against the same assignment. An AIR is *sound* when, on every
instance whose constraints hold, the guarantees of the interactions it relies on (its
`assumes` terms) imply the requirements of the interactions it adds (its `proves` terms),
together with whatever else its `Spec` states.

The statement is about a whole instance, not a row: constraints with row offsets read
neighbouring rows, and air values and once-per-instance terms belong to the instance.
`Air.soundness_of_rows` recovers the row-by-row proof for AIRs whose argument is local.
-/

namespace PilLean

variable {F : Type} [CommRing F]

/-- The meaning a proof gives to every bus, by opid. -/
abbrev Channels (F : Type) := ℕ → RawChannel F

namespace Air

/-- The interactions of the instance on `buses` whose messages `msgs` accepts may assume their
channel's guarantees. -/
def Guarantees (channels : Channels F) (air : Air) (buses : List ℕ) (publics : ℕ → F)
    (inst : Instance F) (msgs : ℕ → Array F → Prop := fun _ _ => True) : Prop :=
  ∀ x ∈ air.interactions publics inst, x.busId ∈ buses → msgs x.busId x.msg →
    x.Guarantees (channels x.busId) publics

/-- Every interaction of the instance meets its channel's requirements. -/
def Requirements (channels : Channels F) (air : Air) (publics : ℕ → F) (inst : Instance F) :
    Prop :=
  ∀ x ∈ air.interactions publics inst, x.Requirements (channels x.busId) publics

/-- An AIR is sound with respect to `channels` and `Spec`, relying on the guarantees of
`guaranteeBuses` for the messages `guaranteeMsgs` accepts, when every instance whose
constraints hold, and whose guarantees there hold, meets its requirements and its spec, whatever the
public inputs. -/
def Soundness (channels : Channels F) (air : Air) (guaranteeBuses : List ℕ)
    (Spec : (ℕ → F) → Instance F → Prop) (guaranteeMsgs : ℕ → Array F → Prop := fun _ _ => True) :
    Prop :=
  ∀ (publics : ℕ → F) (inst : Instance F),
    air.ConstraintsHold publics inst →
    air.Guarantees channels guaranteeBuses publics inst guaranteeMsgs →
    air.Requirements channels publics inst ∧ Spec publics inst

/-! ## Proving soundness row by row -/

/-- Relying on fewer buses. -/
lemma Guarantees.mono {channels : Channels F} {air : Air} {buses buses' : List ℕ}
    {publics : ℕ → F} {inst : Instance F} {msgs : ℕ → Array F → Prop}
    (h : air.Guarantees channels buses publics inst msgs)
    (h_sub : ∀ b ∈ buses', b ∈ buses) :
    air.Guarantees channels buses' publics inst msgs :=
  fun x hx hbus => h x hx (h_sub _ hbus)

/-- The guarantee of a row term on row `i`, on a bus the AIR relies on, for a message it relies
on there. -/
lemma guarantees_of_rowTerm_msg {channels : Channels F} {air : Air} {buses : List ℕ}
    {publics : ℕ → F} {inst : Instance F} {msgs : ℕ → Array F → Prop}
    (h : air.Guarantees channels buses publics inst msgs)
    {t : BusTerm} (ht : t ∈ air.rowTerms) (hbus : t.busId ∈ buses) {i : ℕ} (hi : i < air.N)
    (hmsg : msgs t.busId (t.eval (air.env publics inst) i).msg) :
    (t.eval (air.env publics inst) i).Guarantees (channels t.busId) publics :=
  h _ (air.mem_interactions_of_row inst hi (List.mem_map.2 ⟨t, ht, rfl⟩)) hbus hmsg

/-- The guarantee of a row term on row `i`, on a bus the AIR relies on. -/
lemma guarantees_of_rowTerm {channels : Channels F} {air : Air} {buses : List ℕ}
    {publics : ℕ → F} {inst : Instance F} (h : air.Guarantees channels buses publics inst)
    {t : BusTerm}
    (ht : t ∈ air.rowTerms) (hbus : t.busId ∈ buses) {i : ℕ} (hi : i < air.N) :
    (t.eval (air.env publics inst) i).Guarantees (channels t.busId) publics :=
  guarantees_of_rowTerm_msg h ht hbus hi trivial

/-- The guarantee of an instance term, on a bus the AIR relies on. -/
lemma guarantees_of_instanceTerm {channels : Channels F} {air : Air} {buses : List ℕ}
    {publics : ℕ → F} {inst : Instance F} (h : air.Guarantees channels buses publics inst)
    {t : BusTerm}
    (ht : t ∈ air.instanceTerms) (hbus : t.busId ∈ buses) :
    (t.eval (air.env publics inst) 0).Guarantees (channels t.busId) publics :=
  h _ (air.mem_interactions_of_instance inst (List.mem_map.2 ⟨t, ht, rfl⟩)) hbus trivial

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

/-- The requirements of an AIR's interactions on the buses outside `Q`, term by term: it is
enough that each bus term outside `Q` meets its requirement, by the constraints alone, on every
row of the trace (a row-scope term) or once (an instance-scope term, on row 0). -/
lemma requirements_of_terms {channels : Channels F} {air : Air} {Q : List ℕ}
    (h : ∀ t ∈ air.busTerms, t.busId ∉ Q → ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst →
      ∀ r, (t.scope = .row → r < air.N) →
        (t.eval (air.env publics inst) r).Requirements (channels t.busId) publics) :
    ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      ∀ x ∈ air.interactions publics inst, x.busId ∉ Q →
        x.Requirements (channels x.busId) publics := by
  intro publics inst hc x hx hQ
  obtain ⟨t, ht, ⟨-, r, hr, rfl⟩ | ⟨hs, rfl⟩⟩ := mem_interactions_terms hx
  · exact h t ht hQ publics inst hc r fun _ => hr
  · exact h t ht hQ publics inst hc 0 fun h' => absurd (h'.symm.trans hs) (by decide)

/-- Soundness from a proof for each row and one for the once-per-instance terms.

`Air.Soundness` asks, for every instance whose constraints and guarantees hold, that every
interaction of the instance meets its requirement and that the spec holds. The interactions
of an instance are those of its row-scope terms on each row, followed by those of its
instance-scope terms, so this theorem splits the goal into three:

* `rows`: on each row `i`, the interactions of that row meet their requirements;
* `inst_terms`: the once-per-instance interactions meet their requirements;
* `spec`: the spec holds.

Each of the three may use the constraints and guarantees of the whole instance, not only of
its own row. -/
theorem soundness_of_rows (channels : Channels F) (air : Air) (guaranteeBuses : List ℕ)
    (Spec : (ℕ → F) → Instance F → Prop) {guaranteeMsgs : ℕ → Array F → Prop}
    (rows : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      air.Guarantees channels guaranteeBuses publics inst guaranteeMsgs →
      ∀ i < air.N, ∀ x ∈ air.rowInteractions publics inst i,
        x.Requirements (channels x.busId) publics)
    (inst_terms : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      air.Guarantees channels guaranteeBuses publics inst guaranteeMsgs →
      ∀ x ∈ air.instanceInteractions publics inst, x.Requirements (channels x.busId) publics)
    (spec : ∀ (publics : ℕ → F) (inst : Instance F), air.ConstraintsHold publics inst →
      air.Guarantees channels guaranteeBuses publics inst guaranteeMsgs → Spec publics inst) :
    air.Soundness channels guaranteeBuses Spec guaranteeMsgs := by
  -- take an instance whose constraints and guarantees hold; the spec is given directly
  intro publics inst h_constraints h_guarantees
  refine ⟨?_, spec publics inst h_constraints h_guarantees⟩
  -- each of its interactions comes from a row or from the once-per-instance terms
  intro x hx
  simp only [interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, hx⟩ | hx
  · exact rows publics inst h_constraints h_guarantees i hi x hx
  · exact inst_terms publics inst h_constraints h_guarantees x hx

end Air

/-! ## Formal AIRs -/

/-- An AIR with its soundness proof, and what its instances push and pull on its counted buses. -/
structure FormalAir (F : Type) [CommRing F] [DecidableEq F] (channels : Channels F) where
  /-- The AIR being formalized. -/
  air : Air
  /-- What the AIR establishes about its instances beyond its bus requirements. -/
  Spec : (ℕ → F) → Instance F → Prop := fun _ _ => True
  /-- The buses whose guarantees the soundness proof relies on. -/
  guaranteeBuses : List ℕ := air.assumedBuses
  /-- On the buses of `guaranteeBuses`, the messages whose guarantees the proof relies on: every
  message, unless the AIR narrows it, for instance to some op codes of a shared bus. -/
  guaranteeMsgs : ℕ → Array F → Prop := fun _ _ => True
  /-- The soundness proof of the AIR with respect to the given channels and spec. -/
  soundness : air.Soundness channels guaranteeBuses Spec guaranteeMsgs
  /-- The buses on which the AIR's requirements may depend on its guarantees. -/
  requirementBuses : List ℕ := air.buses
  /-- On every other bus, the AIR's interactions meet their requirements by its constraints
  alone. -/
  requirementBuses_complete : ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst →
      ∀ x ∈ air.interactions publics inst, x.busId ∉ requirementBuses →
        x.Requirements (channels x.busId) publics := by
    intro _ _ _ x hx h
    exact absurd (Air.bus_mem_buses hx) h
  /-- On the buses of `requirementBuses`, the messages whose requirements may depend on its
  guarantees: every message, unless the AIR narrows it. -/
  requirementMsgs : ℕ → Array F → Prop := fun _ _ => True
  /-- The buses whose guarantees `requirementMsgs_complete` and `ledger` may use. The system must
  ground them (`FormalSystem.Grounded`), so that their guarantees need no ordering argument. -/
  groundBuses : List ℕ := []
  /-- On the buses of `requirementBuses`, the interactions whose messages `requirementMsgs`
  rejects meet their requirements by the AIR's constraints and its guarantees on `groundBuses`.
  This is how an AIR narrows its requirements to some messages when only a lookup into a table
  rules the others out. -/
  requirementMsgs_complete : ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst → air.Guarantees channels groundBuses publics inst →
      ∀ x ∈ air.interactions publics inst, x.busId ∈ requirementBuses →
        ¬ requirementMsgs x.busId x.msg →
        x.Requirements (channels x.busId) publics := by
    intro _ _ _ _ _ _ _ h
    exact absurd trivial h
  /-- The counted buses the AIR uses: buses whose meaning comes from counting their messages, not
  from a predicate. On each, the AIR declares what its instances push and pull. -/
  countedBuses : List ℕ := []
  /-- The messages an instance pushes on each of the AIR's counted buses. -/
  pushes : ℕ → (ℕ → F) → Instance F → List (Array F) := fun _ _ _ => []
  /-- The messages an instance pulls from each of the AIR's counted buses. -/
  pulls : ℕ → (ℕ → F) → Instance F → List (Array F) := fun _ _ _ => []
  /-- On each of its counted buses, an instance whose constraints hold, and whose guarantees on its
  grounded buses `groundBuses` hold, has multiplicities `0`, `1` and `-1` only, and pushes and pulls
  there what the AIR declares, up to order. The grounded buses are those of tables: an AIR may need
  a table to know its multiplicities, as MemAlign needs its ROM. -/
  ledger : ∀ bus ∈ countedBuses, ∀ (publics : ℕ → F) (inst : Instance F),
      air.ConstraintsHold publics inst → air.Guarantees channels groundBuses publics inst →
      UnitMultsOn bus (air.interactions publics inst) ∧
      (pushesOn bus (air.interactions publics inst)).Perm (pushes bus publics inst) ∧
      (pullsOn bus (air.interactions publics inst)).Perm (pulls bus publics inst) := by
    intros; simp_all

namespace FormalAir

variable [DecidableEq F] {channels : Channels F}

/-- What an instance pushes on a bus, by the AIR's ledger: what the AIR declares there if the bus
is one of its counted buses, and nothing otherwise. -/
def ledgerPushes (a : FormalAir F channels) (bus : ℕ) (publics : ℕ → F) (inst : Instance F) :
    List (Array F) :=
  if bus ∈ a.countedBuses then a.pushes bus publics inst else []

/-- What an instance pulls from a bus, by the AIR's ledger: what the AIR declares there if the
bus is one of its counted buses, and nothing otherwise. -/
def ledgerPulls (a : FormalAir F channels) (bus : ℕ) (publics : ℕ → F) (inst : Instance F) :
    List (Array F) :=
  if bus ∈ a.countedBuses then a.pulls bus publics inst else []

/-- An AIR pushes nothing, by its ledger, on a bus it does not count. -/
lemma ledgerPushes_of_not_mem (a : FormalAir F channels) {bus : ℕ} (h : bus ∉ a.countedBuses)
    (publics : ℕ → F) (inst : Instance F) : a.ledgerPushes bus publics inst = [] := by
  simp [ledgerPushes, h]

/-- An AIR pulls nothing, by its ledger, from a bus it does not count. -/
lemma ledgerPulls_of_not_mem (a : FormalAir F channels) {bus : ℕ} (h : bus ∉ a.countedBuses)
    (publics : ℕ → F) (inst : Instance F) : a.ledgerPulls bus publics inst = [] := by
  simp [ledgerPulls, h]

end FormalAir

end PilLean
