import PilLean.Semantics.Air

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

/-- The interactions of the instance on `buses` may assume their channel's guarantees. -/
def Guarantees (channels : Channels F) (air : Air) (buses : List ℕ) (inst : Instance F) : Prop :=
  ∀ x ∈ air.interactions inst, x.busId ∈ buses → x.Guarantees (channels x.busId)

/-- Every interaction of the instance meets its channel's requirements. -/
def Requirements (channels : Channels F) (air : Air) (inst : Instance F) : Prop :=
  ∀ x ∈ air.interactions inst, x.Requirements (channels x.busId)

/-- An AIR is sound with respect to `channels` and `Spec`, relying on the guarantees of
`guaranteeBuses`, when every instance whose constraints hold, and whose guarantees on those
buses hold, meets its requirements and its spec. -/
def Soundness (channels : Channels F) (air : Air) (guaranteeBuses : List ℕ)
    (Spec : Instance F → Prop) : Prop :=
  ∀ inst : Instance F,
    air.ConstraintsHold inst →
    air.Guarantees channels guaranteeBuses inst →
    air.Requirements channels inst ∧ Spec inst

/-- The guarantee of a row term on row `i`, on a bus the AIR relies on. -/
theorem guarantees_of_rowTerm {channels : Channels F} {air : Air} {buses : List ℕ}
    {inst : Instance F} (h : air.Guarantees channels buses inst) {t : BusTerm}
    (ht : t ∈ air.rowTerms) (hbus : t.busId ∈ buses) {i : ℕ} (hi : i < air.N) :
    (t.eval (air.env inst) i).Guarantees (channels t.busId) :=
  h _ (air.mem_interactions_of_row inst hi (List.mem_map.2 ⟨t, ht, rfl⟩)) hbus

/-- Every interaction comes from one of the AIR's bus terms. -/
theorem exists_busTerm_of_mem_interactions {air : Air} {inst : Instance F} {x : Interaction F}
    (hx : x ∈ air.interactions inst) :
    ∃ t ∈ air.busTerms, x.busId = t.busId ∧ x.assumeGuarantees = decide (t.kind = .assumes) := by
  simp only [interactions, rowInteractions, instanceInteractions, rowTerms, instanceTerms,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨_, _, t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, _⟩, rfl⟩ <;> exact ⟨t, ht, rfl, rfl⟩

theorem bus_mem_buses {air : Air} {inst : Instance F} {x : Interaction F}
    (hx : x ∈ air.interactions inst) : x.busId ∈ air.buses := by
  obtain ⟨t, ht, hbus, _⟩ := exists_busTerm_of_mem_interactions hx
  exact List.mem_map.2 ⟨t, ht, hbus.symm⟩

/-- An interaction that assumes its guarantees is on one of the AIR's assumed buses. -/
theorem bus_mem_assumedBuses {air : Air} {inst : Instance F} {x : Interaction F}
    (hx : x ∈ air.interactions inst) (h : x.assumeGuarantees) : x.busId ∈ air.assumedBuses := by
  obtain ⟨t, ht, hbus, hkind⟩ := exists_busTerm_of_mem_interactions hx
  rw [hkind, decide_eq_true_eq] at h
  exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, decide_eq_true h⟩, hbus.symm⟩

/-- Soundness from a proof for each row and one for the once-per-instance terms. Both may use
the constraints and guarantees of the whole instance. -/
theorem soundness_of_rows (channels : Channels F) (air : Air) (guaranteeBuses : List ℕ)
    (Spec : Instance F → Prop)
    (rows : ∀ inst : Instance F, air.ConstraintsHold inst →
      air.Guarantees channels guaranteeBuses inst →
      ∀ i < air.N, ∀ x ∈ air.rowInteractions inst i, x.Requirements (channels x.busId))
    (inst_terms : ∀ inst : Instance F, air.ConstraintsHold inst →
      air.Guarantees channels guaranteeBuses inst →
      ∀ x ∈ air.instanceInteractions inst, x.Requirements (channels x.busId))
    (spec : ∀ inst : Instance F, air.ConstraintsHold inst →
      air.Guarantees channels guaranteeBuses inst → Spec inst) :
    air.Soundness channels guaranteeBuses Spec := by
  intro inst h_constraints h_guarantees
  refine ⟨?_, spec inst h_constraints h_guarantees⟩
  intro x hx
  simp only [interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, hx⟩ | hx
  · exact rows inst h_constraints h_guarantees i hi x hx
  · exact inst_terms inst h_constraints h_guarantees x hx

end Air

/-- An AIR with its soundness proof. -/
structure FormalAir (F : Type) [CommRing F] (channels : Channels F) where
  /-- The AIR being formalized. -/
  air : Air
  /-- What the AIR establishes about its instances beyond its bus requirements -/
  Spec : Instance F → Prop := fun _ => True
  /-- The buses whose guarantees the soundness proof relies on. -/
  guaranteeBuses : List ℕ := air.assumedBuses
  /-- The soundness proof of the AIR with respect to the given channels and spec. -/
  soundness : air.Soundness channels guaranteeBuses Spec
  /-- The buses on which the AIR may add requirements. -/
  requirementBuses : List ℕ := air.buses
  /-- On every other bus, the AIR's interactions meet their requirements by its constraints
  alone. -/
  requirementBuses_complete : ∀ inst : Instance F, air.ConstraintsHold inst →
      ∀ x ∈ air.interactions inst, x.busId ∉ requirementBuses → x.Requirements (channels x.busId) := by
    intro _ _ x hx h
    exact absurd (Air.bus_mem_buses hx) h

end PilLean
