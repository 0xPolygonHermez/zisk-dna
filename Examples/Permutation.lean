import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Permutation

/-!
# A Permutation

A bus whose meaning comes from counting: one AIR's column is a permutation of another's.

```pil
airtemplate Source(const int N = 4) {
    col witness x;
    permutation_proves(PERM_ID, [x]);
}

airtemplate Sink(const int N = 4) {
    col witness y;
    permutation_assumes(PERM_ID, [y]);
}
```

Every row of `Source` pushes `[x]` once, and every row of `Sink` pulls `[y]` once. What this
proves is not a property of any one message: `[5]` is as good as `[7]`. It is that the `y`'s are
the `x`'s, rearranged. No predicate on messages can say that, so the bus has none: it is a
*counted* bus (`Channel.counted`), and both AIRs are trivially sound.

What they declare instead is their *ledger* on the bus: what an instance pushes there and what it
pulls (`sourceFormal`, `sinkFormal`), with multiplicities `0`, `1` and `-1` only. On such a bus,
balance is counting: every message is pushed as many times as it is pulled. So in every accepted
witness, the `x`'s of all the Source instances are, up to order, the `y`'s of all the Sink
instances (`permutation_correct`).
-/

namespace Examples.Permutation

open PilLean

open PilLean.Std

/-- The bus ID of the permutation bus. -/
def PERM_BUS_ID : ℕ := 1

variable {F : Type} [Field F]

/-- The permutation bus: messages `[v]`, with no predicate. -/
def permChannel : Channel F := Channel.counted "perm" 1

/-! ## Source and Sink -/

/-- `permutation_proves(PERM_ID, [x])` -/
def push : BusTerm := permutationProves PERM_BUS_ID [.witness 0 0]

/-- `permutation_assumes(PERM_ID, [y])` -/
def pull : BusTerm := permutationAssumes PERM_BUS_ID [.witness 0 0]

/-- The AIR that pushes its column `x`. -/
def sourceAir : Air where
  name := "Source"
  N := 4
  witness := ["x"]
  busTerms := [push]

/-- The AIR that pulls its column `y`. -/
def sinkAir : Air where
  name := "Sink"
  N := 4
  witness := ["y"]
  busTerms := [pull]

/-- The column of an instance, as messages `[v]`, row by row. -/
def column (inst : Instance F) : List (Array F) :=
  (List.range 4).map fun r => #[inst.witness 0 r]

/-- Source is sound for any rank: its bus is counted, and asks nothing of a push. -/
theorem sourceAir_soundness (channels : Channels F) (rank : Rank F)
    (h : channels PERM_BUS_ID = permChannel.toRaw) :
    sourceAir.Soundness channels rank fun _ _ => True := by
  intro _ _ _ _
  refine ⟨fun x hx _ => ?_, fun _ => trivial⟩
  obtain ⟨t, ht, ⟨-, i, -, rfl⟩ | ⟨-, rfl⟩⟩ := Air.mem_interactions_terms hx <;>
    simp only [sourceAir, List.mem_singleton] at ht <;> subst ht <;>
    exact BusTerm.counted_requirements h

/-- Sink is sound for any rank: it only pulls, from a bus with no predicate. -/
theorem sinkAir_soundness (channels : Channels F) (rank : Rank F)
    (h : channels PERM_BUS_ID = permChannel.toRaw) :
    sinkAir.Soundness channels rank fun _ _ => True := by
  intro _ _ _ _
  refine ⟨fun x hx _ => ?_, fun _ => trivial⟩
  obtain ⟨t, ht, ⟨-, i, -, rfl⟩ | ⟨-, rfl⟩⟩ := Air.mem_interactions_terms hx <;>
    simp only [sinkAir, List.mem_singleton] at ht <;> subst ht <;>
    exact BusTerm.counted_requirements h

/-! ## The Ledgers -/

variable [DecidableEq F]

/-- On the permutation bus, a Source instance pushes its column, once per row, and pulls
nothing. -/
lemma sourceAir_ledger (h2 : (1 : F) ≠ -1) (publics : ℕ → F) (inst : Instance F) :
    UnitMultsOn PERM_BUS_ID (sourceAir.interactions publics inst) ∧
    (pushesOn PERM_BUS_ID (sourceAir.interactions publics inst)).Perm (column inst) ∧
    (pullsOn PERM_BUS_ID (sourceAir.interactions publics inst)).Perm [] := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx _
    simp [Air.interactions, Air.rowInteractions, Air.instanceInteractions, Air.rowTerms,
      Air.instanceTerms, sourceAir, push, BusTerm.eval, BusKind.sign] at hx
    obtain ⟨_, _, rfl⟩ := hx
    simp
  · simp [pushesOn, Air.interactions, Air.rowInteractions, Air.instanceInteractions,
      Air.rowTerms, Air.instanceTerms, sourceAir, push, BusTerm.eval, BusKind.sign, column,
      Air.env, List.range_succ, rowAt]
  · simp [pullsOn, Air.interactions, Air.rowInteractions, Air.instanceInteractions,
      Air.rowTerms, Air.instanceTerms, sourceAir, push, BusTerm.eval, BusKind.sign, h2,
      List.range_succ]

/-- On the permutation bus, a Sink instance pulls its column, once per row, and pushes
nothing. -/
lemma sinkAir_ledger (h2 : (1 : F) ≠ -1) (publics : ℕ → F) (inst : Instance F) :
    UnitMultsOn PERM_BUS_ID (sinkAir.interactions publics inst) ∧
    (pushesOn PERM_BUS_ID (sinkAir.interactions publics inst)).Perm [] ∧
    (pullsOn PERM_BUS_ID (sinkAir.interactions publics inst)).Perm (column inst) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx _
    simp [Air.interactions, Air.rowInteractions, Air.instanceInteractions, Air.rowTerms,
      Air.instanceTerms, sinkAir, pull, BusTerm.eval, BusKind.sign] at hx
    obtain ⟨_, _, rfl⟩ := hx
    simp
  · simp [pushesOn, Air.interactions, Air.rowInteractions, Air.instanceInteractions,
      Air.rowTerms, Air.instanceTerms, sinkAir, pull, BusTerm.eval, BusKind.sign, h2.symm,
      List.range_succ]
  · simp [pullsOn, Air.interactions, Air.rowInteractions, Air.instanceInteractions,
      Air.rowTerms, Air.instanceTerms, sinkAir, pull, BusTerm.eval, BusKind.sign, column,
      Air.env, List.range_succ, rowAt]

/-! ## The System -/

/-- The channels: every bus is the permutation bus. -/
abbrev channels : Channels F := fun _ => permChannel.toRaw

/-- Source, with its ledger: it pushes its column. -/
def sourceFormal (h2 : (1 : F) ≠ -1) : FormalAir F channels where
  air := sourceAir
  soundness rank _ := sourceAir_soundness _ rank rfl
  ledger := {
    buses := [PERM_BUS_ID]
    pushes _ _ := column
    pulls _ _ _ := []
    holds := by
      intro bus hbus publics inst _ _ _
      simp only [List.mem_singleton] at hbus
      subst hbus
      exact sourceAir_ledger h2 publics inst }

/-- Sink, with its ledger: it pulls its column. -/
def sinkFormal (h2 : (1 : F) ≠ -1) : FormalAir F channels where
  air := sinkAir
  soundness rank _ := sinkAir_soundness _ rank rfl
  ledger := {
    buses := [PERM_BUS_ID]
    pushes _ _ _ := []
    pulls _ _ := column
    holds := by
      intro bus hbus publics inst _ _ _
      simp only [List.mem_singleton] at hbus
      subst hbus
      exact sinkAir_ledger h2 publics inst }

/-- The system: Source and Sink, both counting the permutation bus. No AIR needs anything of the
rank. -/
def permutationSystem (h2 : (1 : F) ≠ -1) : FormalSystem F where
  channels := channels
  rank := fun _ _ => 0
  airs := [sourceFormal h2, sinkFormal h2]
  ranked := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> trivial
  arity := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> intro t ht <;>
      simp [sourceFormal, sinkFormal, sourceAir, sinkAir, push, pull] at ht <;>
      subst ht <;> rfl
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  counted := by
    intro a ha bus _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp_all [sourceFormal, sinkFormal]
  globalUnitMults := by
    intro _ _ _ x hx
    simp at hx

/-- In every accepted witness, the `y`'s of all the Sink instances are, up to order, the `x`'s of
all the Source instances. -/
theorem permutation_correct (h2 : (1 : F) ≠ -1) (publics : ℕ → F)
    (w : (permutationSystem h2).system.Witness F)
    (accepts : (permutationSystem h2).system.Accepts publics w) :
    ((w.instances ⟨0, by simp [FormalSystem.system, permutationSystem]⟩).flatMap column).Perm
      ((w.instances ⟨1, by simp [FormalSystem.system, permutationSystem]⟩).flatMap column) := by
  have hlen : (permutationSystem h2).system.airs.length = 2 := rfl
  -- by the ledgers, only Source pushes on the bus, its column, and only Sink pulls, its column
  have pushes : ∀ j (inst : Instance F), ((permutationSystem h2).formal j).ledgerPushes PERM_BUS_ID
      publics inst = if j.val = 0 then column inst else [] := by
    rintro ⟨_ | _ | j, hj⟩ inst
    · simp [FormalSystem.formal, FormalAir.ledgerPushes, permutationSystem, sourceFormal]
    · simp [FormalSystem.formal, FormalAir.ledgerPushes, permutationSystem, sinkFormal]
    · have := hlen ▸ hj; omega
  have pulls : ∀ j (inst : Instance F), ((permutationSystem h2).formal j).ledgerPulls PERM_BUS_ID
      publics inst = if j.val = 1 then column inst else [] := by
    rintro ⟨_ | _ | j, hj⟩ inst
    · simp [FormalSystem.formal, FormalAir.ledgerPulls, permutationSystem, sourceFormal]
    · simp [FormalSystem.formal, FormalAir.ledgerPulls, permutationSystem, sinkFormal]
    · have := hlen ▸ hj; omega
  -- System Soundness, on the permutation bus
  have := (((permutationSystem h2).soundness publics w accepts).2.2 PERM_BUS_ID
    (by simp [FormalSystem.countedBuses, permutationSystem, sourceFormal, sinkFormal])).1
  rw [System.Witness.pushed_eq_single _ _ _ _ ⟨0, by simp [hlen]⟩ fun j hj inst => by
      simp only [pushes, ite_eq_right_iff]; exact fun h => absurd (Fin.ext h) hj,
    System.Witness.pulled_eq_single _ _ _ _ ⟨1, by simp [hlen]⟩ fun j hj inst => by
      simp only [pulls, ite_eq_right_iff]; exact fun h => absurd (Fin.ext h) hj] at this
  have e0 : ((permutationSystem h2).formal ⟨0, by simp [hlen]⟩).ledgerPushes PERM_BUS_ID publics =
      column := funext fun inst => by simp [pushes]
  have e1 : ((permutationSystem h2).formal ⟨1, by simp [hlen]⟩).ledgerPulls PERM_BUS_ID publics =
      column := funext fun inst => by simp [pulls]
  beta_reduce at this
  rw [e0, e1] at this
  -- and there are no global terms
  simpa [System.globalInteractions, FormalSystem.system, permutationSystem] using this

end Examples.Permutation
