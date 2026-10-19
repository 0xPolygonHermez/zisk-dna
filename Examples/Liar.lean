import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# The Liar AIR

Why systems must be ordered: local soundness and balance alone prove nothing.

```
airtemplate Liar(const int N = 1) {
    col witness x, mul;
    lookup_assumes(LIAR_ID, [x]);
    lookup_proves(LIAR_ID, [x], mul);
}

airtemplate Consumer(const int N = 1) {
    col witness y;
    lookup_assumes(LIAR_ID, [y]);
}
```

Every row of the Liar pulls `[x]` and pushes it back with a multiplicity `mul` that the prover
picks. Its push must establish the bus's meaning, and its pull gives it exactly that, so it is
locally sound for any meaning (`liarAir_soundness`). The Consumer only pulls `[y]`, and is locally
sound too: what it pulls has the bus's meaning (`consumerAir_soundness`).

But the meaning is never produced, only passed around in a circle and amplified. With the meaning
"x is prime", `x = y = 4` and `mul = 2`, the bus balances (`-1 - 1 + 2 = 0`) and the verifier
accepts, yet 4 is not prime: the Consumer's spec is false (`consumer_believes_four_is_prime`), so
the system is not sound (`liarSystem_not_sound`).

The framework rules this out: the Liar relies on its bus and adds requirements to it, which
`FormalSystem.Ordered` only allows on a state bus, and the bus is not one
(`liarSystem_not_ordered`).
-/

namespace Examples.Liar

open PilLean

open PilLean.Std

/-- The bus ID of the liar's bus. -/
def LIAR_BUS_ID : ℕ := 1

/-- `lookup_assumes(LIAR_ID, [x])` -/
def pull : BusTerm := lookupAssumes LIAR_BUS_ID [.witness 0 0]

/-- `lookup_proves(LIAR_ID, [x], mul)` -/
def push : BusTerm := lookupProves LIAR_BUS_ID [.witness 0 0] (.witness 1 0)

def liarAir : Air where
  name := "Liar"
  N := 1
  witness := ["x", "mul"]
  busTerms := [pull, push]

/-- `lookup_assumes(LIAR_ID, [y])` -/
def pullY : BusTerm := lookupAssumes LIAR_BUS_ID [.witness 0 0]

def consumerAir : Air where
  name := "Consumer"
  N := 1
  witness := ["y"]
  busTerms := [pullY]

variable {F : Type} [Field F]

/-- Messages `[x]` with `P x`: any meaning at all. -/
def liarChannel (P : (ℕ → F) → F → Prop) : Channel F where
  name := "liar"
  arity := 1
  Predicate publics v := P publics v[0]

/-- The Liar is locally sound whatever its bus means, and whatever multiplicity its push has: its
push needs `P x`, which its pull gives it. -/
theorem liarAir_soundness (P : (ℕ → F) → F → Prop) (channels : Channels F)
    (h : channels LIAR_BUS_ID = (liarChannel P).toRaw) :
    liarAir.Soundness channels [LIAR_BUS_ID] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ hg i hi y hy
    -- the guarantee of the pull on the row
    have g := BusTerm.assumes_guarantees h rfl (by simp [pull]) rfl
      (Air.guarantees_of_rowTerm hg (t := pull) (by simp [Air.rowTerms, liarAir, pull])
        (by simp [pull]) hi)
    simp [Air.rowInteractions, Air.rowTerms, liarAir, pull, push] at hy
    rcases hy with rfl | rfl
    · -- the pull: multiplicity `-1`, no requirement
      exact BusTerm.assumes_requirements h rfl (by simp)
    · -- the push: its requirement is the pull's guarantee, on the same message
      exact BusTerm.proves_requirements h rfl rfl fun _ => g
  · intro inst _ _ y hy
    simp [Air.instanceInteractions, Air.instanceTerms, liarAir, pull, push] at hy
  · intros
    trivial

/-- What a Consumer instance establishes: what it pulled has the bus's meaning. -/
def ConsumerSpec (P : (ℕ → F) → F → Prop) (inst : Instance F) : Prop :=
  ∀ r < consumerAir.N, P inst.publics (inst.witness 0 r)

/-- The Consumer is locally sound whatever the bus means: it only pulls, and its spec is the
guarantee of its pull. -/
theorem consumerAir_soundness (P : (ℕ → F) → F → Prop) (channels : Channels F)
    (h : channels LIAR_BUS_ID = (liarChannel P).toRaw) :
    consumerAir.Soundness channels [LIAR_BUS_ID] (ConsumerSpec P) := by
  apply Air.soundness_of_rows
  · intro inst _ _ i _ y hy
    simp [Air.rowInteractions, Air.rowTerms, consumerAir, pullY] at hy
    subst hy
    exact BusTerm.assumes_requirements h rfl (by simp)
  · intro inst _ _ y hy
    simp [Air.instanceInteractions, Air.instanceTerms, consumerAir, pullY] at hy
  · intro inst _ hg r hr
    have g := BusTerm.assumes_guarantees h rfl (by simp [pullY]) rfl
      (Air.guarantees_of_rowTerm hg (t := pullY) (by simp [Air.rowTerms, consumerAir, pullY])
        (by simp [pullY]) hr)
    simpa [liarChannel, pullY, Air.eval_witness_cur _ _ hr] using g

variable [DecidableEq F]

/-- The Liar as a formal AIR: it relies on its bus, and adds requirements to it. -/
def liarFormal (P : (ℕ → F) → F → Prop) : FormalAir F fun _ => (liarChannel P).toRaw where
  air := liarAir
  guaranteeBuses := [LIAR_BUS_ID]
  soundness := liarAir_soundness P _ rfl

/-- The Consumer as a formal AIR: it relies on the bus, and adds no requirement. -/
def consumerFormal (P : (ℕ → F) → F → Prop) : FormalAir F fun _ => (liarChannel P).toRaw where
  air := consumerAir
  Spec := ConsumerSpec P
  guaranteeBuses := [LIAR_BUS_ID]
  soundness := consumerAir_soundness P _ rfl
  requirementBuses := []
  requirementBuses_complete :=
    Air.requirements_of_terms (channels := fun _ => (liarChannel P).toRaw) (air := consumerAir)
      (Q := []) (by
      intro t ht _ inst _ r _
      simp only [consumerAir, List.mem_singleton] at ht
      subst ht
      exact BusTerm.assumes_requirements (channels := fun _ => (liarChannel P).toRaw) (t := pullY)
        (c := liarChannel P) rfl rfl (by simp [pullY]))

/-- The system of the Liar and the Consumer, with every bus meaning `P`. -/
def liarSystem (P : (ℕ → F) → F → Prop) : FormalSystem F where
  channels := fun _ => (liarChannel P).toRaw
  airs := [liarFormal P, consumerFormal P]
  arity := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> intro t ht <;>
      simp [liarFormal, consumerFormal, liarAir, consumerAir, pull, push, pullY] at ht <;>
      rcases ht with rfl | rfl <;> rfl
  normal _ := inferInstanceAs (Channel.toRaw _).Normal

/-- The system is not ordered: the Liar relies on its bus and may add requirements to it, and the
bus is not a state bus. -/
theorem liarSystem_not_ordered (P : (ℕ → F) → F → Prop) : ¬ (liarSystem P).Ordered := by
  intro h
  have := h ⟨0, by simp [FormalSystem.system, liarSystem]⟩ ⟨0, by simp [FormalSystem.system, liarSystem]⟩
    LIAR_BUS_ID (by simp [FormalSystem.formal, liarSystem, liarFormal])
    (by simp [FormalSystem.formal, liarSystem, liarFormal, Air.buses, liarAir, pull, push])
  simp [FormalSystem.formal, liarSystem, liarFormal] at this
  exact lt_irrefl _ this

/-! ## A false fact the verifier accepts -/

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The bus means "x is prime". -/
abbrev isPrime : (ℕ → ZMod 5) → ZMod 5 → Prop := fun _ x => Nat.Prime x.val

/-- The Liar's instance: `x = 4`, pushed with multiplicity `mul = 2`. -/
def liarInst : Instance (ZMod 5) where
  publics _ := 0
  witness c _ := if c = 0 then 4 else 2
  airval _ := 0

/-- The Consumer's instance: `y = 4`. -/
def consumerInst : Instance (ZMod 5) where
  publics _ := 0
  witness _ _ := 4
  airval _ := 0

/-- The witness: one instance of each AIR. -/
def witness : (liarSystem isPrime).system.Witness (ZMod 5) where
  instances k := if k.val = 0 then [liarInst] else [consumerInst]

/-- Everything on the bus: the Liar's pull and push of `[4]`, then the Consumer's pull. -/
theorem witness_interactions :
    witness.interactions (fun _ => 0) =
      [⟨LIAR_BUS_ID, -1 * 1, #[4]⟩, ⟨LIAR_BUS_ID, 1 * 2, #[4]⟩, ⟨LIAR_BUS_ID, -1 * 1, #[4]⟩] := by
  simp [System.Witness.interactions, System.Witness.airInteractions, System.globalInteractions,
    witness, liarSystem, FormalSystem.system, liarFormal, consumerFormal, Air.interactions,
    Air.rowInteractions, Air.instanceInteractions, Air.rowTerms, Air.instanceTerms, liarAir,
    consumerAir, pull, push, pullY, BusTerm.eval, BusKind.sign, Air.env, liarInst, consumerInst,
    List.finRange]

/-- The verifier accepts it: neither AIR has constraints, and on `[4]` the multiplicities add up
to `-1 + 2 - 1 = 0`. -/
theorem witness_accepts : (liarSystem isPrime).system.Accepts (fun _ => 0) witness := by
  refine ⟨?_, ?_, ?_⟩
  · -- neither AIR has constraints
    intro k inst _ c hc
    have hk := k.2
    simp only [FormalSystem.system, liarSystem, List.length_map, List.length_cons,
      List.length_nil] at hk
    obtain ⟨k, _⟩ := k
    interval_cases k <;>
      simp [FormalSystem.system, liarSystem, liarFormal, consumerFormal, liarAir, consumerAir] at hc
  · intro bus
    rw [witness_interactions]
    refine ⟨Or.inl ?_, fun msg => ?_⟩
    · rw [ZMod.ringChar_zmod_n]
      exact lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
    · by_cases hb : LIAR_BUS_ID = bus <;> by_cases hm : #[(4 : ZMod 5)] = msg <;>
        simp [balanceOf, hb, hm]
      decide
  · intro k inst h
    simp only [witness] at h
    split at h <;> simp at h <;> rw [h] <;> rfl

/-- The Consumer is the second AIR. -/
def consumerIndex : Fin (liarSystem isPrime).system.airs.length :=
  ⟨1, by simp [FormalSystem.system, liarSystem]⟩

/-- In the accepted witness, the Consumer believes that 4 is prime. -/
theorem consumer_believes_four_is_prime : ¬ ConsumerSpec isPrime consumerInst := by
  intro h
  have := h 0 (by simp [consumerAir])
  exact absurd this (by decide)

/-- The system is not sound: the verifier accepts a witness in which the Consumer's spec is
false. -/
theorem liarSystem_not_sound :
    ¬ (liarSystem isPrime).system.Soundness (liarSystem isPrime).channels
      fun k => ((liarSystem isPrime).formal k).Spec := by
  intro sound
  exact consumer_believes_four_is_prime
    ((sound _ witness witness_accepts).2 consumerIndex consumerInst (by simp [witness, consumerIndex]))

end Examples.Liar
