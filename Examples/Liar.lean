import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# The Liar AIR

Why facts must be proved from smaller facts: local soundness and balance alone prove nothing.

```pil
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
picks. Its push must establish the bus's meaning, and its pull gives it exactly that: if all its
guarantees hold, so do all its requirements (`liarAir_locally_sound`). The Consumer only pulls
`[y]`, and is sound for any rank: what it pulls has the bus's meaning (`consumerAir_soundness`).

But the meaning is never produced, only passed around in a circle and amplified. With the meaning
"x is prime", `x = y = 4` and `mul = 2`, the bus balances (`-1 - 1 + 2 = 0`) and the verifier
accepts (`witness_accepts`), yet 4 is not prime: the Consumer's spec is false
(`consumer_believes_four_is_prime`).

The framework rules this out. A push may only be justified by guarantees of strictly lower rank,
and the Liar's push of `[x]` needs the guarantee of its own pull of `[x]`: the same message, so the
same rank. The Liar is sound for no rank (`liarAir_not_sound`), and no formal system can contain
it.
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

/-- The Liar is locally sound in the naive sense, whatever its bus means and whatever
multiplicity its push has: if all its guarantees hold, so do all its requirements, since its push
needs `P x`, which its pull gives it. -/
theorem liarAir_locally_sound (P : (ℕ → F) → F → Prop) (channels : Channels F)
    (h : channels LIAR_BUS_ID = (liarChannel P).toRaw) :
    ∀ (publics : ℕ → F) (inst : Instance F), liarAir.ConstraintsHold publics inst →
      liarAir.Guarantees channels publics inst → liarAir.Requirements channels publics inst := by
  intro publics inst _ hg x hx
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hx
  · -- the guarantee of the pull on the row
    have g := BusTerm.assumes_guarantees h rfl (by simp [pull]) rfl
      (Air.guarantees_of_rowTerm hg (t := pull) (by simp [Air.rowTerms, liarAir, pull]) hi trivial)
    simp only [liarAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · -- the pull: multiplicity `-1`, no requirement
      exact BusTerm.assumes_requirements h rfl (by simp [pull])
    · -- the push: its requirement is the pull's guarantee, on the same message
      exact BusTerm.proves_requirements h rfl rfl fun _ => g
  · simp only [liarAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [pull, push] at hs

/-- What a Consumer instance establishes: what it pulled has the bus's meaning. -/
def ConsumerSpec (P : (ℕ → F) → F → Prop) (publics : ℕ → F) (inst : Instance F) : Prop :=
  ∀ r < consumerAir.N, P publics (inst.witness 0 r)

/-- The Consumer is sound whatever the bus means, for any rank: it only pulls, and its spec is the
guarantee of its pull. -/
theorem consumerAir_soundness (P : (ℕ → F) → F → Prop) (channels : Channels F) (rank : Rank F)
    (h : channels LIAR_BUS_ID = (liarChannel P).toRaw) :
    consumerAir.Soundness channels rank (ConsumerSpec P) := by
  apply Air.soundness_of_rows
  · intro _ inst _ i _ y hy _
    simp [Air.rowInteractions, Air.rowTerms, consumerAir, pullY] at hy
    subst hy
    exact BusTerm.assumes_requirements h rfl (by simp)
  · intro _ inst _ y hy _
    simp [Air.instanceInteractions, Air.instanceTerms, consumerAir, pullY] at hy
  · intro _ inst _ hg r hr
    have g := BusTerm.assumes_guarantees h rfl (by simp [pullY]) rfl
      (Air.guarantees_of_rowTerm hg (t := pullY) (by simp [Air.rowTerms, consumerAir, pullY]) hr
        trivial)
    simpa [liarChannel, pullY, Air.eval_witness_cur _ _ hr] using g

/-- The Liar and the Consumer, as the verifier sees them. -/
def liarSystem : System where
  airs := [liarAir, consumerAir]

/-! ## A False Fact the Verifier Accepts -/

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The bus means "x is prime". -/
abbrev isPrime : (ℕ → ZMod 5) → ZMod 5 → Prop := fun _ x => Nat.Prime x.val

/-- The Liar's instance: `x = 4`, pushed with multiplicity `mul = 2`. -/
def liarInst : Instance (ZMod 5) where
  witness c _ := if c = 0 then 4 else 2
  airval _ := 0
  cached _ _ := 0

/-- The Consumer's instance: `y = 4`. -/
def consumerInst : Instance (ZMod 5) where
  witness _ _ := 4
  airval _ := 0
  cached _ _ := 0

/-- The witness: one instance of each AIR. -/
def witness : liarSystem.Witness (ZMod 5) where
  instances k := if k.val = 0 then [liarInst] else [consumerInst]

/-- Everything on the bus: the Liar's pull and push of `[4]`, then the Consumer's pull. -/
lemma witness_interactions :
    witness.interactions (fun _ => 0) =
      [⟨LIAR_BUS_ID, -1 * 1, #[4]⟩, ⟨LIAR_BUS_ID, 1 * 2, #[4]⟩, ⟨LIAR_BUS_ID, -1 * 1, #[4]⟩] := by
  simp [System.Witness.interactions, System.Witness.airInteractions, System.globalInteractions,
    witness, liarSystem, Air.interactions,
    Air.rowInteractions, Air.instanceInteractions, Air.rowTerms, Air.instanceTerms, liarAir,
    consumerAir, pull, push, pullY, BusTerm.eval, BusKind.sign, Air.env, liarInst, consumerInst,
    List.finRange]

/-- The verifier accepts it: neither AIR has constraints, and on `[4]` the multiplicities add up
to `-1 + 2 - 1 = 0`. -/
theorem witness_accepts : liarSystem.Accepts (fun _ => 0) witness := by
  refine ⟨?_, ?_, ?_⟩
  · -- neither AIR has constraints
    intro k inst _ c hc
    have hk := k.2
    simp only [liarSystem, List.length_cons, List.length_nil] at hk
    obtain ⟨k, _⟩ := k
    interval_cases k <;>
      simp [liarSystem, liarAir, consumerAir] at hc
  · intro bus
    rw [witness_interactions]
    refine ⟨Or.inl ?_, fun msg => ?_⟩
    · rw [ZMod.ringChar_zmod_n]
      exact lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
    · by_cases hb : LIAR_BUS_ID = bus <;> by_cases hm : #[(4 : ZMod 5)] = msg <;>
        simp [balanceOf, hb, hm]
      decide
  · -- neither AIR has cached columns
    intro k inst _
    have hk := k.2
    simp only [liarSystem, List.length_cons, List.length_nil] at hk
    obtain ⟨k, _⟩ := k
    interval_cases k <;> exact Air.opens_of_nil rfl _ _

/-- In the accepted witness, the Consumer believes that 4 is prime. -/
theorem consumer_believes_four_is_prime :
    ¬ ConsumerSpec isPrime (fun _ => 0) consumerInst := by
  intro h
  have := h 0 (by simp [consumerAir])
  exact absurd this (by decide)

/-- The Liar is sound for no rank. Its push of `[4]`, with multiplicity 2, needs no guarantee of
lower rank, since its only other interaction is its pull of the same message; so soundness would
make 4 prime. -/
theorem liarAir_not_sound (rank : Rank (ZMod 5)) :
    ¬ liarAir.Soundness (fun _ => (liarChannel isPrime).toRaw) rank fun _ _ => True := by
  intro sound
  have hx : push.eval (liarAir.env (fun _ => 0) liarInst) 0 ∈
      liarAir.interactions (fun _ => 0) liarInst :=
    liarAir.mem_interactions_of_row liarInst (by decide)
      (List.mem_map.2 ⟨push, by simp [Air.rowTerms, liarAir, push], rfl⟩)
  have req := (sound (fun _ => 0) liarInst (by simp [Air.ConstraintsHold, liarAir])
    (Air.opens_of_nil rfl _ _)).1 _
      hx (by
    -- the only interactions are the pull and the push of `[4]`, of the same rank
    intro y hy hlt
    obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hy
    · have hi0 : i = 0 := by simp [liarAir] at hi; omega
      subst hi0
      simp only [liarAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [BusTerm.eval, pull, push] at hlt
    · simp only [liarAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [pull, push] at hs)
  -- its requirement: 4 is prime
  have := req (by simp [Interaction.SameSize, BusTerm.eval, push, Channel.toRaw, liarChannel])
    (by simp [BusTerm.eval, BusKind.sign, push, Air.env, liarInst]; decide)
    (by simp [BusTerm.eval, BusKind.sign, push, Air.env, liarInst]; decide)
  simp [Channel.toRaw, liarChannel, Interaction.msgVector, BusTerm.eval, push, Air.env,
    liarInst] at this
  exact absurd this (by decide)

end Examples.Liar
