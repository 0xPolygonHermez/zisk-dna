import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# The Liar AIR

Why systems must be ordered: local soundness and balance alone prove nothing.

```
airtemplate Liar(const int N = 1) {
    col witness x;
    lookup_assumes(LIAR_ID, [x]);
    lookup_proves(LIAR_ID, [x]);
}
```

Every row pulls `[x]` and pushes `[x]` on the same bus, so the AIR balances by itself. Its push
must establish the bus's meaning, and its pull gives it exactly that, so it is locally sound for
any meaning (`liarAir_soundness`). But the meaning is never produced, only passed around in a
circle: with the meaning "x is prime", the verifier accepts `x = 4` (`liarSystem_not_sound`).

The framework rules this out: the AIR relies on its bus and adds requirements to it, which
`FormalSystem.Ordered` only allows on a state bus, and the bus is not one
(`liarSystem_not_ordered`). Declaring it one would not help either: a state bus needs every pull
to have a lower rank than every push, and the pull and the push carry the same message.
-/

namespace Examples.Liar

open PilLean

open PilLean.Std

/-- The bus ID of the liar's bus. -/
def LIAR_BUS_ID : ℕ := 1

/-- `lookup_assumes(LIAR_ID, [x])` -/
def pull : BusTerm := lookupAssumes LIAR_BUS_ID [.witness 0 0]

/-- `lookup_proves(LIAR_ID, [x])` -/
def push : BusTerm := lookupProves LIAR_BUS_ID [.witness 0 0]

def liarAir : Air where
  name := "Liar"
  N := 1
  witness := ["x"]
  busTerms := [pull, push]

variable {F : Type} [Field F]

/-- Messages `[x]` with `P x`: any meaning at all. -/
def liarChannel (P : (ℕ → F) → F → Prop) : Channel F where
  name := "liar"
  arity := 1
  Predicate publics v := P publics v[0]

/-- The Liar is locally sound whatever its bus means: its push needs `P x`, which its pull gives
it. -/
theorem liarAir_soundness (P : (ℕ → F) → F → Prop) (channels : Channels F)
    (h : channels LIAR_BUS_ID = (liarChannel P).toRaw) :
    liarAir.Soundness channels [LIAR_BUS_ID] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ hg i hi y hy
    -- the guarantee of the pull on the row
    have g := Air.guarantees_of_rowTerm hg (t := pull) (by simp [Air.rowTerms, liarAir, pull])
      (by simp [pull]) hi
    simp [Air.rowInteractions, Air.rowTerms, liarAir, pull, push] at hy
    rcases hy with rfl | rfl
    · -- the pull: multiplicity `-1`, no requirement
      show Interaction.Requirements (channels LIAR_BUS_ID) _ _
      rw [h]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign] at hne
    · -- the push: its requirement is the pull's guarantee, on the same message
      show Interaction.Requirements (channels LIAR_BUS_ID) _ _
      change Interaction.Guarantees (channels LIAR_BUS_ID) _ _ at g
      rw [h] at g ⊢
      intro hsize _ _
      exact g hsize (by simp [pull, BusTerm.eval, BusKind.sign])
  · intro inst _ _ y hy
    simp [Air.instanceInteractions, Air.instanceTerms, liarAir, pull, push] at hy
  · intros
    trivial

variable [DecidableEq F]

/-- The Liar as a formal AIR: it relies on its bus, and adds requirements to it. -/
def liarFormal (P : (ℕ → F) → F → Prop) : FormalAir F fun _ => (liarChannel P).toRaw where
  air := liarAir
  guaranteeBuses := [LIAR_BUS_ID]
  soundness := liarAir_soundness P _ rfl

/-- The system of the Liar alone, with every bus meaning `P`. -/
def liarSystem (P : (ℕ → F) → F → Prop) : FormalSystem F where
  channels := fun _ => (liarChannel P).toRaw
  airs := [liarFormal P]
  arity := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    intro t ht
    simp [liarFormal, liarAir, pull, push] at ht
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

/-! ## A false guarantee the verifier accepts -/

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The bus means "x is prime". -/
abbrev isPrime : (ℕ → ZMod 5) → ZMod 5 → Prop := fun _ x => Nat.Prime x.val

/-- One instance, with `x = 4` on its row. -/
def four : Instance (ZMod 5) where
  publics _ := 0
  witness _ _ := 4
  airval _ := 0

/-- The witness: the instance `four`. -/
def witness : (liarSystem isPrime).system.Witness (ZMod 5) where
  instances _ := [four]

/-- Everything on the buses: the pull and the push of `[4]`. -/
theorem witness_interactions :
    witness.interactions (fun _ => 0) =
      [⟨LIAR_BUS_ID, -1 * 1, #[4]⟩, ⟨LIAR_BUS_ID, 1 * 1, #[4]⟩] := by
  simp [System.Witness.interactions, System.Witness.airInteractions, System.globalInteractions,
    witness, liarSystem, FormalSystem.system, liarFormal, Air.interactions, Air.rowInteractions,
    Air.instanceInteractions, Air.rowTerms, Air.instanceTerms, liarAir, pull, push, BusTerm.eval,
    BusKind.sign, Air.env, four, List.finRange]

/-- The verifier accepts it: the Liar has no constraints, and its pull and push of `[4]` cancel. -/
theorem witness_accepts : (liarSystem isPrime).system.Accepts (fun _ => 0) witness := by
  refine ⟨?_, ?_, ?_⟩
  · -- the only AIR is the Liar, which has no constraints
    intro k inst _ c hc
    have hk : k = ⟨0, by simp [FormalSystem.system, liarSystem]⟩ :=
      Fin.ext (by have := k.2; simp [FormalSystem.system, liarSystem] at this; omega)
    subst hk
    simp [FormalSystem.system, liarSystem, liarFormal, liarAir] at hc
  · intro bus
    rw [witness_interactions]
    refine ⟨Or.inl ?_, fun msg => ?_⟩
    · rw [ZMod.ringChar_zmod_n]
      exact lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
    · by_cases hb : LIAR_BUS_ID = bus <;> by_cases hm : #[(4 : ZMod 5)] = msg <;>
        simp [balanceOf, hb, hm]
  · intro k inst h
    simp [witness] at h
    rw [h]
    rfl

/-- The system is not sound: in an accepted witness, the pull of `[4]` is guaranteed that `4` is
prime. -/
theorem liarSystem_not_sound :
    ¬ (liarSystem isPrime).system.Soundness (liarSystem isPrime).channels fun _ _ => True := by
  intro sound
  have g := (sound _ witness witness_accepts).1 ⟨LIAR_BUS_ID, -1 * 1, #[4]⟩
    (by rw [witness_interactions]; simp)
  have := g rfl (by norm_num)
  simp [liarSystem, Channel.toRaw, liarChannel, Interaction.msgVector] at this
  exact absurd this (by decide)

end Examples.Liar
