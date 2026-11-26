import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Lookup

/-!
# A Selector That Is Not Boolean

A pull is decided by the value of its multiplicity.

```pil
airtemplate Broken(const int N = 2) {
    col witness x, sel;
    lookup_assumes(FACT_ID, [x], sel);
}

airtemplate Fixed(const int N = 2) {
    col witness x, sel;
    sel * (1 - sel) === 0;
    lookup_assumes(FACT_ID, [x], sel);
}
```

Both AIRs mean to assume `[x]` on the rows where `sel = 1`, and nothing elsewhere. An `assumes`
subtracts its selector, so a row adds `[x]` with multiplicity `-sel`. With `sel` in `{0, 1}`, that
is nothing or a pull, which needs nothing.

`Broken` forgot to make `sel` boolean. With `sel = -1` a row adds `[x]` with multiplicity `+1`:
a push, which nothing justifies. With the meaning "x is prime", a single instance of two rows,
`x = 4` on both, `sel = -1` then `sel = 1`, balances on its own (`witness_accepts`), and its second
row believes that 4 is prime (`believes_four_is_prime`). As with the Liar, the push of `[4]` has
no guarantee of lower rank to rely on, only the pull of the same message: `Broken` is sound for no
rank (`brokenAir_not_sound`).

`Fixed` adds the boolean constraint, and is sound for any meaning and any rank, with the spec that
`Broken` could not prove (`fixedAir_soundness`).

Every selector of an `assumes` in ZisK is constrained the same way, or is a fixed column.
-/

namespace Examples.Selector

open PilLean

open PilLean.Std

/-- The bus ID of the bus of facts. -/
def FACT_BUS_ID : ℕ := 1

/-! Witness columns: `x` (0), `sel` (1). -/

/-- `x` -/
def x : Expr := .witness 0 0

/-- `sel` -/
def sel : Expr := .witness 1 0

/-- `lookup_assumes(FACT_ID, [x], sel)` -/
def assume : BusTerm := lookupAssumes FACT_BUS_ID [x] sel

/-- `sel * (1 - sel) === 0` -/
def selBoolean : Expr := .mul sel (.sub (.const 1) sel)

/-- The AIR without the boolean constraint. -/
def brokenAir : Air where
  name := "Broken"
  N := 2
  witness := ["x", "sel"]
  busTerms := [assume]

/-- The AIR with the boolean constraint. -/
def fixedAir : Air where
  name := "Fixed"
  N := 2
  witness := ["x", "sel"]
  constraints := [selBoolean]
  busTerms := [assume]

variable {F : Type} [Field F]

/-- Messages `[x]` with `P x`: any meaning at all. -/
def factChannel (P : (ℕ → F) → F → Prop) : Channel F where
  name := "fact"
  arity := 1
  Predicate publics v := P publics v[0]

/-- What an instance means to establish: on every row where `sel = 1`, `x` has the bus's
meaning. -/
def SelectorSpec (P : (ℕ → F) → F → Prop) (publics : ℕ → F) (inst : Instance F) : Prop :=
  ∀ r < 2, inst.witness 1 r = 1 → P publics (inst.witness 0 r)

/-! ## The Fix -/

/-- `Fixed` is sound whatever the bus means, for any rank: its selector is `0` or `1`, so each row
adds nothing or a pull, and the guarantee of a pull is its spec. -/
theorem fixedAir_soundness (P : (ℕ → F) → F → Prop) (channels : Channels F) (rank : Rank F)
    (h : channels FACT_BUS_ID = (factChannel P).toRaw) :
    fixedAir.Soundness channels rank (SelectorSpec P) := by
  -- the boolean constraint, on row `r`
  have bool : ∀ (publics : ℕ → F) (inst : Instance F), fixedAir.ConstraintsHold publics inst →
      ∀ r < 2, inst.witness 1 r = 0 ∨ inst.witness 1 r = 1 := by
    intro publics inst hc r hr
    have e := hc selBoolean (by simp [fixedAir]) r hr
    have er : rowAt 2 r 0 = r := rowAt_zero hr
    simp only [selBoolean, sel, Expr.eval, Air.env, fixedAir, er] at e
    rcases mul_eq_zero.1 e with e | e
    · exact .inl e
    · exact .inr (by simpa using (sub_eq_zero.1 e).symm)
  apply Air.soundness_of_rows
  · -- each row adds nothing or a pull
    intro publics inst hc r hr z hz _
    simp [Air.rowInteractions, Air.rowTerms, fixedAir, assume] at hz
    subst hz
    refine BusTerm.assumes_requirements h rfl ?_
    have e : rowAt 2 r 0 = r := rowAt_zero hr
    simpa [assume, sel, Air.env, fixedAir, e] using bool publics inst hc r hr
  · intro _ inst _ z hz _
    simp [Air.instanceInteractions, Air.instanceTerms, fixedAir, assume] at hz
  · -- where `sel = 1`, the row pulls `[x]`, and is guaranteed `P x`
    intro _ inst _ hg r hr hsel
    have e : rowAt 2 r 0 = r := rowAt_zero hr
    have g := BusTerm.assumes_guarantees h rfl
      (by simpa [assume, sel, Air.env, fixedAir, e] using hsel) rfl
      (Air.guarantees_of_rowTerm hg (t := assume) (by simp [Air.rowTerms, fixedAir, assume]) hr
        trivial)
    simpa [factChannel, assume, x, Air.env, fixedAir, e] using g

/-! ## The Bug -/

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The bus means "x is prime". -/
abbrev isPrime : (ℕ → ZMod 5) → ZMod 5 → Prop := fun _ x => Nat.Prime x.val

/-- `Broken` alone, as the verifier sees it. -/
def brokenSystem : System where
  airs := [brokenAir]

/-- The instance: `x = 4` on both rows, `sel = -1` on row 0 and `sel = 1` on row 1. -/
def brokenInst : Instance (ZMod 5) where
  witness c r := if c = 0 then 4 else if r = 0 then -1 else 1
  airval _ := 0
  cached _ _ := 0

/-- The witness: that one instance. -/
def witness : brokenSystem.Witness (ZMod 5) where
  instances _ := [brokenInst]

/-- Everything on the bus: row 0 pushes `[4]`, row 1 pulls it. -/
lemma witness_interactions :
    witness.interactions (fun _ => 0) =
      [⟨FACT_BUS_ID, -1 * -1, #[4]⟩, ⟨FACT_BUS_ID, -1 * 1, #[4]⟩] := by
  simp [System.Witness.interactions, System.Witness.airInteractions, System.globalInteractions,
    witness, brokenSystem, Air.interactions, Air.rowInteractions, Air.instanceInteractions,
    Air.rowTerms, Air.instanceTerms, brokenAir, assume, x, sel, BusTerm.eval, BusKind.sign,
    Air.env, brokenInst, List.finRange, List.range_succ, rowAt]

/-- The verifier accepts it: `Broken` has no constraints, and on `[4]` the multiplicities add up
to `1 - 1 = 0`. -/
theorem witness_accepts : brokenSystem.Accepts (fun _ => 0) witness := by
  refine ⟨?_, ?_, ?_⟩
  · -- `Broken` has no constraints
    rintro ⟨_ | k, hk⟩ _ _ c hc
    · simp [brokenSystem, brokenAir] at hc
    · simp [brokenSystem] at hk
  · intro bus
    rw [witness_interactions]
    refine ⟨Or.inl ?_, fun msg => ?_⟩
    · rw [ZMod.ringChar_zmod_n]
      exact lt_of_le_of_lt (List.length_filter_le _ _) (by simp)
    · by_cases hb : FACT_BUS_ID = bus <;> by_cases hm : #[(4 : ZMod 5)] = msg <;>
        simp [balanceOf, hb, hm]
  · -- `Broken` has no cached columns
    rintro ⟨_ | k, hk⟩ _ _
    · exact Air.opens_of_nil rfl _ _
    · simp [brokenSystem] at hk

/-- In the accepted witness, row 1 believes that 4 is prime. -/
theorem believes_four_is_prime : ¬ SelectorSpec isPrime (fun _ => 0) brokenInst := by
  intro h
  have := h 1 (by norm_num) (by simp [brokenInst])
  exact absurd this (by decide)

/-- `Broken` is sound for no rank. Its row with `sel = -1` pushes `[4]`, and its only other
interaction is the pull of the same message, of the same rank; so soundness would make 4
prime. -/
theorem brokenAir_not_sound (rank : Rank (ZMod 5)) :
    ¬ brokenAir.Soundness (fun _ => (factChannel isPrime).toRaw) rank fun _ _ => True := by
  intro sound
  have hx : assume.eval (brokenAir.env (fun _ => 0) brokenInst) 0 ∈
      brokenAir.interactions (fun _ => 0) brokenInst :=
    brokenAir.mem_interactions_of_row brokenInst (by decide)
      (List.mem_map.2 ⟨assume, by simp [Air.rowTerms, brokenAir, assume], rfl⟩)
  have req := (sound (fun _ => 0) brokenInst (by simp [Air.ConstraintsHold, brokenAir])
    (Air.opens_of_nil rfl _ _)).1
      _ hx
    (by
      -- the only interactions are the push and the pull of `[4]`, of the same rank
      intro y hy hlt
      obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hy
      · simp only [brokenAir, List.mem_singleton] at ht
        subst ht
        have hi2 : i < 2 := hi
        interval_cases i <;>
          simp [BusTerm.eval, assume, x, sel, Air.env, brokenInst, rowAt] at hlt
      · simp only [brokenAir, List.mem_singleton] at ht
        subst ht
        simp [assume] at hs)
  -- its requirement: 4 is prime
  have := req (by simp [Interaction.SameSize, BusTerm.eval, assume, Channel.toRaw, factChannel])
    (by simp [BusTerm.eval, BusKind.sign, assume, sel, Air.env, brokenInst, rowAt]; decide)
    (by simp [BusTerm.eval, BusKind.sign, assume, sel, Air.env, brokenInst, rowAt])
  simp [Channel.toRaw, factChannel, Interaction.msgVector, BusTerm.eval, assume, x, Air.env,
    brokenInst] at this
  exact absurd this (by decide)

end Examples.Selector
