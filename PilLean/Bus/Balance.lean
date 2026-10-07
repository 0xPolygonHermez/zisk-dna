import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PilLean.Bus.Channel

/-!
# Bus balance

Based on Clean (`Clean/Air/Balance.lean`), MIT License, Copyright (c) 2024-2025
zkSecurity, LLC.

This module treats the interactions of one bus as a multiset and asks what follows from
_balance_: every message has total multiplicity 0.
-/

namespace PilLean

variable {F : Type} [Field F] [DecidableEq F]

/--
Balance of one element of an interaction list.
This is just multiplicity of the element when viewing the list as a multiset.
-/
def balanceOf (interactions : List (Interaction F)) (msg : Array F) : F :=
  interactions.filter (·.msg = msg) |>.map (·.mult) |>.sum

/--
Balance: for any message, the sum of multiplicities is 0.
We also require a side condition that ensures the interaction count does not overflow.
-/
def BalancedInteractions (interactions : List (Interaction F)) : Prop :=
  (interactions.length < ringChar F ∨ ringChar F = 0) ∧
  ∀ msg : Array F, balanceOf interactions msg = 0

/--
Useful mechanical lemma: if all multiplicities for a given message are the same,
the balance sum can be written as multiplicity times message count.
-/
lemma balanceOf_eq_of_const_mult {interactions : List (Interaction F)} {msg : Array F} {mult : F} :
    (∀ i ∈ interactions, i.msg = msg → i.mult = mult) →
    balanceOf interactions msg = mult * ↑(interactions.countP (·.msg = msg)) := by
  intro constant_mult
  set count : ℕ := interactions.countP (·.msg = msg)
  suffices (interactions.filter (·.msg = msg)).map (·.mult) = List.replicate count mult by
    rw [balanceOf, this]
    simp [mul_comm]
  apply List.ext_getElem
  · simp [count, List.countP_eq_length_filter]
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_replicate]
  rw [List.length_map] at hi
  set a := (interactions.filter (·.msg = msg))[i] with ha
  have a_mem_filter : a ∈ interactions.filter (·.msg = msg) := by simp [a]
  simp only [List.mem_filter, decide_eq_true_eq] at a_mem_filter
  apply constant_mult a <;> simp_all

/--
Special case of `balanceOf_eq_of_const_mult` for when the exact message doesn't matter.
-/
lemma balanceOf_eq_of_const_mult' {interactions : List (Interaction F)} {msg : Array F} {mult : F} :
    (∀ i ∈ interactions, i.mult = mult) →
    balanceOf interactions msg = mult * ↑(interactions.countP (·.msg = msg)) :=
  fun constant_mult => balanceOf_eq_of_const_mult (fun i hi _ => constant_mult i hi)

lemma balanceOf_eq_of_const_zero {interactions : List (Interaction F)} {msg : Array F} :
    (∀ i ∈ interactions, i.mult = 0) → balanceOf interactions msg = 0 := by
  intro const_zero
  rw [balanceOf_eq_of_const_mult' const_zero]
  simp

/-- The balance of a list of interactions can be split into two parts based on a predicate on multiplicities. -/
lemma balanceOf_eq_add_filter {interactions : List (Interaction F)} {msg : Array F}
    (p : F → Prop) [DecidablePred p] :
    balanceOf interactions msg =
      balanceOf (interactions.filter (fun i => decide (p i.mult))) msg
      + balanceOf (interactions.filter (fun i => decide (¬p i.mult))) msg := by
  simp only [balanceOf, List.filter_filter]
  conv in _ && decide (p _) => rw [Bool.and_comm]
  conv in _ && decide (¬ p _) => rw [Bool.and_comm]
  simp_rw [← List.filter_filter]
  rw [List.sum_map_filter_add_sum_map_filter_not]

/-- The balance of a list of interactions can be expressed as the sum of the nonzero contributions for a specific message. -/
lemma balanceOf_eq_filter_ne_zero {interactions : List (Interaction F)} {msg : Array F} :
    balanceOf interactions msg =
      (interactions.filter (fun i => i.msg = msg && i.mult ≠ 0) |>.map (·.mult) |>.sum) := by
  rw [balanceOf_eq_add_filter (· = 0)]
  simp only [balanceOf, List.filter_filter, decide_not, ne_eq, add_eq_right]
  simp_rw [←List.filter_filter]
  set l := interactions.filter (·.mult = 0) with hl
  show balanceOf l msg = 0
  apply balanceOf_eq_of_const_zero
  grind

/--
If every interaction for `msg` has multiplicity either nonzero `mult` or `0`, the
balance is `mult` times the count of the `mult` interactions.
-/
lemma balanceOf_eq_of_mult_or_zero
    {interactions : List (Interaction F)} {msg : Array F} {mult : F} :
    (∀ i ∈ interactions, i.msg = msg → i.mult ≠ 0 → i.mult = mult) →
    balanceOf interactions msg =
      mult * ↑(interactions.countP fun i => i.msg = msg && i.mult ≠ 0) := by
  intro constant_mult
  set count : ℕ := interactions.countP fun i => i.msg = msg && i.mult ≠ 0
  suffices (interactions.filter (fun i => i.msg = msg && i.mult ≠ 0)).map (·.mult) =
      List.replicate count mult by
    rw [balanceOf_eq_filter_ne_zero]
    convert (congrArg List.sum this)
    simp [mul_comm]
  apply List.ext_getElem
  · simp [count, List.countP_eq_length_filter]
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_replicate]
  rw [List.length_map] at hi
  set a := (interactions.filter (fun i ↦ decide (i.msg = msg) && decide (i.mult ≠ 0)))[i] with ha
  have a_mem_filter :
      a ∈ interactions.filter (fun i ↦ decide (i.msg = msg) && decide (i.mult ≠ 0)) := by
    simp [a]
  simp [List.mem_filter] at a_mem_filter
  apply constant_mult a <;> simp_all

/--
If an interaction list is balanced, then for every pull there must be a corresponding "push",
where "push" means an interaction with multiplicity neither `-1` nor `0`.
-/
theorem exists_push_of_pull (interactions : List (Interaction F))
    (balance : BalancedInteractions interactions) :
    ∀ a ∈ interactions, a.mult = -1 →
      ∃ b ∈ interactions, b.msg = a.msg ∧ b.mult ≠ 0 ∧ b.mult ≠ -1 := by
  intro a h_mem_a h_pull
  set msg := a.msg
  set count : ℕ := interactions.countP fun i => i.msg = msg && i.mult ≠ 0
  have count_lt_ringChar : count < ringChar F ∨ ringChar F = 0 := by
    rcases balance.1 with h | h
    · exact Or.inl (lt_of_le_of_lt List.countP_le_length h)
    · exact Or.inr h
  replace balance := balance.2 msg
  -- assuming no such push exists => all interactions with the same message have
  -- multiplicity -1 or 0; this contradicts 0 balance + no overflow
  by_contra! const_minus_one
  suffices count = 0 by
    simp only [count, msg, List.countP_eq_zero, Bool.and_eq_true, decide_eq_true_eq,
      not_and] at this
    apply this a h_mem_a rfl
    show a.mult ≠ 0
    rw [h_pull, ne_eq, neg_eq_zero]
    exact one_ne_zero
  rw [balanceOf_eq_of_mult_or_zero const_minus_one] at balance
  simp only [neg_mul, one_mul, neg_eq_zero] at balance
  change (count : F) = 0 at balance
  rcases count_lt_ringChar with count_lt_ringChar | ringChar_zero
  · simp_all [Lean.Grind.IsCharP.natCast_eq_zero_iff_of_lt _ count_lt_ringChar]
  · simp_all [CharP.ringChar_zero_iff_CharZero]

/- ## Conditions on channels that strengthen the implications of balance. -/

namespace RawChannel

/--
A channel is "consistent" if balance + requirements on all interactions
imply guarantees on all interactions.

This can be proved for individual channels without reference to any constraints;
it essentially says that requirements and guarantees are reasonably related.
-/
class Consistent (channel : RawChannel F) : Prop where
  consistent : ∀ (publics : ℕ → F) (interactions : List (Interaction F)),
    BalancedInteractions interactions →
    (∀ i ∈ interactions, i.Requirements channel publics) →
    (∀ i ∈ interactions, i.Guarantees channel publics)

/--
A "normal" channel is one where:
- The requirements for a push interaction imply the guarantees of the corresponding pull.
- Only pull interactions cause guarantees to be added.
-/
class Normal (channel : RawChannel F) : Prop where
  grts_of_reqs : ∀ (publics : ℕ → F) (msg : Vector F channel.arity) (mult : F), mult ≠ 0 →
    mult ≠ -1 → channel.Requirements publics mult msg → channel.Guarantees publics (-1) msg
  grts_of_ne_neg_one : ∀ (publics : ℕ → F) (msg : Vector F channel.arity) (mult : F),
    mult ≠ -1 → channel.Guarantees publics mult msg

/-- Channels given by a predicate are normal by definition. -/
instance (channel : Channel F) : Normal channel.toRaw where
  grts_of_reqs := by
    intro publics msg mult mult_ne_zero mult_ne_neg_one reqs
    simp only [Channel.toRaw] at reqs ⊢
    exact fun _ => reqs mult_ne_neg_one mult_ne_zero
  grts_of_ne_neg_one := by
    intro publics msg mult mult_ne_neg_one
    simp only [Channel.toRaw]
    exact fun h => absurd h mult_ne_neg_one

/-- On a normal channel, an interaction gets its guarantee as soon as the pushes of its message
meet their requirements: balance supplies such a push for every pull, and only pulls are
guaranteed anything. -/
theorem guarantees_of_pushes (channel : RawChannel F) [channel.Normal] (publics : ℕ → F)
    (interactions : List (Interaction F)) (balance : BalancedInteractions interactions)
    (a : Interaction F) (a_mem : a ∈ interactions)
    (reqs : ∀ b ∈ interactions, b.msg = a.msg → b.mult ≠ 0 → b.mult ≠ -1 →
      b.Requirements channel publics) :
    a.Guarantees channel publics := by
  simp only [Interaction.Guarantees]
  intro a_size
  by_cases a_mult : a.mult = -1
  -- if the multiplicity is not -1, this is trivial by `grts_of_ne_neg_one`
  case neg => exact RawChannel.Normal.grts_of_ne_neg_one _ _ a.mult a_mult
  -- if the multiplicity is -1, we get the corresponding push and apply `grts_of_reqs`
  rw [a_mult]
  have ⟨ b, b_mem, b_msg_eq, b_mult_ne_zero, b_mult_ne_neg_one ⟩ :=
    exists_push_of_pull interactions balance a a_mem a_mult
  -- the push carries the same message, so it has the channel's arity too
  have b_size : b.SameSize channel := by
    simp only [Interaction.SameSize] at a_size ⊢
    rw [b_msg_eq]; exact a_size
  have msg_eq : a.msgVector channel a_size = b.msgVector channel b_size := by
    simp [Interaction.msgVector, b_msg_eq]
  apply RawChannel.Normal.grts_of_reqs _ _ b.mult b_mult_ne_zero b_mult_ne_neg_one
  rw [msg_eq]
  exact reqs b b_mem b_msg_eq b_mult_ne_zero b_mult_ne_neg_one b_size

/-- Normal channels are consistent. -/
theorem consistent_of_normal (channel : RawChannel F) [channel.Normal] :
    channel.Consistent :=
  ⟨fun publics interactions balance reqs a a_mem =>
    guarantees_of_pushes channel publics interactions balance a a_mem
      fun b b_mem _ _ _ => reqs b b_mem⟩

instance (channel : RawChannel F) [channel.Normal] : channel.Consistent :=
  consistent_of_normal channel

end RawChannel

end PilLean
