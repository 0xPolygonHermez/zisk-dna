import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PilLean.Bus.Channel

/-!
# Bus balance

Ported from Clean (`Clean/Air/Balance.lean`), MIT License, Copyright (c) 2024-2025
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

lemma balanceOf_append {as bs : List (Interaction F)} {msg : Array F} :
    balanceOf (as ++ bs) msg = balanceOf as msg + balanceOf bs msg := by
  simp [balanceOf, List.filter_append, List.map_append, List.sum_append]

lemma balanceOf_cons {i : Interaction F} {is : List (Interaction F)} {msg : Array F} :
    balanceOf (i :: is) msg = (if i.msg = msg then i.mult else 0) + balanceOf is msg := by
  by_cases h : i.msg = msg <;> simp [balanceOf, h]

lemma balanceOf_perm {as bs : List (Interaction F)} {msg : Array F} :
    List.Perm as bs → balanceOf as msg = balanceOf bs msg := by
  intro perm
  apply List.Perm.sum_eq
  exact perm.filter (·.msg = msg) |>.map (·.mult)

/-- Balance is invariant under permutation of the interaction list. -/
lemma balancedInteractions_of_perm {as bs : List (Interaction F)} :
    BalancedInteractions as → List.Perm as bs → BalancedInteractions bs := by
  rintro ⟨ lt_ringChar, balance ⟩ perm
  constructor
  · simp_all [perm.length_eq]
  intro msg
  rw [← balanceOf_perm perm, balance]

lemma count_lt_ringChar_of_balancedInteractions {ins : List (Interaction F)} {msg : Array F} :
    BalancedInteractions ins → ins.countP (·.msg = msg) < ringChar F ∨ ringChar F = 0 := by
  intro ⟨ lt_ringChar, _ ⟩
  rcases lt_ringChar with h | h
  · exact Or.inl (lt_of_le_of_lt List.countP_le_length h)
  · exact Or.inr h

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
balance is `mult` times the count of the `mult` interactions. This is the zero-padding
variant of `balanceOf_eq_of_const_mult`.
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
For `Channel` it holds by definition, see `Normal` below.
-/
class Consistent (channel : RawChannel F) : Prop where
  consistent : ∀ (interactions : List (Interaction F)),
    BalancedInteractions interactions →
    (∀ i ∈ interactions, i.Requirements channel) →
    (∀ i ∈ interactions, i.Guarantees channel)

/--
A "normal" channel is one where
- the requirements for a push interaction imply the guarantees of the corresponding pull
- only pull interactions cause guarantees to be added
-/
class Normal (channel : RawChannel F) : Prop where
  grts_of_reqs : ∀ (msg : Vector F channel.arity) (mult : F), mult ≠ 0 → mult ≠ -1 →
    channel.Requirements mult msg → channel.Guarantees (-1) msg
  grts_of_ne_neg_one : ∀ (msg : Vector F channel.arity) (mult : F), mult ≠ -1 →
    channel.Guarantees mult msg

/-- Channels given by a predicate are normal by definition. -/
instance (channel : Channel F) : Normal channel.toRaw where
  grts_of_reqs := by
    intro msg mult mult_ne_zero mult_ne_neg_one reqs
    simp only [Channel.toRaw] at reqs ⊢
    exact fun _ => reqs mult_ne_neg_one mult_ne_zero
  grts_of_ne_neg_one := by
    intro msg mult mult_ne_neg_one
    simp only [Channel.toRaw]
    exact fun h => absurd h mult_ne_neg_one

/-- Normal channels are consistent, thanks to `exists_push_of_pull`. -/
theorem consistent_of_normal (channel : RawChannel F) [channel.Normal] :
    channel.Consistent := by
  constructor
  intro interactions balance reqs a a_mem
  simp only [Interaction.Guarantees, Interaction.Requirements] at reqs ⊢
  intro _ a_size
  by_cases a_mult : a.mult = -1
  -- if the multiplicity is not -1, this is trivial by `grts_of_ne_neg_one`
  case neg => exact RawChannel.Normal.grts_of_ne_neg_one _ a.mult a_mult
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
  apply RawChannel.Normal.grts_of_reqs _ b.mult b_mult_ne_zero b_mult_ne_neg_one
  rw [msg_eq]
  exact reqs b b_mem b_size

instance (channel : RawChannel F) [channel.Normal] : channel.Consistent :=
  consistent_of_normal channel

end RawChannel

/-
## Theory of "VM channels"

A subtle soundness property for normal channels whose interactions only ever have
multiplicity 1 or -1, as in a state channel where each step pulls the old state and pushes
the new one.
-/

omit [DecidableEq F] in
lemma one_ne_neg_one [Fact (ringChar F ≠ 2)] : (1 : F) ≠ -1 :=
  Ne.symm (Ring.neg_one_ne_one_of_char_ne_two ‹Fact (ringChar F ≠ 2)›.out)

-- Missing stdlib lemma needed below
lemma List.countP_eraseIdx' {α : Type} {l : List α} {p : α → Bool} {i : ℕ} (hi : i < l.length) :
    (l.eraseIdx i).countP p = l.countP p - (if p l[i] then 1 else 0) := by
  suffices (l.eraseIdx i).countP p + (if p l[i] then 1 else 0) = l.countP p by omega
  induction l generalizing i with
  | nil => nomatch hi
  | cons a l ih =>
    cases i with
    | zero => simp [List.countP_cons]
    | succ i =>
      simp only [List.eraseIdx_cons_succ, List.countP_cons, List.getElem_cons_succ]
      rw [← ih (Nat.lt_of_succ_lt_succ hi)]
      ring_nf

/--
Assume a list of interactions made up of pairs (-1, pull_i), (1, push_i), where for each i,
`Guarantees (-1, pull_i) → Requirements (1, push_i)`. Think of (pull_i → push_i) as the state
transition of a VM step.

Assume further that the list is balanced and the channel is normal.

Then for any i the **converse** holds: `Requirements (1, push_i) → Guarantees (-1, pull_i)`.

The intuition: when the requirements of a push hold unconditionally, we can follow the
implications around the cycle containing it and its pull. Narrowing the conclusion to that one
pull avoids talking about cycles and gives a proof by induction.
-/
theorem guarantees_of_requirements_of_requirements_of_guarantees [Fact (ringChar F ≠ 2)]
    (channel : RawChannel F) [channel.Normal]
    (pulls pushes : List (Interaction F))
    (balance : BalancedInteractions (pulls ++ pushes))
    -- same length
    (n : ℕ) (len_pulls : pulls.length = n) (len_pushes : pushes.length = n)
    -- the multiplicities are -1 for pulls and 1 for pushes
    (pulls_mult : ∀ a ∈ pulls, a.mult = -1) (pushes_mult : ∀ b ∈ pushes, b.mult = 1)
    -- pulls are interactions that assume their guarantees
    (pulls_assume : ∀ a ∈ pulls, a.assumeGuarantees) :
    (∀ (i : ℕ) (hi : i < n), pulls[i].Guarantees channel → pushes[i].Requirements channel) →
    ∀ (i : ℕ) (hi : i < n), pushes[i].Requirements channel → pulls[i].Guarantees channel := by
  intro constraints
  induction n generalizing pulls pushes with
  | zero => intro i hi; nomatch hi
  | succ n ih =>
    -- first, a little inline version of `exists_push_of_pull`
    have exists_push_of_pull : ∀ pull ∈ pulls, ∃ push ∈ pushes, push.msg = pull.msg := by
      intro pull pull_mem
      have pull_mem_append : pull ∈ pulls ++ pushes := by simp [pull_mem]
      have ⟨ push, push_mem, push_msg_eq, _, push_mult_ne_neg_one ⟩ :=
        exists_push_of_pull (pulls ++ pushes) balance pull pull_mem_append (pulls_mult pull pull_mem)
      have push_mem : push ∈ pushes := by
        simp only [List.mem_append] at push_mem
        rcases push_mem with h | h
        · exact absurd (pulls_mult push h) push_mult_ne_neg_one
        · exact h
      exact ⟨push, push_mem, push_msg_eq⟩
    -- we identify the "previous" transition (pulls[j], pushes[j]) in the chain,
    -- where pushes[j] = pulls[i]
    intro i hi push_i_req
    have ⟨ push', push'_mem, push_j_msg ⟩ := exists_push_of_pull pulls[i] (List.getElem_mem ..)
    set msg := pulls[i].msg with pull_i_msg
    have ⟨ j, hj, hpush' ⟩ := List.getElem_of_mem push'_mem
    subst hpush'
    rw [len_pushes] at hj
    -- since the channel is normal, it suffices to show the requirements of pushes[j]
    have push_j_imp_pull_i :
        pushes[j].Requirements channel → pulls[i].Guarantees channel := by
      intro push_j_req
      have pulls_i_mult := pulls_mult pulls[i] (List.getElem_mem ..)
      have pushes_j_mult := pushes_mult pushes[j] (List.getElem_mem ..)
      simp only [Interaction.Guarantees, Interaction.Requirements] at push_j_req ⊢
      intro _ pull_i_size
      have push_j_size : pushes[j].SameSize channel := by
        simp only [Interaction.SameSize] at pull_i_size ⊢
        rw [push_j_msg]; exact pull_i_size
      have msg_eq : pulls[i].msgVector channel pull_i_size =
          pushes[j].msgVector channel push_j_size := by
        simp [Interaction.msgVector, push_j_msg, msg]
      rw [pulls_i_mult, msg_eq]
      apply RawChannel.Normal.grts_of_reqs _ 1 one_ne_zero one_ne_neg_one
      rw [← pushes_j_mult]
      exact push_j_req push_j_size
    -- if i = j, we're done
    by_cases h_ij : j = i
    · subst h_ij; exact push_j_imp_pull_i push_i_req
    -- if i ≠ j, reduce to a smaller list: replace (pulls[j], pushes[j]) and
    -- (pulls[i], pushes[i]) with the single pair (pulls[j], pushes[i]).
    have pulls_j_imp_push_i : pulls[j].Guarantees channel → pushes[i].Requirements channel :=
      fun j_grt => j_grt |> constraints j hj |> push_j_imp_pull_i |> constraints i hi
    -- we remove (pulls[i], pushes[i]) and change pushes[j] to pushes[i]
    let j' := if j < i then j else j - 1
    let pulls' := pulls.eraseIdx i
    let pushes' := pushes.eraseIdx i |>.set j' pushes[i]
    have hj' : j' < n := by simp only [j']; split_ifs <;> omega
    have pulls'_len : pulls'.length = n := by simp [pulls', List.length_eraseIdx, len_pulls, hi]
    have pushes'_len : pushes'.length = n := by
      simp [pushes', List.length_eraseIdx, len_pushes, hi]
    have pulls'_getElem : pulls'[j'] = pulls[j] := by
      simp only [pulls', j', List.getElem_eraseIdx]
      split_ifs
      · simp
      · omega
      · simp [show j - 1 + 1 = j by omega]
    have pushes'_getElem : pushes'[j'] = pushes[i] := by simp [pushes', j']
    suffices push_i_imp_pull_j :
        pushes'[j'].Requirements channel → pulls'[j'].Guarantees channel by
      simp only [pulls'_getElem, pushes'_getElem] at push_i_imp_pull_j
      exact push_i_req |> push_i_imp_pull_j |> constraints j hj |> push_j_imp_pull_i
    -- we re-check all assumptions about pulls', pushes' for the induction hypothesis
    have pulls'_mult : ∀ a ∈ pulls', a.mult = -1 := by
      simp only [pulls', List.forall_mem_iff_getElem, List.getElem_eraseIdx]
      intros; split_ifs <;> simp [*]
    have pushes'_mult : ∀ b ∈ pushes', b.mult = 1 := by
      simp only [pushes', List.forall_mem_iff_getElem, List.getElem_eraseIdx, List.getElem_set]
      intros; split_ifs <;> simp [*]
    have pulls'_assume : ∀ a ∈ pulls', a.assumeGuarantees := by
      simp only [pulls', List.forall_mem_iff_getElem, List.getElem_eraseIdx]
      intros; split_ifs <;> simp [*]
    apply ih pulls' pushes' ?balance' pulls'_len pushes'_len pulls'_mult pushes'_mult
      pulls'_assume ?constraints' j' hj'
    <;> clear ih
    case constraints' =>
      intro i' hi'
      by_cases h_ij' : j' = i'
      · simp only [←h_ij', pulls'_getElem, pushes'_getElem]
        exact pulls_j_imp_push_i
      simp only [pulls', pushes', h_ij', List.getElem_eraseIdx, ne_eq, not_false_eq_true,
        List.getElem_set_ne]
      split_ifs <;> exact constraints _ (by omega)
    -- it remains to prove balance for pulls' ++ pushes'. This is clear since we removed two
    -- opposing elements with the same message (pushes[j] and pulls[i]).
    rcases balance with ⟨ lt_ringChar, balance ⟩
    simp only [len_pulls, len_pushes, List.length_append] at lt_ringChar
    constructor
    · simp only [pulls'_len, pushes'_len, List.length_append]
      rcases lt_ringChar with lt_ringChar | ringChar_zero
      · left; omega
      · right; assumption
    intro msg'
    specialize balance msg'
    simp only [balanceOf_append] at balance ⊢
    rw [balanceOf_eq_of_const_mult' pulls_mult, balanceOf_eq_of_const_mult' pushes_mult] at balance
    rw [balanceOf_eq_of_const_mult' pulls'_mult, balanceOf_eq_of_const_mult' pushes'_mult]
    simp only [neg_mul, one_mul, neg_add_eq_zero] at balance ⊢
    have count_eq : pulls.countP (·.msg = msg') = pushes.countP (·.msg = msg') := by
      rcases lt_ringChar with lt_ringChar | ringChar_zero
      · have a_lt_ringChar : pulls.countP (·.msg = msg') < ringChar F := by
          grw [List.countP_le_length, len_pulls, Nat.le_add_right (n + 1) (n + 1)]
          exact lt_ringChar
        have b_lt_ringChar : pushes.countP (·.msg = msg') < ringChar F := by
          grw [List.countP_le_length, len_pushes, Nat.le_add_right (n + 1) (n + 1)]
          exact lt_ringChar
        rw [Lean.Grind.IsCharP.natCast_eq_iff_of_lt _ a_lt_ringChar b_lt_ringChar] at balance
        exact balance
      · rw [CharP.ringChar_zero_iff_CharZero] at ringChar_zero
        rw [Nat.cast_inj] at balance
        exact balance
    have pushes_eq : pushes' = (pushes.set j pushes[i]).eraseIdx i := by
      simp [pushes', List.eraseIdx_set, j']
      split_ifs <;> (simp_all; try omega)
    simp only [pulls', pushes_eq]
    rw [List.countP_eraseIdx' (by omega), ←pull_i_msg]
    rw [List.countP_eraseIdx' (by simp_all), List.countP_set (len_pushes ▸ hj), push_j_msg]
    simp [h_ij, count_eq]

end PilLean
