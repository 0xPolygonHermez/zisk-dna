import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactions and Bus Balance

An interaction is one contribution to a bus. The verifier checks
that every bus _balances_: treating the interactions of one bus as a multiset, every message has
total multiplicity 0. This module defines balance and proves what follows from it, whatever the
messages mean; what they mean is given by channels (`PilLean.Security.Channel`).
-/

namespace PilLean

variable {F : Type}

/-- One contribution to a bus. -/
structure Interaction (F : Type) where
  /-- The bus this interaction is on. -/
  busId : ℕ
  /-- The multiplicity of the interaction. -/
  mult : F
  /-- The message carried by the interaction. -/
  msg : Array F

/-! ## Pushes and Pulls on a Bus -/

section
variable [Ring F] [DecidableEq F]

/-- The messages `l` pushes on `bus`: those of its interactions there with multiplicity `1`. -/
def pushesOn (bus : ℕ) (l : List (Interaction F)) : List (Array F) :=
  (l.filter fun x => x.busId = bus ∧ x.mult = 1).map (·.msg)

/-- The messages `l` pulls from `bus`: those of its interactions there with multiplicity `-1`. -/
def pullsOn (bus : ℕ) (l : List (Interaction F)) : List (Array F) :=
  (l.filter fun x => x.busId = bus ∧ x.mult = -1).map (·.msg)

/-- On `bus`, every interaction of `l` has multiplicity `0`, `1` or `-1`. -/
def UnitMultsOn (bus : ℕ) (l : List (Interaction F)) : Prop :=
  ∀ x ∈ l, x.busId = bus → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1

/-- No interactions push nothing. -/
@[simp] lemma pushesOn_nil (bus : ℕ) : pushesOn bus ([] : List (Interaction F)) = [] := rfl

/-- No interactions pull nothing. -/
@[simp] lemma pullsOn_nil (bus : ℕ) : pullsOn bus ([] : List (Interaction F)) = [] := rfl

/-- The pushes of two lists of interactions, one after the other, are the pushes of the first, then
those of the second. -/
@[simp] lemma pushesOn_append (bus : ℕ) (l₁ l₂ : List (Interaction F)) :
    pushesOn bus (l₁ ++ l₂) = pushesOn bus l₁ ++ pushesOn bus l₂ := by
  simp [pushesOn]

/-- The pulls of two lists of interactions, one after the other, are the pulls of the first, then
those of the second. -/
@[simp] lemma pullsOn_append (bus : ℕ) (l₁ l₂ : List (Interaction F)) :
    pullsOn bus (l₁ ++ l₂) = pullsOn bus l₁ ++ pullsOn bus l₂ := by
  simp [pullsOn]

/-- The pushes of a concatenation of lists of interactions are the concatenation of their pushes. -/
lemma pushesOn_flatMap {α : Type} (bus : ℕ) (l : List α) (f : α → List (Interaction F)) :
    pushesOn bus (l.flatMap f) = l.flatMap fun a => pushesOn bus (f a) := by
  simp [pushesOn, List.filter_flatMap, List.map_flatMap]

/-- The pulls of a concatenation of lists of interactions are the concatenation of their pulls. -/
lemma pullsOn_flatMap {α : Type} (bus : ℕ) (l : List α) (f : α → List (Interaction F)) :
    pullsOn bus (l.flatMap f) = l.flatMap fun a => pullsOn bus (f a) := by
  simp [pullsOn, List.filter_flatMap, List.map_flatMap]

/-- Nothing is pushed on a bus `l` does not use. -/
lemma pushesOn_eq_nil {bus : ℕ} {l : List (Interaction F)} (h : ∀ x ∈ l, x.busId ≠ bus) :
    pushesOn bus l = [] := by
  simp only [pushesOn, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
  exact fun x hx hb => absurd hb (h x hx)

/-- Nothing is pulled from a bus `l` does not use. -/
lemma pullsOn_eq_nil {bus : ℕ} {l : List (Interaction F)} (h : ∀ x ∈ l, x.busId ≠ bus) :
    pullsOn bus l = [] := by
  simp only [pullsOn, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
  exact fun x hx hb => absurd hb (h x hx)

/-- The pushes of a list of interactions, one interaction at a time. -/
lemma pushesOn_cons_cons (bus : ℕ) (x y : Interaction F) (l : List (Interaction F)) :
    pushesOn bus (x :: y :: l) = pushesOn bus [x] ++ pushesOn bus (y :: l) := by
  simp [pushesOn, List.filter_cons]
  split_ifs <;> simp

/-- The pulls of a list of interactions, one interaction at a time. -/
lemma pullsOn_cons_cons (bus : ℕ) (x y : Interaction F) (l : List (Interaction F)) :
    pullsOn bus (x :: y :: l) = pullsOn bus [x] ++ pullsOn bus (y :: l) := by
  simp [pullsOn, List.filter_cons]
  split_ifs <;> simp

/-- The pushes on `bus` are those of its interactions there. -/
lemma pushesOn_filter (bus : ℕ) (l : List (Interaction F)) :
    pushesOn bus (l.filter (·.busId = bus)) = pushesOn bus l := by
  simp only [pushesOn, List.filter_filter]
  congr 2
  funext x
  simp only [Bool.decide_and]
  by_cases h : x.busId = bus <;> simp [h]

/-- The pulls on `bus` are those of its interactions there. -/
lemma pullsOn_filter (bus : ℕ) (l : List (Interaction F)) :
    pullsOn bus (l.filter (·.busId = bus)) = pullsOn bus l := by
  simp only [pullsOn, List.filter_filter]
  congr 2
  funext x
  simp only [Bool.decide_and]
  by_cases h : x.busId = bus <;> simp [h]

omit [DecidableEq F] in
/-- Where `1 ≠ -1`, `0` is neither `1` nor `-1`. -/
lemma zero_ne_one_neg (hF : (1 : F) ≠ -1) : (0 : F) ≠ 1 ∧ (0 : F) ≠ -1 :=
  ⟨fun h => hF (by rw [← h, neg_zero]),
    fun h => hF (by rw [neg_eq_zero.mp h.symm, neg_zero])⟩

/-- A push whose multiplicity is 0 or 1 pushes its message if it is 1. -/
lemma pushesOn_push (hF : (1 : F) ≠ -1) {bus : ℕ} {s : F} (hs : s = 0 ∨ s = 1) (m : Array F) :
    pushesOn bus [⟨bus, s, m⟩] = if s = 1 then [m] else [] := by
  have := zero_ne_one_neg hF
  rcases hs with rfl | rfl <;> simp [pushesOn, this.1]

/-- A push whose multiplicity is 0 or 1 pulls nothing. -/
lemma pullsOn_push (hF : (1 : F) ≠ -1) {bus bus' : ℕ} {s : F} (hs : s = 0 ∨ s = 1)
    (m : Array F) : pullsOn bus' [⟨bus, s, m⟩] = [] := by
  have := zero_ne_one_neg hF
  rcases hs with rfl | rfl <;> simp [pullsOn, this.2, hF]

/-- A pull whose selector is 0 or 1 pulls its message if the selector is 1. -/
lemma pullsOn_pull (hF : (1 : F) ≠ -1) {bus : ℕ} {s : F} (hs : s = 0 ∨ s = 1) (m : Array F) :
    pullsOn bus [⟨bus, -s, m⟩] = if s = 1 then [m] else [] := by
  have := zero_ne_one_neg hF
  rcases hs with rfl | rfl <;> simp [pullsOn, this.1, this.2]

/-- A pull whose selector is 0 or 1 pushes nothing. -/
lemma pushesOn_pull (hF : (1 : F) ≠ -1) {bus bus' : ℕ} {s : F} (hs : s = 0 ∨ s = 1)
    (m : Array F) : pushesOn bus' [⟨bus, -s, m⟩] = [] := by
  have := zero_ne_one_neg hF
  rcases hs with rfl | rfl <;> simp [pushesOn, this.1, hF.symm]

/-- How many times `m` is pushed on `bus`. -/
lemma count_pushesOn (bus : ℕ) (l : List (Interaction F)) (m : Array F) :
    (pushesOn bus l).count m = l.countP fun x => x.busId = bus ∧ x.msg = m ∧ x.mult = 1 := by
  rw [pushesOn, List.count_eq_countP, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- How many times `m` is pulled from `bus`. -/
lemma count_pullsOn (bus : ℕ) (l : List (Interaction F)) (m : Array F) :
    (pullsOn bus l).count m = l.countP fun x => x.busId = bus ∧ x.msg = m ∧ x.mult = -1 := by
  rw [pullsOn, List.count_eq_countP, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  tauto

end

variable [Field F] [DecidableEq F]

/-! ## Balance -/

/--
Balance of one element of an interaction list.
This is just multiplicity of the element when viewing the list as a multiset.
-/
def balanceOf (interactions : List (Interaction F)) (msg : Array F) : F :=
  interactions.filter (·.msg = msg) |>.map (·.mult) |>.sum

/--
Balance: for any message, the sum of multiplicities is 0.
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

/-- Special case of `balanceOf_eq_of_const_mult` for when the exact message doesn't matter. -/
lemma balanceOf_eq_of_const_mult' {interactions : List (Interaction F)} {msg : Array F} {mult : F} :
    (∀ i ∈ interactions, i.mult = mult) →
    balanceOf interactions msg = mult * ↑(interactions.countP (·.msg = msg)) :=
  fun constant_mult => balanceOf_eq_of_const_mult (fun i hi _ => constant_mult i hi)

/-- The balance of a list of interactions is zero if all multiplicities are zero. -/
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

/-- If an interaction list is balanced, then for every pull there must be a corresponding push. -/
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

/-- The balance of a concatenation is the sum of the balances. -/
lemma balanceOf_append (l₁ l₂ : List (Interaction F)) (msg : Array F) :
    balanceOf (l₁ ++ l₂) msg = balanceOf l₁ msg + balanceOf l₂ msg := by
  simp [balanceOf, List.filter_append]

/-- A message whose balance is not zero is carried by an interaction with a nonzero
multiplicity. -/
lemma exists_of_balanceOf_ne_zero {l : List (Interaction F)} {msg : Array F}
    (h : balanceOf l msg ≠ 0) : ∃ x ∈ l, x.msg = msg ∧ x.mult ≠ 0 := by
  by_contra! hne
  apply h
  unfold balanceOf
  apply List.sum_eq_zero
  intro m hm
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  obtain ⟨x, ⟨hx, hmsg⟩, rfl⟩ := hm
  exact hne x hx hmsg

/-- If `G ++ R` balances on a message that `G` alone carries with balance 1, then `R` carries it
too, with a nonzero multiplicity: something must take what `G` adds. -/
lemma exists_of_balance_one {G R : List (Interaction F)} {msg : Array F}
    (hbal : balanceOf (G ++ R) msg = 0) (hG : balanceOf G msg = 1) :
    ∃ x ∈ R, x.msg = msg ∧ x.mult ≠ 0 := by
  apply exists_of_balanceOf_ne_zero
  intro h
  rw [balanceOf_append, hG, h, add_zero] at hbal
  exact one_ne_zero hbal

/-! ## Counting

On a bus where every multiplicity is `0`, `1` or `-1`, balance says exactly that the messages pushed
are the messages pulled, up to order.
-/

/-- With multiplicities `0`, `1` and `-1` only, the balance of a message is how many times it is
pushed, less how many times it is pulled. -/
lemma balanceOf_eq_count_sub (hF : (1 : F) ≠ -1) {msg : Array F} :
    ∀ l : List (Interaction F), (∀ x ∈ l, x.msg = msg → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1) →
      balanceOf l msg = (l.countP fun x => x.msg = msg ∧ x.mult = 1 : ℕ) -
        (l.countP fun x => x.msg = msg ∧ x.mult = -1 : ℕ)
  | [], _ => by simp [balanceOf]
  | x :: xs, h => by
    have ih := balanceOf_eq_count_sub hF xs fun y hy => h y (by simp [hy])
    have h0 : (0 : F) ≠ 1 := zero_ne_one
    have h0' : (0 : F) ≠ -1 := by
      intro e; exact one_ne_zero (neg_eq_zero.1 e.symm)
    unfold balanceOf at ih ⊢
    by_cases hm : x.msg = msg
    · rcases h x (by simp) hm with h1 | h1 | h1 <;>
        simp [hm, h1, ih, h0, h0', hF, hF.symm] <;> ring
    · simp [hm, ih]

/-- On a balanced list where a message appears only with multiplicities `0`, `1` and `-1`, it is
pushed exactly as many times as it is pulled. -/
lemma countP_push_eq_countP_pull (hF : (1 : F) ≠ -1) {l : List (Interaction F)}
    (balance : BalancedInteractions l) (msg : Array F)
    (h : ∀ x ∈ l, x.msg = msg → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1) :
    (l.countP fun x => x.msg = msg ∧ x.mult = 1) = (l.countP fun x => x.msg = msg ∧ x.mult = -1) := by
  have hcast : ((l.countP fun x => x.msg = msg ∧ x.mult = 1 : ℕ) : F) =
      (l.countP fun x => x.msg = msg ∧ x.mult = -1 : ℕ) := by
    rw [← sub_eq_zero, ← balanceOf_eq_count_sub hF l h]
    exact balance.2 msg
  rcases balance.1 with hlt | h0
  · have := ringChar.charP F
    exact Nat.ModEq.eq_of_lt_of_lt ((CharP.natCast_eq_natCast F (ringChar F)).1 hcast)
      (lt_of_le_of_lt List.countP_le_length hlt) (lt_of_le_of_lt List.countP_le_length hlt)
  · have : CharZero F := (CharP.ringChar_zero_iff_CharZero F).1 h0
    exact_mod_cast hcast

/-- On a balanced bus whose multiplicities are `0`, `1` and `-1`, the messages pushed are the
messages pulled, up to order. -/
theorem pushesOn_perm_pullsOn {bus : ℕ} {l : List (Interaction F)}
    (balance : BalancedInteractions (l.filter (·.busId = bus))) (unit : UnitMultsOn bus l) :
    (pushesOn bus l).Perm (pullsOn bus l) := by
  by_cases hF : (1 : F) = -1
  · have : pushesOn bus l = pullsOn bus l := by
      unfold pushesOn pullsOn
      rw [← hF]
    rw [this]
  rw [List.perm_iff_count]
  intro m
  rw [count_pushesOn, count_pullsOn]
  have h := countP_push_eq_countP_pull hF balance m fun x hx _ => by
    rw [List.mem_filter, decide_eq_true_eq] at hx
    exact unit x hx.1 hx.2
  rw [List.countP_filter, List.countP_filter] at h
  convert h using 1 <;>
  · apply List.countP_congr
    intro x _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- On a balanced bus, fewer messages are pulled than the characteristic. -/
lemma length_pullsOn_lt {bus : ℕ} {l : List (Interaction F)}
    (balance : BalancedInteractions (l.filter (·.busId = bus))) :
    (pullsOn bus l).length < ringChar F ∨ ringChar F = 0 := by
  have hle : (pullsOn bus l).length ≤ (l.filter (·.busId = bus)).length := by
    rw [pullsOn, List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x _ h
    simp only [decide_eq_true_eq] at h ⊢
    exact h.1
  rcases balance.1 with h | h
  · exact .inl (lt_of_le_of_lt hle h)
  · exact .inr h

end PilLean
