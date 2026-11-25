import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Basic

/-!
# Chains of segments

A computation run in segments, as continuations do: each segment is numbered, starts from some
data, and ends with some data. It pulls "segment `k` starts with `b`", and pushes either "segment
`k + 1` starts with `b'`", for the next segment, or, if it is the last, "the run ends with `b'`". A
global term pushes the start of segment 0 and pulls the end.

Guarantees alone cannot say that the segments form one chain: two segments could pull the same
start. Counting can. If every message is pushed exactly as many times as it is pulled
(`pushesOn_perm_pullsOn`), the segments are numbered `0, …, n - 1`, one each, each starts
where the one before ended, and only the last is the last (`chain_of_counts`). Then they can be
put in order (`exists_perm_of_segments`).

Segment numbers need no range check: in a field of `p` elements they could only wrap around with
`p` segments, and a balanced bus has fewer than `p` interactions (`chain_of_counts_mod`).
-/

namespace PilLean

variable {α β M : Type}

/-- If at most one element of a list has a property, any two that have it are equal. -/
lemma eq_of_countP_le_one {l : List α} {q : α → Bool} (h : l.countP q ≤ 1) {i j : α}
    (hi : i ∈ l) (hj : j ∈ l) (hqi : q i = true) (hqj : q j = true) : i = j := by
  classical
  by_contra hne
  rw [List.countP_eq_length_filter] at h
  have hi' : i ∈ l.filter q := List.mem_filter.2 ⟨hi, hqi⟩
  have hj' : j ∈ (l.filter q).erase i :=
    (List.mem_erase_of_ne (Ne.symm hne)).2 (List.mem_filter.2 ⟨hj, hqj⟩)
  have := List.length_pos_of_mem hj'
  rw [List.length_erase_of_mem hi'] at this
  omega


/-- Segments numbered `0, …, n - 1`, one each, in order: a permutation of them whose numbers are
`0, …, n - 1`. -/
theorem exists_perm_of_segments (L : List α) (seg : α → ℕ) (n : ℕ)
    (hlt : ∀ i ∈ L, seg i < n) (hex : ∀ k < n, ∃ i ∈ L, seg i = k)
    (huniq : ∀ k, L.countP (fun i => seg i = k) ≤ 1) :
    ∃ order : List α, L.Perm order ∧ order.map seg = List.range n := by
  induction n generalizing L with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    cases L with
    | nil => exact List.Perm.refl _
    | cons i _ => exact absurd (hlt i (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | succ n ih =>
    -- the segments before `n`, in order
    obtain ⟨order, hperm, hmap⟩ := ih (L.filter fun i => seg i ≠ n)
      (fun i hi => by
        rw [List.mem_filter] at hi
        have := hlt i hi.1
        simp only [ne_eq, decide_eq_true_eq] at hi
        omega)
      (fun k hk => by
        obtain ⟨i, hi, rfl⟩ := hex k (by omega)
        exact ⟨i, List.mem_filter.2 ⟨hi, by simp; omega⟩, rfl⟩)
      (fun k => le_trans (by rw [List.countP_filter]; exact List.countP_mono_left (by simp_all))
        (huniq k))
    -- then segment `n`, the only one
    obtain ⟨x, hx, hxn⟩ := hex n (by omega)
    have hlen : (L.filter fun i => seg i = n).length = 1 := by
      rw [← List.countP_eq_length_filter]
      have := huniq n
      have : 0 < L.countP (fun i => seg i = n) := List.countP_pos_iff.2 ⟨x, hx, by simp [hxn]⟩
      omega
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hlen
    have hyn : seg y = n := by
      have : y ∈ L.filter fun i => seg i = n := by rw [hy]; exact List.mem_singleton_self y
      simpa using (List.mem_filter.1 this).2
    refine ⟨order ++ [y], ?_, by simp [hmap, hyn, List.range_succ]⟩
    have h1 := (List.filter_append_perm (fun i => decide (seg i = n)) L).symm
    have e : (L.filter fun i => !decide (seg i = n)) = L.filter fun i => seg i ≠ n := by simp
    rw [hy, e] at h1
    exact h1.trans (List.perm_append_comm.trans (hperm.append_right _))

/-- How many times `m` is among the images of `l`: how many of its elements `f` maps to `m`. -/
lemma count_map_eq_countP [BEq β] [LawfulBEq β] [DecidableEq β] (l : List α)
    (f : α → β) (m : β) : (l.map f).count m = l.countP fun a => f a = m := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x _
  simp

/-- How many times `m` is among the images of the elements of `l` that `c` does not drop. -/
lemma count_flatMap_ite [BEq β] [LawfulBEq β] [DecidableEq β] (l : List α)
    (c : α → Prop) [DecidablePred c] (f : α → β) (m : β) :
    (l.flatMap fun a => if c a then [] else [f a]).count m =
      l.countP fun a => decide (c a) = false ∧ f a = m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : c a <;> simp [h, ih, List.count_cons, List.countP_cons]

variable [DecidableEq M] [DecidableEq β]

/-! ## The chain -/

/-- The core of `chain_of_counts`: segments that pull their start, where every start is pushed by
the global term (segment 0 with `b0`) and the segments before that are not the last, as many times
as it is pulled. Then there is `n > 0` such that the segments are numbered `0, …, n - 1`, one each;
segment 0 starts with `b0`; each starts where the one before ended; and only `n - 1` is the last. -/
lemma chain_of_counts_core (L : List α) (K : ℕ) (seg : α → ℕ) (isLast : α → Bool)
    (start fin : α → β) (b0 : β) (hseg : ∀ i ∈ L, seg i < K)
    (countStart : ∀ k ≤ K, ∀ b : β,
      (if k = 0 ∧ b = b0 then 1 else 0) +
          L.countP (fun i => isLast i = false ∧ seg i + 1 = k ∧ fin i = b) =
        L.countP (fun i => seg i = k ∧ start i = b)) :
    ∃ n, 0 < n ∧ (∀ i ∈ L, seg i < n) ∧ (∀ k < n, ∃ i ∈ L, seg i = k) ∧
      (∀ k, L.countP (fun i => seg i = k) ≤ 1) ∧
      (∀ i ∈ L, seg i = 0 → start i = b0) ∧
      (∀ i ∈ L, ∀ j ∈ L, seg j = seg i + 1 → isLast i = false ∧ start j = fin i) ∧
      (∀ i ∈ L, isLast i = true ↔ seg i + 1 = n) := by
  classical
  -- segment 0 starts with `b0`
  have F0 : ∀ i ∈ L, seg i = 0 → start i = b0 := by
    intro i hi h0
    have h := countStart 0 (Nat.zero_le _) (start i)
    have hz : L.countP (fun j => isLast j = false ∧ seg j + 1 = 0 ∧ fin j = start i) = 0 :=
      List.countP_eq_zero.2 (by intro j _; simp)
    have hpos : 0 < L.countP (fun j => seg j = 0 ∧ start j = start i) :=
      List.countP_pos_iff.2 ⟨i, hi, by simp [h0]⟩
    by_contra hb
    have : (if 0 = 0 ∧ start i = b0 then 1 else 0) = 0 := by simp [hb]
    omega
  -- a segment after 0 is pushed by one before it, which is not the last
  have Fpred : ∀ k, ∀ i ∈ L, seg i = k + 1 →
      ∃ j ∈ L, isLast j = false ∧ seg j = k ∧ fin j = start i := by
    intro k i hi hk
    have h := countStart (k + 1) (by have := hseg i hi; omega) (start i)
    have hpos : 0 < L.countP (fun j => seg j = k + 1 ∧ start j = start i) :=
      List.countP_pos_iff.2 ⟨i, hi, by simp [hk]⟩
    have hz : (if k + 1 = 0 ∧ start i = b0 then 1 else 0) = 0 := by simp
    have hpos' : 0 < L.countP (fun j => isLast j = false ∧ seg j + 1 = k + 1 ∧
        fin j = start i) := by omega
    obtain ⟨j, hj, hq⟩ := List.countP_pos_iff.1 hpos'
    simp only [decide_eq_true_eq, Nat.add_right_cancel_iff] at hq
    exact ⟨j, hj, hq.1, hq.2.1, hq.2.2⟩
  -- how many segments have each number
  have A0 : L.countP (fun i => seg i = 0) = 1 := by
    have h := countStart 0 (Nat.zero_le _) b0
    have hz : L.countP (fun j => isLast j = false ∧ seg j + 1 = 0 ∧ fin j = b0) = 0 :=
      List.countP_eq_zero.2 (by intro j _; simp)
    have e : L.countP (fun i => seg i = 0) = L.countP (fun i => seg i = 0 ∧ start i = b0) := by
      apply List.countP_congr
      intro i hi
      simp only [decide_eq_true_eq]
      exact ⟨fun h0 => ⟨h0, F0 i hi h0⟩, fun h => h.1⟩
    have h1 : (if 0 = 0 ∧ b0 = b0 then 1 else 0) = 1 := by simp
    omega
  have Azero_succ : ∀ k, L.countP (fun i => seg i = k) = 0 →
      L.countP (fun i => seg i = k + 1) = 0 := by
    intro k hk
    simp only [List.countP_eq_zero, decide_eq_true_eq] at hk ⊢
    intro i hi hi'
    obtain ⟨j, hj, -, hjk, -⟩ := Fpred k i hi hi'
    exact hk j hj hjk
  have Ale : ∀ k, L.countP (fun i => seg i = k) ≤ 1 := by
    intro k
    induction k with
    | zero => rw [A0]
    | succ k ih =>
      by_cases hK : k + 1 ≤ K
      · by_cases hc : ∃ c ∈ L, seg c = k
        · obtain ⟨c, hc, hck⟩ := hc
          have uniq : ∀ j ∈ L, seg j = k → j = c := fun j hj hjk =>
            eq_of_countP_le_one (q := fun i => seg i = k) ih hj hc (by simp [hjk]) (by simp [hck])
          have hstart : ∀ i ∈ L, seg i = k + 1 → start i = fin c := by
            intro i hi hik
            obtain ⟨j, hj, -, hjk, hfin⟩ := Fpred k i hi hik
            rw [← hfin, uniq j hj hjk]
          have e : L.countP (fun i => seg i = k + 1) =
              L.countP (fun i => seg i = k + 1 ∧ start i = fin c) := by
            apply List.countP_congr
            intro i hi
            simp only [decide_eq_true_eq]
            exact ⟨fun h => ⟨h, hstart i hi h⟩, fun h => h.1⟩
          have h := countStart (k + 1) hK (fin c)
          have hz : (if k + 1 = 0 ∧ fin c = b0 then 1 else 0) = 0 := by simp
          have hle : L.countP (fun i => isLast i = false ∧ seg i + 1 = k + 1 ∧ fin i = fin c) ≤
              L.countP (fun i => seg i = k) := by
            apply List.countP_mono_left
            intro i _ h
            simp only [decide_eq_true_eq, Nat.add_right_cancel_iff] at h ⊢
            exact h.2.1
          omega
        · have h0 : L.countP (fun i => seg i = k) = 0 := by
            simp only [List.countP_eq_zero, decide_eq_true_eq]
            intro i hi h
            exact hc ⟨i, hi, h⟩
          rw [Azero_succ k h0]; omega
      · have : L.countP (fun i => seg i = k + 1) = 0 := by
          simp only [List.countP_eq_zero, decide_eq_true_eq]
          intro i hi h
          have := hseg i hi
          omega
        rw [this]; omega
  have uniq : ∀ k, ∀ i ∈ L, ∀ j ∈ L, seg i = k → seg j = k → i = j := fun k i hi j hj hik hjk =>
    eq_of_countP_le_one (q := fun i => seg i = k) (Ale k) hi hj (by simp [hik]) (by simp [hjk])
  -- the first number with no segment
  have hex : ∃ k, L.countP (fun i => seg i = k) = 0 := ⟨K, by
    simp only [List.countP_eq_zero, decide_eq_true_eq]
    intro i hi h; have := hseg i hi; omega⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, L.countP (fun i => seg i = n) = 0 ∧
      ∀ k < n, L.countP (fun i => seg i = k) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hlt : ∀ k < n, L.countP (fun i => seg i = k) = 1 := by
    intro k hk
    have := hmin k hk
    have := Ale k
    omega
  have hge : ∀ k, n ≤ k → L.countP (fun i => seg i = k) = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hn
    | succ k _ ih => exact Azero_succ k ih
  have hn0 : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    rw [this, A0] at hn
    exact absurd hn (by decide)
  have hsegn : ∀ i ∈ L, seg i < n := by
    intro i hi
    by_contra h
    have h1 := hge (seg i) (by omega)
    have h2 : 0 < L.countP (fun j => seg j = seg i) := List.countP_pos_iff.2 ⟨i, hi, by simp⟩
    omega
  have hexists : ∀ k < n, ∃ i ∈ L, seg i = k := by
    intro k hk
    have : 0 < L.countP (fun i => seg i = k) := by rw [hlt k hk]; omega
    obtain ⟨i, hi, h⟩ := List.countP_pos_iff.1 this
    exact ⟨i, hi, by simpa using h⟩
  have hlink : ∀ i ∈ L, ∀ j ∈ L, seg j = seg i + 1 → isLast i = false ∧ start j = fin i := by
    intro i hi j hj hji
    obtain ⟨j', hj', hl, hj'k, hfin⟩ := Fpred (seg i) j hj hji
    rw [uniq (seg i) j' hj' i hi hj'k rfl] at hl hfin
    exact ⟨hl, hfin.symm⟩
  refine ⟨n, hn0, hsegn, hexists, Ale, F0, hlink, ?_⟩
  intro i hi
  constructor
  · intro hl
    have := hsegn i hi
    by_contra hne'
    obtain ⟨j, hj, hjk⟩ := hexists (seg i + 1) (by omega)
    have := (hlink i hi j hj hjk).1
    rw [hl] at this
    exact absurd this (by decide)
  · intro hn'
    by_contra hl
    have hl : isLast i = false := by simpa using hl
    have h := countStart (seg i + 1) (hseg i hi) (fin i)
    have hz : (if seg i + 1 = 0 ∧ fin i = b0 then 1 else 0) = 0 := by simp
    have hpos : 0 < L.countP (fun j => isLast j = false ∧ seg j + 1 = seg i + 1 ∧
        fin j = fin i) := List.countP_pos_iff.2 ⟨i, hi, by simp [hl]⟩
    have hle : L.countP (fun j => seg j = seg i + 1 ∧ start j = fin i) ≤
        L.countP (fun j => seg j = seg i + 1) := by
      apply List.countP_mono_left
      intro j _ h
      simp only [decide_eq_true_eq] at h ⊢
      exact h.1
    have := hge (seg i + 1) (by omega)
    omega

/-- Segments that pull their start and push their successor's start, or the end, on a bus where
every message is pushed as many times as it is pulled, form one chain: there is `n > 0` such that
the segments are numbered `0, …, n - 1`, one each; segment 0 starts with `b0`; each starts where the
one before ended; and only the last, segment `n - 1`, is the last, and it ends with `bf`.

The messages are `startMsg k b`, "segment `k` starts with `b`", and `endMsg b`, "the run ends with
`b`", distinct and injective for segment numbers up to `K`, which bounds them. -/
theorem chain_of_counts (L : List α) (K : ℕ) (seg : α → ℕ) (isLast : α → Bool)
    (start fin : α → β) (startMsg : ℕ → β → M) (endMsg : β → M) (pull push : α → M) (b0 bf : β)
    (hseg : ∀ i ∈ L, seg i < K)
    (hstart_inj : ∀ k ≤ K, ∀ k' ≤ K, ∀ b b', startMsg k b = startMsg k' b' → k = k' ∧ b = b')
    (hend_inj : ∀ b b', endMsg b = endMsg b' → b = b')
    (hne : ∀ k b b', startMsg k b ≠ endMsg b')
    (hpull : ∀ i ∈ L, pull i = startMsg (seg i) (start i))
    (hpush : ∀ i ∈ L, push i = if isLast i then endMsg (fin i) else startMsg (seg i + 1) (fin i))
    (hcount : ∀ m, (if startMsg 0 b0 = m then 1 else 0) + L.countP (fun i => push i = m) =
      (if endMsg bf = m then 1 else 0) + L.countP (fun i => pull i = m)) :
    ∃ n, 0 < n ∧ (∀ i ∈ L, seg i < n) ∧ (∀ k < n, ∃ i ∈ L, seg i = k) ∧
      (∀ k, L.countP (fun i => seg i = k) ≤ 1) ∧
      (∀ i ∈ L, seg i = 0 → start i = b0) ∧
      (∀ i ∈ L, ∀ j ∈ L, seg j = seg i + 1 → isLast i = false ∧ start j = fin i) ∧
      (∀ i ∈ L, isLast i = true ↔ seg i + 1 = n) ∧
      (∀ i ∈ L, isLast i = true → fin i = bf) := by
  classical
  -- the start of segment `k` with `b`: pushed by the global term if `k = 0` and `b = b0`, and by
  -- the segments before that are not last; pulled by the segment itself
  have countStart (k : ℕ) (hk : k ≤ K) (b : β) :
      (if k = 0 ∧ b = b0 then 1 else 0) +
          L.countP (fun i => isLast i = false ∧ seg i + 1 = k ∧ fin i = b) =
        L.countP (fun i => seg i = k ∧ start i = b) := by
    have h := hcount (startMsg k b)
    have e1 : (if startMsg 0 b0 = startMsg k b then 1 else 0) =
        (if k = 0 ∧ b = b0 then 1 else 0) := by
      by_cases hc : k = 0 ∧ b = b0
      · obtain ⟨rfl, rfl⟩ := hc; simp
      · have : ¬ startMsg 0 b0 = startMsg k b := fun e => by
          obtain ⟨h1, h2⟩ := hstart_inj 0 (Nat.zero_le _) k hk b0 b e
          exact hc ⟨h1.symm, h2.symm⟩
        simp [this, hc]
    have e2 : (if endMsg bf = startMsg k b then 1 else 0) = 0 :=
      ite_eq_right_iff.2 fun e => absurd e.symm (hne k b bf)
    have e3 : L.countP (fun i => push i = startMsg k b) =
        L.countP (fun i => isLast i = false ∧ seg i + 1 = k ∧ fin i = b) := by
      apply List.countP_congr
      intro i hi
      rw [hpush i hi]
      simp only [decide_eq_true_eq]
      cases hl : isLast i
      · simp only [Bool.false_eq_true, ite_false, true_and]
        constructor
        · intro e; exact hstart_inj _ (hseg i hi) k hk _ _ e
        · rintro ⟨rfl, rfl⟩; rfl
      · simp only [ite_true, Bool.true_eq_false, false_and, iff_false]
        exact fun e => hne k b (fin i) e.symm
    have e4 : L.countP (fun i => pull i = startMsg k b) =
        L.countP (fun i => seg i = k ∧ start i = b) := by
      apply List.countP_congr
      intro i hi
      rw [hpull i hi]
      simp only [decide_eq_true_eq]
      constructor
      · intro e; exact hstart_inj _ (le_of_lt (hseg i hi)) k hk _ _ e
      · rintro ⟨rfl, rfl⟩; rfl
    rw [e1, e2, e3, e4] at h
    omega
  -- the end with `b`: pushed by the last segments, pulled by the global term
  have countEnd (b : β) :
      L.countP (fun i => isLast i = true ∧ fin i = b) = if bf = b then 1 else 0 := by
    have h := hcount (endMsg b)
    have e1 : (if startMsg 0 b0 = endMsg b then 1 else 0) = 0 := by simp [hne 0 b0 b]
    have e2 : (if endMsg bf = endMsg b then 1 else 0) = (if bf = b then 1 else 0) := by
      by_cases hc : bf = b
      · subst hc; simp
      · rw [ite_eq_right_iff.2 fun e => absurd (hend_inj _ _ e) hc,
          ite_eq_right_iff.2 fun e => absurd e hc]
    have e3 : L.countP (fun i => push i = endMsg b) =
        L.countP (fun i => isLast i = true ∧ fin i = b) := by
      apply List.countP_congr
      intro i hi
      rw [hpush i hi]
      simp only [decide_eq_true_eq]
      cases hl : isLast i
      · simp only [Bool.false_eq_true, ite_false, false_and, iff_false]
        exact hne _ _ _
      · simp only [ite_true, true_and]
        exact ⟨hend_inj _ _, fun e => by rw [e]⟩
    have e4 : L.countP (fun i => pull i = endMsg b) = 0 := by
      rw [List.countP_eq_zero]
      intro i hi
      rw [hpull i hi]
      simpa using hne _ _ _
    rw [e1, e2, e3, e4] at h
    omega
  obtain ⟨n, hn0, hsegn, hexists, Ale, F0, hlink, hlast⟩ :=
    chain_of_counts_core L K seg isLast start fin b0 hseg countStart
  refine ⟨n, hn0, hsegn, hexists, Ale, F0, hlink, hlast, ?_⟩
  intro i hi hl
  have h := countEnd (fin i)
  have hpos : 0 < L.countP (fun j => isLast j = true ∧ fin j = fin i) :=
    List.countP_pos_iff.2 ⟨i, hi, by simp [hl]⟩
  by_contra hb
  have : (if bf = fin i then 1 else 0) = 0 := by simp [Ne.symm hb]
  omega

/-! ## Variants -/

/-- `chain_of_counts` for segments where the last one pushes nothing, as memory segments do, and
nothing pulls the end: if every start is pushed, by the global term or by a segment that is not
the last, as many times as it is pulled, the segments form one chain from `b0`. -/
theorem chain_of_counts_open (L : List α) (K : ℕ) (seg : α → ℕ) (isLast : α → Bool)
    (start fin : α → β) (startMsg : ℕ → β → M) (pull push : α → M) (b0 : β)
    (hseg : ∀ i ∈ L, seg i < K)
    (hstart_inj : ∀ k ≤ K, ∀ k' ≤ K, ∀ b b', startMsg k b = startMsg k' b' → k = k' ∧ b = b')
    (hpull : ∀ i ∈ L, pull i = startMsg (seg i) (start i))
    (hpush : ∀ i ∈ L, push i = startMsg (seg i + 1) (fin i))
    (hcount : ∀ m, (if startMsg 0 b0 = m then 1 else 0) +
        L.countP (fun i => isLast i = false ∧ push i = m) = L.countP (fun i => pull i = m)) :
    ∃ n, 0 < n ∧ (∀ i ∈ L, seg i < n) ∧ (∀ k < n, ∃ i ∈ L, seg i = k) ∧
      (∀ k, L.countP (fun i => seg i = k) ≤ 1) ∧
      (∀ i ∈ L, seg i = 0 → start i = b0) ∧
      (∀ i ∈ L, ∀ j ∈ L, seg j = seg i + 1 → isLast i = false ∧ start j = fin i) ∧
      (∀ i ∈ L, isLast i = true ↔ seg i + 1 = n) := by
  apply chain_of_counts_core L K seg isLast start fin b0 hseg
  intro k hk b
  have h := hcount (startMsg k b)
  have e1 : (if startMsg 0 b0 = startMsg k b then 1 else 0) =
      (if k = 0 ∧ b = b0 then 1 else 0) := by
    by_cases hc : k = 0 ∧ b = b0
    · obtain ⟨rfl, rfl⟩ := hc; simp
    · have : ¬ startMsg 0 b0 = startMsg k b := fun e => by
        obtain ⟨h1, h2⟩ := hstart_inj 0 (Nat.zero_le _) k hk b0 b e
        exact hc ⟨h1.symm, h2.symm⟩
      simp [this, hc]
  have e3 : L.countP (fun i => isLast i = false ∧ push i = startMsg k b) =
      L.countP (fun i => isLast i = false ∧ seg i + 1 = k ∧ fin i = b) := by
    apply List.countP_congr
    intro i hi
    rw [hpush i hi]
    simp only [decide_eq_true_eq, and_congr_right_iff]
    intro _
    constructor
    · intro e; exact hstart_inj _ (hseg i hi) k hk _ _ e
    · rintro ⟨rfl, rfl⟩; rfl
  have e4 : L.countP (fun i => pull i = startMsg k b) =
      L.countP (fun i => seg i = k ∧ start i = b) := by
    apply List.countP_congr
    intro i hi
    rw [hpull i hi]
    simp only [decide_eq_true_eq]
    constructor
    · intro e; exact hstart_inj _ (le_of_lt (hseg i hi)) k hk _ _ e
    · rintro ⟨rfl, rfl⟩; rfl
  rw [e1, e3, e4] at h
  exact h

/-- `chain_of_counts_open` for segment numbers counted modulo `K + 1`, as in a field of `K + 1`
elements, where the start pushed after segment `K` is that of segment 0. With at most `K` segments
the numbers never wrap around: a segment numbered `K` would need one numbered each of `K - 1, …, 0`
before it. So the segments form one chain from `b0`, with no bound on their numbers. -/
theorem chain_of_counts_mod (L : List α) (K : ℕ) (seg : α → ℕ) (isLast : α → Bool)
    (start fin : α → β) (startMsg : ℕ → β → M) (pull push : α → M) (b0 : β)
    (hseg : ∀ i ∈ L, seg i ≤ K) (hlen : L.length ≤ K)
    (hstart_inj : ∀ k ≤ K, ∀ k' ≤ K, ∀ b b', startMsg k b = startMsg k' b' → k = k' ∧ b = b')
    (hwrap : ∀ b, startMsg (K + 1) b = startMsg 0 b)
    (hpull : ∀ i ∈ L, pull i = startMsg (seg i) (start i))
    (hpush : ∀ i ∈ L, push i = startMsg (seg i + 1) (fin i))
    (hcount : ∀ m, (if startMsg 0 b0 = m then 1 else 0) +
        L.countP (fun i => isLast i = false ∧ push i = m) = L.countP (fun i => pull i = m)) :
    ∃ n, 0 < n ∧ (∀ i ∈ L, seg i < n) ∧ (∀ k < n, ∃ i ∈ L, seg i = k) ∧
      (∀ k, L.countP (fun i => seg i = k) ≤ 1) ∧
      (∀ i ∈ L, seg i = 0 → start i = b0) ∧
      (∀ i ∈ L, ∀ j ∈ L, seg j = seg i + 1 → isLast i = false ∧ start j = fin i) ∧
      (∀ i ∈ L, isLast i = true ↔ seg i + 1 = n) := by
  classical
  -- a segment after 0 is pushed by one numbered before it
  have hpred : ∀ k < K, ∀ i ∈ L, seg i = k + 1 → ∃ j ∈ L, seg j = k := by
    intro k hk i hi hik
    have h := hcount (startMsg (k + 1) (start i))
    have hpos : 0 < L.countP (fun j => pull j = startMsg (k + 1) (start i)) :=
      List.countP_pos_iff.2 ⟨i, hi, by simp [hpull i hi, hik]⟩
    have hz : (if startMsg 0 b0 = startMsg (k + 1) (start i) then 1 else 0) = 0 :=
      ite_eq_right_iff.2 fun e => absurd (hstart_inj 0 (Nat.zero_le _) (k + 1) hk _ _ e).1 (by omega)
    obtain ⟨j, hj, hq⟩ := List.countP_pos_iff.1 (show 0 < L.countP
      (fun j => isLast j = false ∧ push j = startMsg (k + 1) (start i)) by omega)
    simp only [decide_eq_true_eq] at hq
    rw [hpush j hj] at hq
    refine ⟨j, hj, ?_⟩
    rcases Nat.lt_or_eq_of_le (hseg j hj) with hjK | hjK
    · have := (hstart_inj _ hjK _ hk _ _ hq.2).1
      omega
    · -- the push after segment `K` is the start of segment 0, not of `k + 1`
      rw [hjK, hwrap] at hq
      exact absurd (hstart_inj 0 (Nat.zero_le _) (k + 1) hk _ _ hq.2).1 (by omega)
  -- so no segment is numbered `K`: it would need `K + 1` segments
  have hlt : ∀ i ∈ L, seg i < K := by
    intro i hi
    by_contra hK
    have hiK : seg i = K := by have := hseg i hi; omega
    have hall : ∀ d ≤ K, ∃ j ∈ L, seg j = K - d := by
      intro d
      induction d with
      | zero => intro _; exact ⟨i, hi, by omega⟩
      | succ d ih =>
        intro hd
        obtain ⟨j, hj, hjd⟩ := ih (by omega)
        exact hpred (K - (d + 1)) (by omega) j hj (by omega)
    have hsub : List.range (K + 1) ⊆ L.map seg := by
      intro k hk
      rw [List.mem_range] at hk
      obtain ⟨j, hj, hjk⟩ := hall (K - k) (by omega)
      exact List.mem_map.2 ⟨j, hj, by omega⟩
    have := List.nodup_range.length_le_of_subset hsub
    simp at this
    omega
  exact chain_of_counts_open L K seg isLast start fin startMsg pull push b0 hlt hstart_inj hpull
    hpush hcount

end PilLean
