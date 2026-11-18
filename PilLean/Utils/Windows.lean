import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Bit windows

A value lies in the window `[lo, hi)` when it is a multiple of `2^lo` below `2^hi`: its bits are
among bits `lo` to `hi - 1`. Values in consecutive windows add without carries, so their sum stays
below the top of the last window (`sum_lt_of_windows`); the sum of their halves too
(`halves_of_windows`), and of their floors and remainders by a power of two (`sum_div_of_windows`,
`sum_mod_of_lt`). For the parts of a 32-bit value, at most one has its sign bit, so their sign
extensions add up to the sign extension of their sum (`sext_sum_of_windows`).

This is how an AIR that splits a value into bytes and looks each up in a table gets the whole
value back: each byte's part lands in its own window.
-/

namespace PilLean.Utils

open Finset

/-- `z` lies in the window `[lo, hi)`: a multiple of `2^lo` below `2^hi`. -/
def Window (lo hi z : ℕ) : Prop := 2 ^ lo ∣ z ∧ z < 2 ^ hi

/-- A window holds a value that is also in a smaller one. -/
theorem Window.mono {lo hi lo' hi' z : ℕ} (h : Window lo hi z) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    Window lo' hi' z :=
  ⟨(Nat.pow_dvd_pow 2 hlo).trans h.1, lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by norm_num) hhi)⟩

/-- 0 lies in every window. -/
theorem window_zero (lo hi : ℕ) : Window lo hi 0 := ⟨Nat.dvd_zero _, Nat.two_pow_pos _⟩

/-- A value in the window `[lo, hi)`, with `lo ≤ hi`, is at most `2^hi - 2^lo`. -/
theorem le_of_window {lo hi z : ℕ} (hle : lo ≤ hi) (h : Window lo hi z) : z ≤ 2 ^ hi - 2 ^ lo := by
  obtain ⟨⟨k, rfl⟩, hz⟩ := h
  have e : 2 ^ hi = 2 ^ lo * 2 ^ (hi - lo) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [e] at hz ⊢
  have hk : k < 2 ^ (hi - lo) := Nat.lt_of_mul_lt_mul_left hz
  have : k + 1 ≤ 2 ^ (hi - lo) := hk
  have h2 : 2 ^ lo * (k + 1) ≤ 2 ^ lo * 2 ^ (hi - lo) := Nat.mul_le_mul_left _ this
  rw [mul_add, mul_one] at h2
  omega

/-- **Values in consecutive windows add without carries.** If the `n` values `z j` lie in the
windows `[t j, t (j + 1))`, increasing, their sum plus `2^(t 0)` is at most `2^(t n)`. -/
theorem sum_lt_of_windows {n : ℕ} {t z : ℕ → ℕ} (hmono : ∀ j < n, t j ≤ t (j + 1))
    (hw : ∀ j < n, Window (t j) (t (j + 1)) (z j)) :
    ∑ j ∈ range n, z j + 2 ^ t 0 ≤ 2 ^ t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun j hj => hmono j (by omega)) (fun j hj => hw j (by omega))
    have hz := le_of_window (hmono n (by omega)) (hw n (by omega))
    have hp : 2 ^ t n ≤ 2 ^ t (n + 1) := Nat.pow_le_pow_right (by norm_num) (hmono n (by omega))
    rw [sum_range_succ]
    omega

/-- The low half of a value in a window lies in the window clamped to 32 bits. -/
theorem window_mod {lo hi z : ℕ} (h : Window lo hi z) :
    Window (min lo 32) (min hi 32) (z % 2 ^ 32) := by
  obtain ⟨hd, hz⟩ := h
  refine ⟨(Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (min_le_right _ _))).2
    ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans hd), ?_⟩
  rcases le_total hi 32 with h | h
  · rw [min_eq_left h]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hz
  · rw [min_eq_right h]
    exact Nat.mod_lt _ (by positivity)

/-- The high half of a value in a window lies in the window shifted down by 32 bits. -/
theorem window_div {lo hi z : ℕ} (h : Window lo hi z) :
    Window (lo - 32) (hi - 32) (z / 2 ^ 32) := by
  obtain ⟨hd, hz⟩ := h
  refine ⟨?_, ?_⟩
  · rcases le_total lo 32 with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · obtain ⟨k, rfl⟩ := hd
      rw [show 2 ^ lo = 2 ^ 32 * 2 ^ (lo - 32) by rw [← pow_add]; congr 1; omega, mul_assoc,
        Nat.mul_div_cancel_left _ (by positivity)]
      exact Dvd.intro _ rfl
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **The halves of values in consecutive windows add without carries.** If 64-bit values lie in
consecutive windows, both the sum of their low halves and the sum of their high halves are below
`2³²`, and together they make the sum of the values. -/
theorem halves_of_windows {n : ℕ} {t y : ℕ → ℕ} (hmono : ∀ j < n, t j ≤ t (j + 1))
    (htop : t n ≤ 64) (hw : ∀ j < n, Window (t j) (t (j + 1)) (y j)) :
    ∑ j ∈ range n, y j % 2 ^ 32 < 2 ^ 32 ∧ ∑ j ∈ range n, y j / 2 ^ 32 < 2 ^ 32 ∧
      ∑ j ∈ range n, y j % 2 ^ 32 + 2 ^ 32 * ∑ j ∈ range n, y j / 2 ^ 32 = ∑ j ∈ range n, y j := by
  have h1 := sum_lt_of_windows (t := fun j => min (t j) 32) (z := fun j => y j % 2 ^ 32)
    (fun j hj => min_le_min_right _ (hmono j hj)) (fun j hj => window_mod (hw j hj))
  have h2 := sum_lt_of_windows (t := fun j => t j - 32) (z := fun j => y j / 2 ^ 32)
    (fun j hj => Nat.sub_le_sub_right (hmono j hj) _) (fun j hj => window_div (hw j hj))
  have p1 : 2 ^ min (t n) 32 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have p2 : 2 ^ (t n - 32) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have q1 : 0 < 2 ^ min (t 0) 32 := by positivity
  have q2 : 0 < 2 ^ (t 0 - 32) := by positivity
  refine ⟨by omega, by omega, ?_⟩
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => Nat.mod_add_div _ _

/-- **Floors of values whose low bits do not carry.** If the remainders of `x j` by `2^s` sum
below `2^s`, the floors by `2^s` sum to the floor of the sum. -/
theorem sum_div_of_lt {n s : ℕ} {x : ℕ → ℕ} (h : ∑ j ∈ range n, x j % 2 ^ s < 2 ^ s) :
    ∑ j ∈ range n, x j / 2 ^ s = (∑ j ∈ range n, x j) / 2 ^ s := by
  have e : ∑ j ∈ range n, x j =
      2 ^ s * ∑ j ∈ range n, x j / 2 ^ s + ∑ j ∈ range n, x j % 2 ^ s := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (Nat.div_add_mod _ _).symm
  rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]

/-- **Remainders of values that do not carry.** If the remainders of `x j` by `m` sum below `m`,
they sum to the remainder of the sum. -/
theorem sum_mod_of_lt {n m : ℕ} {x : ℕ → ℕ} (h : ∑ j ∈ range n, x j % m < m) :
    ∑ j ∈ range n, x j % m = (∑ j ∈ range n, x j) % m := by
  rw [Finset.sum_nat_mod, Nat.mod_eq_of_lt h]

/-- A 32-bit value sign-extended to 64 bits: itself, plus all ones above it if bit 31 is set. -/
def sextW (x : ℕ) : ℕ := if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32)

/-- **Sign extensions of parts.** If the parts `o j` of a 32-bit value lie in consecutive windows,
at most one has bit 31, so their sign extensions sum to the sign extension of their sum; their low
halves sum below `2³²`, and so do their high halves. -/
theorem sext_sum_of_windows {n : ℕ} {t o : ℕ → ℕ} (hmono : ∀ j < n, t j ≤ t (j + 1))
    (htop : t n ≤ 32) (hw : ∀ j < n, Window (t j) (t (j + 1)) (o j)) :
    ∑ j ∈ range n, sextW (o j) = sextW (∑ j ∈ range n, o j) ∧
      ∑ j ∈ range n, sextW (o j) % 2 ^ 32 < 2 ^ 32 ∧
      ∑ j ∈ range n, sextW (o j) / 2 ^ 32 % 2 ^ 32 < 2 ^ 32 := by
  have hmono' : ∀ j k, j ≤ k → k ≤ n → t j ≤ t k := by
    intro j k hjk hk
    induction k with
    | zero => rw [Nat.le_zero.1 hjk]
    | succ k ih =>
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (ih (by omega) (by omega)).trans (hmono k (by omega))
      · rw [show j = k + 1 by omega]
  have hlt : ∀ j < n, o j < 2 ^ 32 := fun j hj =>
    lt_of_lt_of_le (hw j hj).2 (Nat.pow_le_pow_right (by norm_num)
      ((hmono' (j + 1) n (by omega) le_rfl).trans htop))
  -- at most one part has bit 31: a later one would be a multiple of `2³²` below it
  have hone : ∀ j < n, ∀ k < n, 2 ^ 31 ≤ o j → 2 ^ 31 ≤ o k → j = k := by
    intro j hj k hk hoj hok
    by_contra hne
    wlog hjk : j < k generalizing j k
    · exact this k hk j hj hok hoj (Ne.symm hne) (by omega)
    have t1 : 32 ≤ t (j + 1) := by
      by_contra hc
      have : o j < 2 ^ 31 := lt_of_lt_of_le (hw j hj).2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have t2 : 32 ≤ t k := t1.trans (hmono' (j + 1) k (by omega) (by omega))
    have : 2 ^ 32 ∣ o k := (Nat.pow_dvd_pow 2 t2).trans (hw k hk).1
    have := hlt k hk
    have : o k = 0 := Nat.eq_zero_of_dvd_of_lt ‹_› ‹_›
    omega
  -- the sum has bit 31 exactly when one part does
  have hsum : ∑ j ∈ range n, o j < 2 ^ 32 := by
    have := sum_lt_of_windows hmono hw
    have : 2 ^ t n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) htop
    have : 0 < 2 ^ t 0 := by positivity
    omega
  have hiff : 2 ^ 31 ≤ ∑ j ∈ range n, o j ↔ ∃ j < n, 2 ^ 31 ≤ o j := by
    constructor
    · intro h
      by_contra hno
      push Not at hno
      have := sum_lt_of_windows (t := fun j => min (t j) 31) (z := o)
        (fun j hj => min_le_min_right _ (hmono j hj))
        (fun j hj => ⟨(Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (hw j hj).1,
          lt_min_iff.2 ⟨(hw j hj).2, hno j hj⟩ |> fun h => by
            rcases le_total (t (j + 1)) 31 with h' | h'
            · rw [min_eq_left h']; exact (hw j hj).2
            · rw [min_eq_right h']; exact hno j hj⟩)
      have : 2 ^ min (t n) 31 ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      have : 0 < 2 ^ min (t 0) 31 := by positivity
      omega
    · rintro ⟨j, hj, h⟩
      exact h.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hj))
  -- each sign extension is the part plus `2⁶⁴ - 2³²` if it has bit 31
  have e : ∀ j, sextW (o j) = o j + (if 2 ^ 31 ≤ o j then 2 ^ 64 - 2 ^ 32 else 0) := fun j => by
    unfold sextW; split_ifs <;> omega
  -- so a sum over the parts with bit 31 has at most one term, there exactly when the sum has it
  have hind : ∀ c : ℕ, ∑ j ∈ range n, (if 2 ^ 31 ≤ o j then c else 0) =
      if 2 ^ 31 ≤ ∑ j ∈ range n, o j then c else 0 := by
    intro c
    by_cases h : ∃ j < n, 2 ^ 31 ≤ o j
    · obtain ⟨j, hj, hoj⟩ := h
      rw [ite_eq_left (hiff.2 ⟨j, hj, hoj⟩),
        sum_eq_single_of_mem j (mem_range.2 hj)]
      · rw [ite_eq_left hoj]
      · intro k hk hkj
        rw [ite_eq_right (fun hok => hkj (hone k (mem_range.1 hk) j hj hok hoj))]
    · push Not at h
      rw [ite_eq_right (fun h' => by
        obtain ⟨j, hj, h''⟩ := hiff.1 h'; exact absurd (h j hj) (by omega))]
      exact sum_eq_zero fun j hj =>
        ite_eq_right (by have := h j (mem_range.1 hj); omega)
  have hlo : ∀ j < n, sextW (o j) % 2 ^ 32 = o j := fun j hj => by
    rw [e j]; have := hlt j hj; split_ifs <;> omega
  have hhi : ∀ j < n, sextW (o j) / 2 ^ 32 % 2 ^ 32 =
      if 2 ^ 31 ≤ o j then 2 ^ 32 - 1 else 0 := fun j hj => by
    rw [e j]; have := hlt j hj; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [e, sum_add_distrib, hind]
    unfold sextW; split_ifs <;> omega
  · rw [sum_congr rfl fun j hj => hlo j (mem_range.1 hj)]; exact hsum
  · rw [sum_congr rfl fun j hj => hhi j (mem_range.1 hj)]
    rw [hind]; split_ifs <;> omega

/-! ## From bitwise operations to arithmetic -/

/-- Setting bits above a value is adding them. -/
theorem or_eq_add_of_lt {i a b : ℕ} (hb : b < 2 ^ i) : 2 ^ i * a ||| b = 2 ^ i * a + b :=
  (Nat.two_pow_add_eq_or_of_lt hb a).symm

/-- Testing bit `n` with `&&&`. -/
theorem and_two_pow_ne_zero {x n : ℕ} : x &&& 2 ^ n ≠ 0 ↔ x / 2 ^ n % 2 = 1 := by
  constructor
  · intro h
    by_contra hb
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : n = i
    · subst hi
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [hb]
    · simp [hi]
  · intro h e
    have := congrArg (fun y => Nat.testBit y n) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, decide_true,
      Bool.and_true] at this
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simp [h] at this

end PilLean.Utils
