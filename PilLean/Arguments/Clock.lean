import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Ring

/-!
# A clock that does not repeat

A memory log is sorted by address, then by step; it checks only differences. Each access is at a
higher address than the one before it, or at the same address and a step at most `2³⁸` later, in a
field of `p` elements (`StepFollows`). Nothing bounds a step on its own, so a long enough run at one
address could climb around the field and come back to a step it already used.

Segments bound it: the log is cut into segments of at most `M` accesses, and each segment ends at a
step below `2³⁸`. Then no address repeats a step (`steps_distinct`), if `M · 2³⁹ + 2⁴⁰ < p`. Within a
segment a run climbs less than `M · 2³⁸`. Across the end of a segment the run carries on from a step
below `2³⁸`, and from there it stays below `2³⁸ + M · 2³⁸`. The steps of the run before the end of a
segment are below the step there, or, if the run climbed through `p` within its first segment,
above `p - M · 2³⁸`: either way not where the run goes next.
-/

namespace PilLean

variable {p : ℕ}

/-- `y` may follow `x` in the log: at a higher address, or at the same address and a step
`δ + 1` later, with `δ < 2³⁸`. -/
def StepFollows (x y : ℕ × ZMod p) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ ∃ δ : ℕ, δ < 2 ^ 38 ∧ y.2 = x.2 + (δ : ZMod p) + 1)

/-- Two accesses at the same address are at distinct steps. -/
def DistinctSteps (x y : ℕ × ZMod p) : Prop := x.1 = y.1 → x.2 ≠ y.2

/-- Where the clock stands, after the accesses `P` and then `y`: its steps are distinct per
address, `y` has the highest address, and the run at the address of `y` since the last end of a
segment, `k` accesses long, climbed `c ≤ k · 2³⁸`. If the run crossed the end of a segment
(`crossed`), `y` is below `2³⁸ + c` and the earlier steps at its address are below it or above
`p - M · 2³⁸`; if not, they are `y` less at most `c`. -/
def ClockInv (M : ℕ) (P : List (ℕ × ZMod p)) (y : ℕ × ZMod p) (c k : ℕ) (crossed : Bool) :
    Prop :=
  (P ++ [y]).Pairwise DistinctSteps ∧ (∀ x ∈ P, x.1 ≤ y.1) ∧ c ≤ k * 2 ^ 38 ∧
  (crossed = true → y.2.val < 2 ^ 38 + c ∧
    ∀ x ∈ P, x.1 = y.1 → x.2.val < y.2.val ∨ p - M * 2 ^ 38 ≤ x.2.val) ∧
  (crossed = false → ∀ x ∈ P, x.1 = y.1 → ∃ e : ℕ, 0 < e ∧ e ≤ c ∧ x.2 = y.2 - (e : ZMod p))

/-- The value of `a - e`, for `e < p`: `a - e` if that is a number, and `p + a - e` otherwise. -/
theorem val_sub_natCast [NeZero p] (a : ZMod p) {e : ℕ} (he : e < p) :
    (e ≤ a.val ∧ (a - (e : ZMod p)).val = a.val - e) ∨
      (a.val < e ∧ (a - (e : ZMod p)).val = p + a.val - e) := by
  have ha := ZMod.val_lt a
  have h : a - (e : ZMod p) = ((a.val + p - e : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  rw [h, ZMod.val_natCast]
  by_cases hle : e ≤ a.val
  · left
    refine ⟨hle, ?_⟩
    rw [show a.val + p - e = (a.val - e) + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · right
    exact ⟨by omega, by rw [show a.val + p - e = p + a.val - e by omega]; exact Nat.mod_eq_of_lt (by omega)⟩

/-- The value of `a + n`, for `a.val + n < p`. -/
theorem val_add_natCast [NeZero p] (a : ZMod p) {n : ℕ} (h : a.val + n < p) :
    (a + (n : ZMod p)).val = a.val + n := by
  rw [show a + (n : ZMod p) = ((a.val + n : ℕ) : ZMod p) by push_cast; simp, ZMod.val_natCast,
    Nat.mod_eq_of_lt h]

/-- The first access: nothing before it. -/
theorem ClockInv.start (M : ℕ) (y : ℕ × ZMod p) : ClockInv M [] y 0 0 false := by
  simp [ClockInv]

/-- **One more access.** -/
theorem ClockInv.next [NeZero p] {M : ℕ} (hp : M * 2 ^ 39 + 2 ^ 40 < p) {P : List (ℕ × ZMod p)}
    {y z : ℕ × ZMod p} {c k : ℕ} {b : Bool} (h : ClockInv M P y c k b) (hk : k + 1 ≤ M)
    (hf : StepFollows y z) :
    ∃ c' b', ClockInv M (P ++ [y]) z c' (k + 1) b' := by
  obtain ⟨hpw, hle, hc, hT, hF⟩ := h
  have hkM : k * 2 ^ 38 ≤ M * 2 ^ 38 := Nat.mul_le_mul_right _ (by omega)
  have hk1M : (k + 1) * 2 ^ 38 ≤ M * 2 ^ 38 := Nat.mul_le_mul_right _ hk
  rcases hf with hlt | ⟨heq, δ, hδ, hz⟩
  · -- a higher address: a new run
    refine ⟨0, false, ?_, fun x hx => ?_, by omega, by simp, fun _ x hx hxz => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw, by simp, fun x hx z' hz' hxz => ?_⟩
      simp only [List.mem_singleton] at hz'
      subst hz'
      rcases List.mem_append.1 hx with hx | hx
      · have := hle x hx; omega
      · simp only [List.mem_singleton] at hx; subst hx; omega
    · rcases List.mem_append.1 hx with hx | hx
      · have := hle x hx; omega
      · simp only [List.mem_singleton] at hx; subst hx; omega
    · exfalso
      rcases List.mem_append.1 hx with hx | hx
      · have := hle x hx; omega
      · simp only [List.mem_singleton] at hx; subst hx; omega
  · -- the same address, `δ + 1` later
    have hle' : ∀ x ∈ P ++ [y], x.1 ≤ z.1 := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := hle x hx; omega
      · simp only [List.mem_singleton] at hx; subst hx; omega
    cases b
    · -- not crossed: every earlier step at the address is `z` less at most `c + δ + 1`
      have back : ∀ x ∈ P ++ [y], x.1 = z.1 →
          ∃ e : ℕ, 0 < e ∧ e ≤ c + δ + 1 ∧ x.2 = z.2 - (e : ZMod p) := by
        intro x hx hxz
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨e, he, hec, hxe⟩ := hF rfl x hx (hxz.trans heq.symm)
          refine ⟨e + δ + 1, by omega, by omega, ?_⟩
          rw [hxe, hz]; push_cast; ring
        · simp only [List.mem_singleton] at hx; subst hx
          refine ⟨δ + 1, by omega, by omega, ?_⟩
          rw [hz]; push_cast; ring
      refine ⟨c + δ + 1, false, ?_, fun x hx => hle' x hx, by omega, by simp, fun _ => back⟩
      rw [List.pairwise_append]
      refine ⟨hpw, by simp, fun x hx z' hz' hxz e => ?_⟩
      simp only [List.mem_singleton] at hz'
      subst hz'
      obtain ⟨e', he', hec, hxe⟩ := back x hx hxz
      rw [e, eq_comm, sub_eq_self, ← Nat.cast_zero, ZMod.natCast_eq_natCast_iff',
        Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hxe
      omega
    · -- crossed: steps are numbers, and the run stays below the steps before its first end
      obtain ⟨hy, hold⟩ := hT rfl
      have hzv : z.2.val = y.2.val + δ + 1 := by
        rw [hz, add_assoc, ← Nat.cast_one, ← Nat.cast_add]
        exact val_add_natCast _ (by omega)
      have fwd : ∀ x ∈ P ++ [y], x.1 = z.1 → x.2.val < z.2.val ∨ p - M * 2 ^ 38 ≤ x.2.val := by
        intro x hx hxz
        rcases List.mem_append.1 hx with hx | hx
        · rcases hold x hx (hxz.trans heq.symm) with h | h
          · exact .inl (by omega)
          · exact .inr h
        · simp only [List.mem_singleton] at hx; subst hx; exact .inl (by omega)
      refine ⟨c + δ + 1, true, ?_, fun x hx => hle' x hx, by omega,
        fun _ => ⟨by omega, fwd⟩, by simp⟩
      rw [List.pairwise_append]
      refine ⟨hpw, by simp, fun x hx z' hz' hxz e => ?_⟩
      simp only [List.mem_singleton] at hz'
      subst hz'
      rcases fwd x hx hxz with h | h <;> rw [e] at h <;> omega

/-- **The end of a segment**, at a step below `2³⁸`: the run there has crossed it. -/
theorem ClockInv.cross [NeZero p] {M : ℕ} (hp : M * 2 ^ 39 + 2 ^ 40 < p) {P : List (ℕ × ZMod p)}
    {y : ℕ × ZMod p} {c k : ℕ} {b : Bool} (h : ClockInv M P y c k b) (hk : k ≤ M)
    (hy : y.2.val < 2 ^ 38) : ClockInv M P y 0 0 true := by
  obtain ⟨hpw, hle, hc, hT, hF⟩ := h
  have hkM : k * 2 ^ 38 ≤ M * 2 ^ 38 := Nat.mul_le_mul_right _ hk
  refine ⟨hpw, hle, le_rfl, fun _ => ⟨by omega, fun x hx hxy => ?_⟩, by simp⟩
  cases b
  · obtain ⟨e, he, hec, hxe⟩ := hF rfl x hx hxy
    rw [hxe]
    rcases val_sub_natCast y.2 (show e < p by omega) with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rw [h] <;> omega
  · exact (hT rfl).2 x hx hxy

/-- A run of accesses within a segment of at most `M`. -/
theorem ClockInv.run [NeZero p] {M : ℕ} (hp : M * 2 ^ 39 + 2 ^ 40 < p) :
    ∀ (seg P : List (ℕ × ZMod p)) (y : ℕ × ZMod p) (c k : ℕ) (b : Bool), ClockInv M P y c k b →
      k + seg.length ≤ M → (y :: seg).IsChain StepFollows →
      ∃ P' z c' k' b', P' ++ [z] = P ++ y :: seg ∧ (y :: seg).getLast? = some z ∧ k' ≤ M ∧
        ClockInv M P' z c' k' b' := by
  intro seg
  induction seg with
  | nil => intro P y c k b h hk _; exact ⟨P, y, c, k, b, rfl, rfl, by simpa using hk, h⟩
  | cons z seg ih =>
    intro P y c k b h hk hc
    obtain ⟨hyz, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨c', b', h'⟩ := h.next hp (by simp at hk; omega) hyz
    obtain ⟨P', z', c'', k', b'', e, hl, hk', h''⟩ :=
      ih (P ++ [y]) z c' (k + 1) b' h' (by simp at hk ⊢; omega) hc'
    exact ⟨P', z', c'', k', b'', by simpa using e, by simpa [List.getLast?_cons_cons] using hl,
      hk', h''⟩

/-- Segments after the end of one, from a crossed run. -/
theorem ClockInv.segs [NeZero p] {M : ℕ} (hp : M * 2 ^ 39 + 2 ^ 40 < p) :
    ∀ (S : List (List (ℕ × ZMod p))), (∀ seg ∈ S, seg.length ≤ M) →
      (∀ seg ∈ S, ∀ e ∈ seg.getLast?, e.2.val < 2 ^ 38) →
      ∀ (P : List (ℕ × ZMod p)) (y : ℕ × ZMod p), ClockInv M P y 0 0 true →
      (y :: S.flatten).IsChain StepFollows → (P ++ y :: S.flatten).Pairwise DistinctSteps := by
  intro S
  induction S with
  | nil => intro _ _ P y h _; simpa using h.1
  | cons seg S ih =>
    intro hlen hlast P y h hc
    have hlenS := fun s hs => hlen s (List.mem_cons_of_mem _ hs)
    have hlastS := fun s hs => hlast s (List.mem_cons_of_mem _ hs)
    cases seg with
    | nil => simpa using ih hlenS hlastS P y h (by simpa using hc)
    | cons z rest =>
      rw [List.flatten_cons, ← List.cons_append, List.isChain_append] at hc
      obtain ⟨c1, c2, link⟩ := hc
      obtain ⟨P', z', c', k', b', e, hl, hk', h'⟩ :=
        h.run hp (z :: rest) P y 0 0 true (by simpa using hlen _ (List.mem_cons_self ..)) c1
      have hz' : (z :: rest).getLast? = some z' := by simpa [List.getLast?_cons_cons] using hl
      have hcross := h'.cross hp hk' (hlast _ (List.mem_cons_self ..) z' (by simpa using hz'))
      have := ih hlenS hlastS P' z' hcross (List.IsChain.cons c2 (link z' (by simpa using hl)))
      rw [List.flatten_cons]
      have e' : P ++ y :: (z :: rest ++ S.flatten) = P' ++ z' :: S.flatten := by
        rw [← List.singleton_append (l := S.flatten), ← List.append_assoc, e]; simp
      rwa [e']

/-- **No address repeats a step.** In a log cut into segments of at most `M` accesses, each ending
at a step below `2³⁸`, where each access may follow the one before it, two accesses at the same
address are at distinct steps, if `M · 2³⁹ + 2⁴⁰ < p`. -/
theorem steps_distinct [NeZero p] {M : ℕ} (hp : M * 2 ^ 39 + 2 ^ 40 < p) :
    ∀ (S : List (List (ℕ × ZMod p))), (∀ seg ∈ S, seg.length ≤ M) →
      (∀ seg ∈ S, ∀ e ∈ seg.getLast?, e.2.val < 2 ^ 38) →
      S.flatten.IsChain StepFollows → S.flatten.Pairwise DistinctSteps := by
  intro S
  induction S with
  | nil => intros; simp
  | cons seg S ih =>
    intro hlen hlast hc
    have hlenS := fun s hs => hlen s (List.mem_cons_of_mem _ hs)
    have hlastS := fun s hs => hlast s (List.mem_cons_of_mem _ hs)
    cases seg with
    | nil => simpa using ih hlenS hlastS (by simpa using hc)
    | cons z rest =>
      -- the first access starts the clock, and the rest of its segment is the first run
      rw [List.flatten_cons, List.cons_append, ← List.cons_append, List.isChain_append] at hc
      obtain ⟨c1, c2, link⟩ := hc
      have hl0 := hlen _ (List.mem_cons_self ..)
      simp only [List.length_cons] at hl0
      obtain ⟨P', z', c', k', b', e, hl, hk', h'⟩ :=
        (ClockInv.start M z).run hp rest [] z 0 0 false (by omega) c1
      have hcross := h'.cross hp hk' (hlast _ (List.mem_cons_self ..) z' (by simpa using hl))
      have := ClockInv.segs hp S hlenS hlastS P' z' hcross
        (List.IsChain.cons c2 (link z' (by simpa using hl)))
      rw [List.flatten_cons]
      have e' : z :: rest ++ S.flatten = P' ++ z' :: S.flatten := by
        rw [← List.singleton_append (l := S.flatten), ← List.append_assoc, e]; simp
      rwa [e']

end PilLean
