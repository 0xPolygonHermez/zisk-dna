import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Zisk.OperationChannel

/-!
# Division, on magnitudes

What a division row of Arith computes, on numbers. A row holds the quotient `a`, the divisor `b`,
the dividend `c` and the remainder `d` as `w`-bit values, each with a sign flag. Read as magnitudes
(`mag`), its chunk equations say `|a| · |b| + |d| = |c|`, and Binary's comparison says
`|d| < |b|`: so `|a|` and `|d|` are the quotient and the remainder of `|c|` by `|b|`
(`mag_div`). Their signs then make them the truncated quotient and remainder ZisK computes
(`tdiv_signs`, `tmod_signs`), written back in two's complement (`toUnsignedW_mag`).
-/

namespace Zisk.Arith

open PilLean.Utils

/-- The magnitude of a value `x` below `W` whose sign is `n`: `x`, or `W - x` if it is negative. -/
def mag (W x n : ℕ) : ℕ := if n = 1 then W - x else x

/-- If `q · m + r = n` with `r < m`, then `q` and `r` are the quotient and the remainder of `n`
by `m`. -/
theorem mag_div {Q M R N : ℕ} (h : Q * M + R = N) (hR : R < M) : Q = N / M ∧ R = N % M := by
  have hM : 0 < M := by omega
  obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := N) (d := Q) (c := R) hM).2 ⟨by rw [← h]; ring, hR⟩
  exact ⟨h1.symm, h2.symm⟩

/-- A value read as signed is its sign times its magnitude, when its sign is its top bit. -/
theorem toSignedW_mag {w x n : ℕ} (hx : x < 2 ^ w) (hn : n ≤ 1)
    (h : n = 1 ↔ 2 ^ (w - 1) ≤ x) :
    toSignedW w x = (1 - 2 * (n : ℤ)) * mag (2 ^ w) x n := by
  unfold toSignedW mag
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · have hlt : x < 2 ^ (w - 1) := by by_contra h'; exact absurd (h.2 (by omega)) (by omega)
    simp only [show ¬ (0 : ℕ) = 1 by omega, ite_false, Nat.cast_zero, mul_zero, sub_zero, one_mul,
      hlt, ite_true]
  · have hlt : ¬ x < 2 ^ (w - 1) := by have := h.1 rfl; omega
    simp only [ite_true, Nat.cast_one, hlt, ite_false]
    rw [Nat.cast_sub hx.le]
    push_cast; ring

/-- The truncated quotient of signed magnitudes: the product of the signs, times the quotient of
the magnitudes. -/
theorem tdiv_signs {s t : ℕ} (hs : s ≤ 1) (ht : t ≤ 1) (N M : ℕ) :
    ((1 - 2 * (s : ℤ)) * N).tdiv ((1 - 2 * (t : ℤ)) * M) =
      (1 - 2 * (s : ℤ)) * (1 - 2 * (t : ℤ)) * ((N / M : ℕ) : ℤ) := by
  interval_cases s <;> interval_cases t <;>
    simp [Int.tdiv_neg, Int.neg_tdiv]

/-- The truncated remainder of signed magnitudes: the sign of the dividend, times the remainder of
the magnitudes. -/
theorem tmod_signs {s t : ℕ} (hs : s ≤ 1) (ht : t ≤ 1) (N M : ℕ) :
    ((1 - 2 * (s : ℤ)) * N).tmod ((1 - 2 * (t : ℤ)) * M) = (1 - 2 * (s : ℤ)) * ((N % M : ℕ) : ℤ) := by
  interval_cases s <;> interval_cases t <;>
    simp [Int.tmod_neg, Int.neg_tmod, ← Int.ofNat_tmod]

/-- A value is its sign times its magnitude, written back in two's complement. -/
theorem toUnsignedW_mag {w x n : ℕ} (hx : x < 2 ^ w) (hn : n ≤ 1) :
    toUnsignedW w ((1 - 2 * (n : ℤ)) * mag (2 ^ w) x n) = x := by
  unfold toUnsignedW mag
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · simp only [show ¬ (0 : ℕ) = 1 by omega, ite_false, Nat.cast_zero, mul_zero, sub_zero, one_mul]
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)]
    simp
  · simp only [ite_true, Nat.cast_one]
    rw [Nat.cast_sub hx.le]
    push_cast
    rw [show (-1 : ℤ) * (2 ^ w - x) = x + 2 ^ w * (-1) by ring,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)]
    simp

/-- A magnitude is below `W`, or `W` itself for a negative `0`. -/
theorem mag_le {W x n : ℕ} (hx : x < W) : mag W x n ≤ W := by
  unfold mag; split_ifs <;> omega

/-- A value of magnitude 0 is 0. -/
theorem eq_zero_of_mag {W x n : ℕ} (hx : x < W) (h : mag W x n = 0) : x = 0 := by
  unfold mag at h; split_ifs at h <;> omega

/-- **The signed quotient.** If the magnitude of the quotient is the quotient of the magnitudes,
and its sign is the product of the signs of the dividend and the divisor (unless it is 0, or the
quotient `2ʷ⁻¹` of `MIN / -1`, whose sign wraps around), then it is the truncated quotient ZisK
computes, in two's complement. -/
theorem quot_signed {w A B C na nb np : ℕ} (hA : A < 2 ^ w) (hB : B < 2 ^ w) (hC : C < 2 ^ w)
    (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1)
    (sB : nb = 1 ↔ 2 ^ (w - 1) ≤ B) (sC : np = 1 ↔ 2 ^ (w - 1) ≤ C)
    (hq : mag (2 ^ w) A na = mag (2 ^ w) C np / mag (2 ^ w) B nb)
    (hsign : mag (2 ^ w) A na = 0 ∨ na = (if np = nb then 0 else 1) ∨
      (2 * mag (2 ^ w) A na = 2 ^ w ∧ na = 1 ∧ np = nb)) :
    A = toUnsignedW w ((toSignedW w C).tdiv (toSignedW w B)) := by
  rw [toSignedW_mag hC hnp sC, toSignedW_mag hB hnb sB, tdiv_signs hnp hnb, ← hq]
  rcases hsign with h0 | hs | ⟨hw, h1, he⟩
  · -- a zero quotient
    rw [h0, eq_zero_of_mag hA h0]
    simp [toUnsignedW]
  · -- the product of the signs
    rw [show (1 - 2 * (np : ℤ)) * (1 - 2 * (nb : ℤ)) = 1 - 2 * (na : ℤ) by
      rw [hs]; interval_cases np <;> interval_cases nb <;> simp]
    exact (toUnsignedW_mag hA hna).symm
  · -- `MIN / -1`: the quotient `2ʷ⁻¹` is its own negation
    subst h1 he
    have hm : (1 - 2 * (np : ℤ)) * (1 - 2 * (np : ℤ)) = 1 := by interval_cases np <;> simp
    rw [hm, one_mul]
    unfold mag at hw ⊢
    simp only [ite_true] at hw ⊢
    unfold toUnsignedW
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show 2 ^ w - A < 2 ^ w by omega))]
    simp only [Int.toNat_natCast]
    omega

/-- **The signed remainder.** If the magnitude of the remainder is the remainder of the
magnitudes, and its sign is that of the dividend (unless it is 0), then it is the truncated
remainder ZisK computes, in two's complement. -/
theorem rem_signed {w B C D nb np nr : ℕ} (hB : B < 2 ^ w) (hC : C < 2 ^ w) (hD : D < 2 ^ w)
    (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1)
    (sB : nb = 1 ↔ 2 ^ (w - 1) ≤ B) (sC : np = 1 ↔ 2 ^ (w - 1) ≤ C)
    (hr : mag (2 ^ w) D nr = mag (2 ^ w) C np % mag (2 ^ w) B nb)
    (hsign : mag (2 ^ w) D nr = 0 ∨ nr = np) :
    D = toUnsignedW w ((toSignedW w C).tmod (toSignedW w B)) := by
  rw [toSignedW_mag hC hnp sC, toSignedW_mag hB hnb sB, tmod_signs hnp hnb, ← hr]
  rcases hsign with h0 | rfl
  · rw [h0, eq_zero_of_mag hD h0]
    simp [toUnsignedW]
  · exact (toUnsignedW_mag hD hnr).symm

/-- A magnitude, on integers: `x`, or `W - x` if negative. -/
theorem mag_int {W x n : ℕ} (hx : x < W) (hn : n ≤ 1) :
    (mag W x n : ℤ) = (1 - 2 * (n : ℤ)) * x + W * n := by
  unfold mag
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · simp
  · simp only [ite_true, Nat.cast_one]; rw [Nat.cast_sub hx.le]; ring

/-- **The 64-bit division identity, on magnitudes.** The chunk equations of a 64-bit division row,
summed (`|a| · |b| - |c| + |d| = 0` written out with the signs), say that the magnitude of the
dividend is the magnitude of the quotient times that of the divisor, plus that of the remainder. -/
theorem mag_identity64 {A B C D na nb np nr : ℕ} (hA : A < 2 ^ 64) (hB : B < 2 ^ 64)
    (hC : C < 2 ^ 64) (hD : D < 2 ^ 64) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * A * B +
        2 ^ 64 * ((nb : ℤ) * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 128 * (na * nb) -
        (1 - 2 * (np : ℤ)) * C + (1 - 2 * (nr : ℤ)) * D + 2 ^ 64 * ((nr : ℤ) - np) = 0) :
    mag (2 ^ 64) A na * mag (2 ^ 64) B nb + mag (2 ^ 64) D nr = mag (2 ^ 64) C np := by
  have e : ((mag (2 ^ 64) A na * mag (2 ^ 64) B nb + mag (2 ^ 64) D nr : ℕ) : ℤ) =
      (mag (2 ^ 64) C np : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [mag_int hA hna, mag_int hB hnb, mag_int hC hnp, mag_int hD hnr]
    interval_cases na <;> interval_cases nb <;> interval_cases np <;> interval_cases nr <;>
      (push_cast at h ⊢; linarith)
  exact_mod_cast e

/-- **The 32-bit division identity, on magnitudes.** The same as `mag_identity64`, on 32-bit
values. -/
theorem mag_identity32 {A B C D na nb np nr : ℕ} (hA : A < 2 ^ 32) (hB : B < 2 ^ 32)
    (hC : C < 2 ^ 32) (hD : D < 2 ^ 32) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * A * B +
        2 ^ 32 * ((nb : ℤ) * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 64 * (na * nb) -
        (1 - 2 * (np : ℤ)) * C + (1 - 2 * (nr : ℤ)) * D + 2 ^ 32 * ((nr : ℤ) - np) = 0) :
    mag (2 ^ 32) A na * mag (2 ^ 32) B nb + mag (2 ^ 32) D nr = mag (2 ^ 32) C np := by
  have e : ((mag (2 ^ 32) A na * mag (2 ^ 32) B nb + mag (2 ^ 32) D nr : ℕ) : ℤ) =
      (mag (2 ^ 32) C np : ℕ) := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [mag_int hA hna, mag_int hB hnb, mag_int hC hnp, mag_int hD hnr]
    interval_cases na <;> interval_cases nb <;> interval_cases np <;> interval_cases nr <;>
      (push_cast at h ⊢; linarith)
  exact_mod_cast e

/-! ## The remainder check -/

/-- The comparison that checks `|d| < |b|`, by the signs of the remainder and the divisor:
`LTU` for both non-negative, `LT_ABS_NP` and `LT_ABS_PN` for one negative, `GT` for both. -/
def cmpOp (nr nb : ℕ) : ℕ :=
  if nr = 0 then (if nb = 0 then OP_LTU else OP_LT_ABS_PN)
  else (if nb = 0 then OP_LT_ABS_NP else OP_GT)

/-- The comparison is one of Binary's 64-bit operations. -/
theorem cmpOp_mem {nr nb : ℕ} : cmpOp nr nb ∈ aluOps ∧ cmpOp nr nb ∈ cmpOps := by
  unfold cmpOp; split_ifs <;> decide

/-- **The 64-bit remainder check.** The comparison of a remainder `d` with a divisor `b`, chosen by
their signs, holds exactly when `|d| < |b|`. -/
theorem lt_mag64 {D B nr nb : ℕ} (hD : D < 2 ^ 64) (hB : B < 2 ^ 64) (hnr : nr ≤ 1) (hnb : nb ≤ 1)
    (sD : nr = 1 → 2 ^ 63 ≤ D) (sB : nb = 1 → 2 ^ 63 ≤ B)
    (h : aluResult 64 (cmpOp nr nb) D B = 1) : mag (2 ^ 64) D nr < mag (2 ^ 64) B nb := by
  unfold mag
  interval_cases nr <;> interval_cases nb <;>
    simp [cmpOp, aluResult, opcodes, toSignedW] at h ⊢ <;> (try split_ifs at h) <;>
    omega

/-- **The 32-bit remainder check.** On a 32-bit division, the comparison reads the remainder and
the divisor sign-extended to 64 bits, `d + 2³² · nr · (2³² - 1)` and the same for `b`, and holds
exactly when `|d| < |b|` on 32 bits. -/
theorem lt_mag32 {D B nr nb : ℕ} (hD : D < 2 ^ 32) (hB : B < 2 ^ 32) (hnr : nr ≤ 1) (hnb : nb ≤ 1)
    (sD : nr = 1 → 2 ^ 31 ≤ D) (sB : nb = 1 → 2 ^ 31 ≤ B)
    (h : aluResult 64 (cmpOp nr nb) (D + 2 ^ 32 * (nr * (2 ^ 32 - 1)))
      (B + 2 ^ 32 * (nb * (2 ^ 32 - 1))) = 1) :
    mag (2 ^ 32) D nr < mag (2 ^ 32) B nb := by
  unfold mag
  interval_cases nr <;> interval_cases nb <;>
    simp [cmpOp, aluResult, opcodes, toSignedW] at h ⊢ <;> (try split_ifs at h) <;>
    omega

/-! ## What a division row computes -/

/-- The magnitudes of a 64-bit division: `|a|` and `|d|` are the quotient and the remainder of
`|c|` by `|b|`, from the chunk equations and the remainder check. -/
theorem div_core64 {A B C D na nb np nr : ℕ} (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) (hC : C < 2 ^ 64)
    (hD : D < 2 ^ 64) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1)
    (sD : nr = 1 → 2 ^ 63 ≤ D) (sB : nb = 1 → 2 ^ 63 ≤ B)
    (hlt : aluResult 64 (cmpOp nr nb) D B = 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * A * B +
        2 ^ 64 * ((nb : ℤ) * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 128 * (na * nb) -
        (1 - 2 * (np : ℤ)) * C + (1 - 2 * (nr : ℤ)) * D + 2 ^ 64 * ((nr : ℤ) - np) = 0) :
    mag (2 ^ 64) A na = mag (2 ^ 64) C np / mag (2 ^ 64) B nb ∧
      mag (2 ^ 64) D nr = mag (2 ^ 64) C np % mag (2 ^ 64) B nb :=
  mag_div (mag_identity64 hA hB hC hD hna hnb hnp hnr h) (lt_mag64 hD hB hnr hnb sD sB hlt)

/-- The magnitudes of a 32-bit division: `|a|` and `|d|` are the quotient and the remainder of
`|c|` by `|b|`, on 32 bits. -/
theorem div_core32 {A B C D na nb np nr : ℕ} (hA : A < 2 ^ 32) (hB : B < 2 ^ 32) (hC : C < 2 ^ 32)
    (hD : D < 2 ^ 32) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1)
    (sD : nr = 1 → 2 ^ 31 ≤ D) (sB : nb = 1 → 2 ^ 31 ≤ B)
    (hlt : aluResult 64 (cmpOp nr nb) (D + 2 ^ 32 * (nr * (2 ^ 32 - 1)))
      (B + 2 ^ 32 * (nb * (2 ^ 32 - 1))) = 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * A * B +
        2 ^ 32 * ((nb : ℤ) * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 64 * (na * nb) -
        (1 - 2 * (np : ℤ)) * C + (1 - 2 * (nr : ℤ)) * D + 2 ^ 32 * ((nr : ℤ) - np) = 0) :
    mag (2 ^ 32) A na = mag (2 ^ 32) C np / mag (2 ^ 32) B nb ∧
      mag (2 ^ 32) D nr = mag (2 ^ 32) C np % mag (2 ^ 32) B nb :=
  mag_div (mag_identity32 hA hB hC hD hna hnb hnp hnr h) (lt_mag32 hD hB hnr hnb sD sB hlt)

/-- `sext32` of a 32-bit value is the value plus all ones above it, if its top bit is set. -/
theorem sext32_of_bit {x s : ℕ} (hx : x < 2 ^ 32) (hs : s ≤ 1) (h : s = 1 ↔ 2 ^ 31 ≤ x) :
    x + 2 ^ 32 * (s * (2 ^ 32 - 1)) = sext32 x := by
  unfold sext32
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega)]; norm_num

/-- **A 64-bit division row.** Given what a row of the table says of a 64-bit division and its
flags, what the constraints say of a division by zero, of `MIN / -1`, of a non-zero divisor and of
a zero quotient or remainder, the remainder check and the chunk equations, the result the row puts
on the bus (the quotient `a` or the remainder `d`) is what ZisK computes on the dividend `c` and
the divisor `b`, and its flag says whether it divides by zero. -/
theorem div_result64 {op na nb np nr md dz dov rz remz A B C D : ℕ}
    (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) (hC : C < 2 ^ 64) (hD : D < 2 ^ 64)
    (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1) (hdz : dz ≤ 1) (hdov : dov ≤ 1)
    (hrz : rz ≤ 1) (hremz : remz ≤ 1)
    -- what the table says
    (hop : op = OP_DIVU ∨ op = OP_REMU ∨ op = OP_DIV ∨ op = OP_REM)
    (tMd : md = 1 ↔ (op = OP_DIVU ∨ op = OP_DIV))
    (tU : op = OP_DIVU ∨ op = OP_REMU → na = 0 ∧ nb = 0 ∧ np = 0 ∧ nr = 0 ∧ dov = 0)
    (tDz : dz = 1 → nb = 0 ∧ np = nr)
    (tDov : dov = 1 → na = 1 ∧ nb = 1 ∧ np = 1 ∧ nr = 0 ∧ remz = 1 ∧ dz = 0)
    (tNorm : dz = 0 → dov = 0 → (na = 1 ↔ (np ≠ nb ∧ rz = 0)) ∧ (nr = 1 ↔ (np = 1 ∧ remz = 0)))
    (tRz : rz = 1 → na = 0) (tRemz : remz = 1 → nr = 0)
    (sgn : op = OP_DIV ∨ op = OP_REM → (na = 1 ↔ 2 ^ 63 ≤ A) ∧ (nb = 1 ↔ 2 ^ 63 ≤ B) ∧
      (np = 1 ↔ 2 ^ 63 ≤ C) ∧ (nr = 1 ↔ 2 ^ 63 ≤ D))
    -- what the constraints say
    (cDz : dz = 1 → B = 0 ∧ A = 2 ^ 64 - 1) (cDov : dov = 1 → B = 2 ^ 64 - 1 ∧ C = 2 ^ 63)
    (cB : dz = 0 → B ≠ 0) (cRz : rz = 1 → A = 0) (cRemz : remz = 1 → D = 0)
    -- the remainder check, and the chunk equations
    (hlt : dz = 0 → aluResult 64 (cmpOp nr nb) D B = 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * A * B +
        2 ^ 64 * ((nb : ℤ) * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 128 * (na * nb) -
        (1 - 2 * (np : ℤ)) * C + (1 - 2 * (nr : ℤ)) * D + 2 ^ 64 * ((nr : ℤ) - np) = 0) :
    (if md = 1 then A else D) = divResult op C B ∧ dz = divFlag op B := by
  have hflag : dz = divFlag op B := by
    unfold divFlag
    rw [ite_eq_left (by rcases hop with h | h | h | h <;> simp [h])]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdz with h0 | h1
    · rw [ite_eq_right (cB h0)]; exact h0
    · rw [ite_eq_left (cDz h1).1]; exact h1
  refine ⟨?_, hflag⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdz with h0 | h1
  · -- a non-zero divisor: the magnitudes divide
    have hB0 := cB h0
    -- the signs are the top bits, for the signed divisions; there are none for the others
    have sD : nr = 1 → 2 ^ 63 ≤ D := fun hn => by
      rcases hop with rfl | rfl | rfl | rfl
      · exact absurd hn (by rw [(tU (.inl rfl)).2.2.2.1]; omega)
      · exact absurd hn (by rw [(tU (.inr rfl)).2.2.2.1]; omega)
      · exact ((sgn (.inl rfl)).2.2.2).1 hn
      · exact ((sgn (.inr rfl)).2.2.2).1 hn
    have sB : nb = 1 → 2 ^ 63 ≤ B := fun hn => by
      rcases hop with rfl | rfl | rfl | rfl
      · exact absurd hn (by rw [(tU (.inl rfl)).2.1]; omega)
      · exact absurd hn (by rw [(tU (.inr rfl)).2.1]; omega)
      · exact ((sgn (.inl rfl)).2.1).1 hn
      · exact ((sgn (.inr rfl)).2.1).1 hn
    obtain ⟨eq, er⟩ := div_core64 hA hB hC hD hna hnb hnp hnr sD sB (hlt h0) h
    rcases hop with rfl | rfl | rfl | rfl
    · -- `DIVU`
      obtain ⟨-, -, -, -, -⟩ := tU (.inl rfl)
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := tU (.inl rfl)
      simp only [mag, show ¬ (0 : ℕ) = 1 by omega, ite_false] at eq
      rw [ite_eq_left (tMd.2 (.inl rfl)), eq]
      simp [divResult, hB0]
    · -- `REMU`
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := tU (.inr rfl)
      simp only [mag, show ¬ (0 : ℕ) = 1 by omega, ite_false] at er
      rw [ite_eq_right (by rw [tMd]; decide), er]
      simp [divResult, opcodes, hB0]
    · -- `DIV`: the truncated quotient
      obtain ⟨sa, sb, sc, -⟩ := sgn (.inl rfl)
      rw [ite_eq_left (tMd.2 (.inr rfl))]
      have q := quot_signed (w := 64) hA hB hC hna hnb hnp sb sc eq (by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdov with hv0 | hv1
        · -- not `MIN / -1`: the sign of the quotient is the product of the signs, unless it is 0
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hrz with hz0 | hz1
          · right; left
            have := (tNorm h0 hv0).1
            split_ifs with he <;> omega
          · left; rw [cRz hz1, tRz hz1]; simp [mag]
        · -- `MIN / -1`: the quotient `2⁶³`
          right; right
          obtain ⟨ra, rb, rp, -, -, -⟩ := tDov hv1
          obtain ⟨eB, eC⟩ := cDov hv1
          refine ⟨?_, ra, by rw [rp, rb]⟩
          rw [eq]; subst eB eC; subst rp rb; simp [mag])
      rw [q, toSignedW_64]
      simp [divResult, opcodes, hB0]
    · -- `REM`: the truncated remainder
      obtain ⟨-, sb, sc, -⟩ := sgn (.inr rfl)
      rw [ite_eq_right (by rw [tMd]; decide)]
      have r := rem_signed (w := 64) hB hC hD hnb hnp hnr sb sc er (by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hremz with hz0 | hz1
        · right
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdov with hv0 | hv1
          · have := (tNorm h0 hv0).2; omega
          · exact absurd (tDov hv1).2.2.2.2.1 (by omega)
        · left; rw [cRemz hz1, tRemz hz1]; simp [mag])
      rw [r, toSignedW_64]
      simp [divResult, opcodes, hB0]
  · -- a zero divisor: the quotient is all ones, and the remainder the dividend
    obtain ⟨eB, eA⟩ := cDz h1
    obtain ⟨rb, rpr⟩ := tDz h1
    subst eB rb
    have eD : D = C := by
      subst rpr
      have : (1 - 2 * (np : ℤ)) * ((D : ℤ) - C) = 0 := by push_cast at h; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · interval_cases np <;> simp at h'
      · omega
    rcases hop with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (tMd.2 (.inl rfl)), eA]; simp [divResult]
    · rw [ite_eq_right (by rw [tMd]; decide), eD]; simp [divResult, opcodes]
    · rw [ite_eq_left (tMd.2 (.inr rfl)), eA]; simp [divResult, opcodes]
    · rw [ite_eq_right (by rw [tMd]; decide), eD]; simp [divResult, opcodes]

/-- **A 32-bit division row.** The same as `div_result64`, on 32-bit values: the high halves of the
dividend, the divisor, the quotient and the remainder are 0 by the constraints. The result on the
bus is the quotient or the remainder, sign-extended as `sext` says, which the table ties to its
top bit. -/
theorem div_result32 {op na nb np nr sext md dz dov rz remz Alo Blo Clo Dlo : ℕ}
    (hAlo : Alo < 2 ^ 32) (hBlo : Blo < 2 ^ 32) (hClo : Clo < 2 ^ 32) (hDlo : Dlo < 2 ^ 32)
    (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hnr : nr ≤ 1) (hsext : sext ≤ 1) (hmdb : md ≤ 1)
    (hdz : dz ≤ 1)
    (hdov : dov ≤ 1) (hrz : rz ≤ 1) (hremz : remz ≤ 1)
    -- what the table says
    (hop : op = OP_DIVU_W ∨ op = OP_REMU_W ∨ op = OP_DIV_W ∨ op = OP_REM_W)
    (tMd : md = 1 ↔ (op = OP_DIVU_W ∨ op = OP_DIV_W))
    (tU : op = OP_DIVU_W ∨ op = OP_REMU_W → na = 0 ∧ nb = 0 ∧ np = 0 ∧ nr = 0 ∧ dov = 0 ∧
      (md = 1 → (sext = 1 ↔ 2 ^ 31 ≤ Alo)) ∧ (md = 0 → (sext = 1 ↔ 2 ^ 31 ≤ Dlo)))
    (tDz : dz = 1 → nb = 0 ∧ np = nr ∧ (md = 1 → sext = 1))
    (tDov : dov = 1 → na = 1 ∧ nb = 1 ∧ np = 1 ∧ nr = 0 ∧ remz = 1 ∧ dz = 0)
    (tNorm : dz = 0 → dov = 0 → (na = 1 ↔ (np ≠ nb ∧ rz = 0)) ∧ (nr = 1 ↔ (np = 1 ∧ remz = 0)))
    (tRz : rz = 1 → na = 0) (tRemz : remz = 1 → nr = 0)
    (sgn : op = OP_DIV_W ∨ op = OP_REM_W → (na = 1 ↔ 2 ^ 31 ≤ Alo) ∧ (nb = 1 ↔ 2 ^ 31 ≤ Blo) ∧
      (np = 1 ↔ 2 ^ 31 ≤ Clo) ∧ (nr = 1 ↔ 2 ^ 31 ≤ Dlo) ∧ (md = 1 → sext = na) ∧
      (md = 0 → sext = nr))
    -- what the constraints say
    (cDz : dz = 1 → Blo = 0 ∧ Alo = 2 ^ 32 - 1) (cDov : dov = 1 → Blo = 2 ^ 32 - 1 ∧ Clo = 2 ^ 31)
    (cB : dz = 0 → Blo ≠ 0) (cRz : rz = 1 → Alo = 0) (cRemz : remz = 1 → Dlo = 0)
    -- the remainder check, and the chunk equations
    (hlt : dz = 0 → aluResult 64 (cmpOp nr nb) (Dlo + 2 ^ 32 * (nr * (2 ^ 32 - 1)))
      (Blo + 2 ^ 32 * (nb * (2 ^ 32 - 1))) = 1)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * Alo * Blo +
        2 ^ 32 * ((nb : ℤ) * (1 - 2 * na) * Alo + na * (1 - 2 * nb) * Blo) + 2 ^ 64 * (na * nb) -
        (1 - 2 * (np : ℤ)) * Clo + (1 - 2 * (nr : ℤ)) * Dlo + 2 ^ 32 * ((nr : ℤ) - np) = 0) :
    (if md = 1 then Alo else Dlo) + 2 ^ 32 * (sext * (2 ^ 32 - 1)) = divResult op Clo Blo ∧
      dz = divFlag op Blo := by
  have hC' : Clo % 4294967296 = Clo := Nat.mod_eq_of_lt hClo
  have hB' : Blo % 4294967296 = Blo := Nat.mod_eq_of_lt hBlo
  have hflag : dz = divFlag op Blo := by
    unfold divFlag
    rw [ite_eq_right (by rcases hop with h | h | h | h <;> rw [h] <;> decide), Nat.mod_eq_of_lt hBlo]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdz with h0 | h1
    · rw [ite_eq_right (cB h0)]; exact h0
    · rw [ite_eq_left (cDz h1).1]; exact h1
  refine ⟨?_, hflag⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdz with h0 | h1
  · -- a non-zero divisor
    have hB0 := cB h0
    -- the signs, as `div_core32` needs them
    have sB : nb = 1 → 2 ^ 31 ≤ Blo := fun hn => by
      rcases hop with rfl | rfl | rfl | rfl
      · exact absurd hn (by rw [(tU (.inl rfl)).2.1]; omega)
      · exact absurd hn (by rw [(tU (.inr rfl)).2.1]; omega)
      · exact (sgn (.inl rfl)).2.1.1 hn
      · exact (sgn (.inr rfl)).2.1.1 hn
    have sD : nr = 1 → 2 ^ 31 ≤ Dlo := fun hn => by
      rcases hop with rfl | rfl | rfl | rfl
      · exact absurd hn (by rw [(tU (.inl rfl)).2.2.2.1]; omega)
      · exact absurd hn (by rw [(tU (.inr rfl)).2.2.2.1]; omega)
      · exact (sgn (.inl rfl)).2.2.2.1.1 hn
      · exact (sgn (.inr rfl)).2.2.2.1.1 hn
    obtain ⟨eq, er⟩ := div_core32 hAlo hBlo hClo hDlo hna hnb hnp hnr sD sB (hlt h0) h
    rcases hop with rfl | rfl | rfl | rfl
    · -- `DIVU_W`
      obtain ⟨rfl, rfl, rfl, rfl, -, hsx, -⟩ := tU (.inl rfl)
      simp only [mag, show ¬ (0 : ℕ) = 1 by omega, ite_false] at eq
      have hmd := tMd.2 (.inl rfl)
      rw [ite_eq_left hmd, sext32_of_bit hAlo hsext (hsx hmd), eq]
      simp [divResult, opcodes, hC', hB', hB0]
    · -- `REMU_W`
      obtain ⟨rfl, rfl, rfl, rfl, -, -, hsx⟩ := tU (.inr rfl)
      simp only [mag, show ¬ (0 : ℕ) = 1 by omega, ite_false] at er
      have hmd : md = 0 := by
        rcases Nat.lt_or_ge md 1 with h | h
        · omega
        · exfalso; have := tMd.1 (by omega); simp [opcodes] at this
      rw [ite_eq_right (by omega), sext32_of_bit hDlo hsext (hsx hmd), er]
      simp [divResult, opcodes, hC', hB', hB0]
    · -- `DIV_W`: the truncated quotient, sign-extended
      obtain ⟨sa, sb, sc, -, hsa, -⟩ := sgn (.inl rfl)
      have hmd := tMd.2 (.inr rfl)
      have q := quot_signed (w := 32) hAlo hBlo hClo hna hnb hnp sb sc eq (by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdov with hv0 | hv1
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hrz with hz0 | hz1
          · right; left
            have := (tNorm h0 hv0).1
            split_ifs with he <;> omega
          · left; rw [cRz hz1, tRz hz1]; simp [mag]
        · right; right
          obtain ⟨ra, rb, rp, -, -, -⟩ := tDov hv1
          obtain ⟨eB, eC⟩ := cDov hv1
          refine ⟨?_, ra, by rw [rp, rb]⟩
          rw [eq]; subst eB eC; subst rp rb; simp [mag])
      rw [ite_eq_left hmd, hsa hmd, sext32_of_bit hAlo hna sa, q]
      simp [divResult, opcodes, hC', hB', hB0]
    · -- `REM_W`: the truncated remainder, sign-extended
      obtain ⟨-, sb, sc, sd, -, hsr⟩ := sgn (.inr rfl)
      have hmd : md = 0 := by
        rcases Nat.lt_or_ge md 1 with h | h
        · omega
        · exfalso; have := tMd.1 (by omega); simp [opcodes] at this
      have r := rem_signed (w := 32) hBlo hClo hDlo hnb hnp hnr sb sc er (by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hremz with hz0 | hz1
        · right
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdov with hv0 | hv1
          · have := (tNorm h0 hv0).2; omega
          · exact absurd (tDov hv1).2.2.2.2.1 (by omega)
        · left; rw [cRemz hz1, tRemz hz1]; simp [mag])
      rw [ite_eq_right (by omega), hsr hmd, sext32_of_bit hDlo hnr sd, r]
      simp [divResult, opcodes, hC', hB', hB0]
  · -- a zero divisor: the quotient is all ones, and the remainder the dividend
    obtain ⟨eB, eA⟩ := cDz h1
    obtain ⟨rb, rpr, hsm⟩ := tDz h1
    subst eB rb
    have eD : Dlo = Clo := by
      subst rpr
      have : (1 - 2 * (np : ℤ)) * ((Dlo : ℤ) - Clo) = 0 := by
        push_cast at h; linarith
      rcases mul_eq_zero.1 this with h' | h'
      · interval_cases np <;> simp at h'
      · omega
    rcases hop with rfl | rfl | rfl | rfl
    · have hmd := tMd.2 (.inl rfl)
      rw [ite_eq_left hmd, hsm hmd, eA]; simp [divResult, opcodes]
    · obtain ⟨-, -, -, -, -, -, hsx⟩ := tU (.inr rfl)
      have hmd : md = 0 := by
        rcases Nat.lt_or_ge md 1 with h | h
        · omega
        · exfalso; have := tMd.1 (by omega); simp [opcodes] at this
      rw [ite_eq_right (by omega), sext32_of_bit hDlo hsext (hsx hmd), eD]
      simp [divResult, opcodes, hC']
    · have hmd := tMd.2 (.inr rfl)
      rw [ite_eq_left hmd, hsm hmd, eA]; simp [divResult, opcodes]
    · obtain ⟨-, -, sc, -, -, hsr⟩ := sgn (.inr rfl)
      have hmd : md = 0 := by
        rcases Nat.lt_or_ge md 1 with h | h
        · omega
        · exfalso; have := tMd.1 (by omega); simp [opcodes] at this
      rw [ite_eq_right (by omega), hsr hmd, ← rpr, sext32_of_bit hDlo hnp (by rw [eD]; exact sc),
        eD]
      simp [divResult, opcodes, hC']

end Zisk.Arith
