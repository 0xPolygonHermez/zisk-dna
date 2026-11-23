import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Utils.ZMod
import Zisk.OperationChannel
import Zisk.Airs.Arith.ArithTable
import Zisk.Airs.Arith.ArithRangeTable
import Zisk.Airs.Arith.ArithDiv
import Zisk.Airs.Arith.ArithMul

/-!
# Arith

The multiplications `MULU`, `MULUH`, `MULSUH`, `MUL`, `MULH` and `MUL_W`, and the divisions `DIVU`,
`REMU`, `DIV`, `REM` and their 32-bit variants, proven chunk by chunk. What a row computes, on
numbers, is in `ArithMul.lean` for multiplications and `ArithDiv.lean` for divisions; this file
reads a row's columns and its buses into them.

## Why it is sound

Each row proves `op(a, b) = c` on the operation bus. Read as integers, the eight chunk equations,
weighted by `2¹⁶ᵏ` and summed, cancel the carries (`arith_identity`). Each equation holds on the
integers, not only in the field, because its terms are bounded: chunks are 16-bit and carries are
below `2¹⁸` in absolute value, by the range table, so each side stays far below `p > 2³⁶`.

For a multiplication, what is left is

  `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`,

where `|a| = a` if `na = 0` and `2⁶⁴ - a` if `na = 1` (`mul_form`). The table ties the flags to the
operation: `na` and `nb` are the signs of `a` and `b` for the signed operands, read off the top
chunks by the ranges of their slots; `np` is the sign of the product, unless it is zero
(`result_is_zero`). Then `c + 2⁶⁴ d` is the product of `a` and `b`, signed as the operation says,
modulo `2¹²⁸` (`signed_product`), and the result on the bus, `c` or `d`, is what ZisK's emulator
computes (`mul_result`).

A division of `c` by `b` uses the same columns the other way round: `a` is the quotient and `d` the
remainder, and what is left is `|c| = |a| · |b| + |d|`, on magnitudes (`div64_form`, `div32_form`).
That `|d| < |b|` is not checked here: Arith pulls the comparison from Binary on the operation bus
(`LTU`, `LT_ABS_NP`, `LT_ABS_PN` or `GT`, as the signs say), and relies on Binary's guarantee for
those messages only (`FormalAir.guaranteeMsgs`). Then the quotient and the remainder are those of
the division of the magnitudes, signed as a truncated division is (`div_result64`,
`div_result32`). A division by zero, and the overflow `-2⁶³ / -1`, have flags of their own, which
force the operands and the result.

## An example: `MULH(-2, 3)`

The high 64 bits of the signed product `-2 · 3 = -6` are all ones: `-1`. The row holds, in chunks
written high to low,

| | value | chunks | flag |
|---|---|---|---|
| `a` | `2⁶⁴ - 2` | `FFFF FFFF FFFF FFFE` | `na = 1`: `a[3]` checked `NEG` |
| `b` | `3` | `0000 0000 0000 0003` | `nb = 0` |
| `c` | `2⁶⁴ - 6` | `FFFF FFFF FFFF FFFA` | `np = 1`: `c + 2⁶⁴ d = 2¹²⁸ - 6` |
| `d` | `2⁶⁴ - 1` | `FFFF FFFF FFFF FFFF` | returned, as `main_mul = 0` |

with `fab = -1`, `na_fb = 1` and `nb_fa = 0`. Column by column, with `m32 = 0` and `div = 0`:

```
eq[0] = -a0·b0 + c0                = -196602 + 65530      = -2·2¹⁶   carry[0] = -2
eq[1] = -a1·b0 + c1 + carry[0]     = -196605 + 65535 - 2  = -2·2¹⁶   carry[1] = -2
eq[2], eq[3]: the same                                               carry[2] = carry[3] = -2
eq[4] = b0·na_fb + d0 + carry[3]   = 3 + 65535 - 2        =  2¹⁶     carry[4] = 1
eq[5] = d1 + carry[4]              = 65535 + 1            =  2¹⁶     carry[5] = 1
eq[6] = d2 + carry[5]                                     =  2¹⁶     carry[6] = 1
eq[7] = -2¹⁶·np + d3 + carry[6]    = -65536 + 65535 + 1   =  0
```

The low columns are negative, since `fab = -1`, and borrow from the next; the term `2⁶⁴ · b` of
`|a| = 2⁶⁴ - a` pays the borrow back in column 4; and column 7 absorbs the `2¹²⁸` of the two's
complement.

## Differences from ZisK

* A 32-bit operation has one more constraint, `m32 · (a[2] + a[3] + d[2] + d[3]) = 0`: the quotient
  and the remainder of a 32-bit division have no high half, as for an honest prover. ZisK leaves
  the remainder's high half to its remainder check: for a negative remainder, the high limb Arith
  sends to Binary is `d[2] + 2¹⁶ d[3] + 0xFFFFFFFF`, which a comparison of bytes can only match if
  the high half is 0. That makes Arith's soundness depend on how Binary encodes its operands, which
  the meaning of the operation bus does not say. Were the high limb compared not 32-bit, a
  remainder with a high half would pass, and a wrong quotient with it: `DIV_W(-7, 4) = -(2³⁰ + 1)`,
  with the remainder `-3` and a high half of 1.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

namespace Arith

/-! ## The equations on integers -/

/-- `fab`: `1` if `a` and `b` have the same sign, `-1` otherwise. -/
def fabZ (na nb : ℤ) : ℤ := (1 - 2 * na) * (1 - 2 * nb)
/-- `na_fb` -/
def naFbZ (na nb : ℤ) : ℤ := na * (1 - 2 * nb)
/-- `nb_fa` -/
def nbFaZ (na nb : ℤ) : ℤ := nb * (1 - 2 * na)

/-- The equations `eq[k]`. -/
def arithEq (na nb np nr m32 dv : ℤ) (a b c d : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => fabZ na nb * P 0 0 - c 0 + 2 * np * c 0 + dv * d 0 - 2 * nr * d 0
  | 1 => fabZ na nb * P 1 0 + fabZ na nb * P 0 1 - c 1 + 2 * np * c 1 + dv * d 1 - 2 * nr * d 1
  | 2 => fabZ na nb * P 2 0 + fabZ na nb * P 1 1 + fabZ na nb * P 0 2 +
      a 0 * nbFaZ na nb * m32 + b 0 * naFbZ na nb * m32 - c 2 + 2 * np * c 2 + dv * d 2 -
      2 * nr * d 2 - np * dv * m32 + nr * m32
  | 3 => fabZ na nb * P 3 0 + fabZ na nb * P 2 1 + fabZ na nb * P 1 2 +
      fabZ na nb * P 0 3 + a 1 * nbFaZ na nb * m32 + b 1 * naFbZ na nb * m32 - c 3 +
      2 * np * c 3 + dv * d 3 - 2 * nr * d 3
  | 4 => fabZ na nb * P 3 1 + fabZ na nb * P 2 2 + fabZ na nb * P 1 3 +
      na * nb * m32 + b 0 * naFbZ na nb * (1 - m32) + a 0 * nbFaZ na nb * (1 - m32) -
      np * m32 * (1 - dv) - np * (1 - m32) * dv + nr * (1 - m32) -
      d 0 * (1 - dv) + 2 * np * d 0 * (1 - dv)
  | 5 => fabZ na nb * P 3 2 + fabZ na nb * P 2 3 + a 1 * nbFaZ na nb * (1 - m32) +
      b 1 * naFbZ na nb * (1 - m32) - d 1 * (1 - dv) + d 1 * 2 * np * (1 - dv)
  | 6 => fabZ na nb * P 3 3 + a 2 * nbFaZ na nb * (1 - m32) + b 2 * naFbZ na nb * (1 - m32) -
      d 2 * (1 - dv) + 2 * np * d 2 * (1 - dv)
  | 7 => 65536 * na * nb * (1 - m32) + a 3 * nbFaZ na nb * (1 - m32) +
      b 3 * naFbZ na nb * (1 - m32) - 65536 * np * (1 - dv) * (1 - m32) - d 3 * (1 - dv) +
      2 * np * d 3 * (1 - dv)
  | _ => 0

/-- The constraints on `eq[k]`, with the carries. -/
def arithCarried (na nb np nr m32 dv : ℤ) (a b c d k : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => arithEq na nb np nr m32 dv a b c d P 0 - k 0 * 65536
  | 1 => arithEq na nb np nr m32 dv a b c d P 1 + k 0 - k 1 * 65536
  | 2 => arithEq na nb np nr m32 dv a b c d P 2 + k 1 - k 2 * 65536
  | 3 => arithEq na nb np nr m32 dv a b c d P 3 + k 2 - k 3 * 65536
  | 4 => arithEq na nb np nr m32 dv a b c d P 4 + k 3 - k 4 * 65536
  | 5 => arithEq na nb np nr m32 dv a b c d P 5 + k 4 - k 5 * 65536
  | 6 => arithEq na nb np nr m32 dv a b c d P 6 + k 5 - k 6 * 65536
  | 7 => arithEq na nb np nr m32 dv a b c d P 7 + k 6
  | _ => 0

/-- The number four 16-bit chunks make, on integers. -/
def chunks4 (x : ℕ → ℤ) : ℤ := x 0 + 2 ^ 16 * x 1 + 2 ^ 32 * x 2 + 2 ^ 48 * x 3

/-- An integer that is 0 in the field and below `2³⁶ < p` in absolute value is 0. -/
theorem lift_zero (hp : 2 ^ 36 < p) {X : ℤ} (h : (X : ZMod p) = 0) (h1 : -2 ^ 36 < X)
    (h2 : X < 2 ^ 36) : X = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)

/-- The product of two 16-bit chunks is below `2³²`. -/
theorem prod_bound {x y : ℤ} (hx : 0 ≤ x ∧ x < 2 ^ 16) (hy : 0 ≤ y ∧ y < 2 ^ 16) :
    0 ≤ x * y ∧ x * y < 2 ^ 32 := by
  constructor
  · exact mul_nonneg hx.1 hy.1
  · nlinarith

/-- The sum of the equations `eq[k]`, weighted by `2¹⁶ᵏ`, written out. -/
def arithSum (na nb np nr m32 dv : ℤ) (a b c d : ℕ → ℤ) : ℤ :=
  fabZ na nb * chunks4 a * chunks4 b +
    2 ^ 32 * m32 * (nbFaZ na nb * (a 0 + 2 ^ 16 * a 1) + naFbZ na nb * (b 0 + 2 ^ 16 * b 1)) +
    2 ^ 64 * (1 - m32) * (nbFaZ na nb * chunks4 a + naFbZ na nb * chunks4 b) +
    2 ^ 64 * m32 * (na * nb) + 2 ^ 128 * (1 - m32) * (na * nb) -
    (1 - 2 * np) * chunks4 c + (dv - 2 * nr) * chunks4 d -
    2 ^ 64 * (1 - dv) * (1 - 2 * np) * chunks4 d + 2 ^ 32 * m32 * (nr - np * dv) +
    2 ^ 64 * (nr * (1 - m32) - np * m32 * (1 - dv) - np * (1 - m32) * dv) -
    2 ^ 128 * np * (1 - dv) * (1 - m32)

-- The proof lifts the eight equations to the integers in each of the 41 combinations of flags.
set_option maxHeartbeats 2000000 in
/-- **The chunk equations on integers.** If the eight constraints on `eq[k]` hold in the field,
with 16-bit chunks, carries of at most `262142` in absolute value and boolean flags, then each holds
on the integers, since none reaches `p > 2³⁶`; weighted by `2¹⁶ᵏ` and summed, the carries cancel,
and what is left is `arithSum = 0`. A multiplication has no remainder sign, and a 32-bit one no
signs at all, as the table says. `P i j` is the partial product `a i * b j`. -/
theorem arith_identity (hp : 2 ^ 36 < p) {na nb np nr m32 dv : ℤ} {a b c d k : ℕ → ℤ}
    {P : ℕ → ℕ → ℤ}
    (hna : na = 0 ∨ na = 1) (hnb : nb = 0 ∨ nb = 1) (hnp : np = 0 ∨ np = 1)
    (hnr : nr = 0 ∨ nr = 1) (hm32 : m32 = 0 ∨ m32 = 1) (hdv : dv = 0 ∨ dv = 1)
    (hmul : dv = 0 → nr = 0) (hm : dv = 0 → m32 = 1 → na = 0 ∧ nb = 0 ∧ np = 0)
    (ha : ∀ j < 4, 0 ≤ a j ∧ a j < 2 ^ 16) (hb : ∀ j < 4, 0 ≤ b j ∧ b j < 2 ^ 16)
    (hc : ∀ j < 4, 0 ≤ c j ∧ c j < 2 ^ 16) (hd : ∀ j < 4, 0 ≤ d j ∧ d j < 2 ^ 16)
    (hk : ∀ j < 7, -262142 ≤ k j ∧ k j ≤ 262142)
    (hP : ∀ i j, P i j = a i * b j)
    (h : ∀ j < 8, ((arithCarried na nb np nr m32 dv a b c d k P j : ℤ) : ZMod p) = 0) :
    arithSum na nb np nr m32 dv a b c d = 0 := by
  obtain ⟨a0, a0'⟩ := ha 0 (by norm_num); obtain ⟨a1, a1'⟩ := ha 1 (by norm_num)
  obtain ⟨a2, a2'⟩ := ha 2 (by norm_num); obtain ⟨a3, a3'⟩ := ha 3 (by norm_num)
  obtain ⟨b0, b0'⟩ := hb 0 (by norm_num); obtain ⟨b1, b1'⟩ := hb 1 (by norm_num)
  obtain ⟨b2, b2'⟩ := hb 2 (by norm_num); obtain ⟨b3, b3'⟩ := hb 3 (by norm_num)
  obtain ⟨c0, c0'⟩ := hc 0 (by norm_num); obtain ⟨c1, c1'⟩ := hc 1 (by norm_num)
  obtain ⟨c2, c2'⟩ := hc 2 (by norm_num); obtain ⟨c3, c3'⟩ := hc 3 (by norm_num)
  obtain ⟨d0, d0'⟩ := hd 0 (by norm_num); obtain ⟨d1, d1'⟩ := hd 1 (by norm_num)
  obtain ⟨d2, d2'⟩ := hd 2 (by norm_num); obtain ⟨d3, d3'⟩ := hd 3 (by norm_num)
  obtain ⟨k0, k0'⟩ := hk 0 (by norm_num); obtain ⟨k1, k1'⟩ := hk 1 (by norm_num)
  obtain ⟨k2, k2'⟩ := hk 2 (by norm_num); obtain ⟨k3, k3'⟩ := hk 3 (by norm_num)
  obtain ⟨k4, k4'⟩ := hk 4 (by norm_num); obtain ⟨k5, k5'⟩ := hk 5 (by norm_num)
  obtain ⟨k6, k6'⟩ := hk 6 (by norm_num)
  have p00 := hP 0 0 ▸ prod_bound (ha 0 (by norm_num)) (hb 0 (by norm_num))
  have p01 := hP 0 1 ▸ prod_bound (ha 0 (by norm_num)) (hb 1 (by norm_num))
  have p02 := hP 0 2 ▸ prod_bound (ha 0 (by norm_num)) (hb 2 (by norm_num))
  have p03 := hP 0 3 ▸ prod_bound (ha 0 (by norm_num)) (hb 3 (by norm_num))
  have p10 := hP 1 0 ▸ prod_bound (ha 1 (by norm_num)) (hb 0 (by norm_num))
  have p11 := hP 1 1 ▸ prod_bound (ha 1 (by norm_num)) (hb 1 (by norm_num))
  have p12 := hP 1 2 ▸ prod_bound (ha 1 (by norm_num)) (hb 2 (by norm_num))
  have p13 := hP 1 3 ▸ prod_bound (ha 1 (by norm_num)) (hb 3 (by norm_num))
  have p20 := hP 2 0 ▸ prod_bound (ha 2 (by norm_num)) (hb 0 (by norm_num))
  have p21 := hP 2 1 ▸ prod_bound (ha 2 (by norm_num)) (hb 1 (by norm_num))
  have p22 := hP 2 2 ▸ prod_bound (ha 2 (by norm_num)) (hb 2 (by norm_num))
  have p23 := hP 2 3 ▸ prod_bound (ha 2 (by norm_num)) (hb 3 (by norm_num))
  have p30 := hP 3 0 ▸ prod_bound (ha 3 (by norm_num)) (hb 0 (by norm_num))
  have p31 := hP 3 1 ▸ prod_bound (ha 3 (by norm_num)) (hb 1 (by norm_num))
  have p32 := hP 3 2 ▸ prod_bound (ha 3 (by norm_num)) (hb 2 (by norm_num))
  have p33 := hP 3 3 ▸ prod_bound (ha 3 (by norm_num)) (hb 3 (by norm_num))
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
  simp only [arithCarried, arithEq] at h0 h1 h2 h3 h4 h5 h6 h7
  clear ha hb hc hd hk h
  -- the combinations of flags: a multiplication has no `nr`, and a 32-bit one no signs
  have hcases : (dv = 0 ∧ nr = 0 ∧ (m32 = 0 ∨ (m32 = 1 ∧ na = 0 ∧ nb = 0 ∧ np = 0))) ∨
      (dv = 1 ∧ (nr = 0 ∨ nr = 1) ∧ (m32 = 0 ∨ m32 = 1)) := by
    rcases hdv with rfl | rfl
    · refine .inl ⟨rfl, hmul rfl, ?_⟩
      rcases hm32 with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨rfl, hm rfl rfl⟩
    · exact .inr ⟨rfl, hnr, hm32⟩
  clear hdv hnr hm32 hmul hm
  rcases hcases with ⟨rfl, rfl, rfl | ⟨rfl, rfl, rfl, rfl⟩⟩ | ⟨rfl, hnr, hm32⟩
  all_goals
    try (rcases hnr with rfl | rfl <;> rcases hm32 with rfl | rfl)
  all_goals
    try (rcases hna with rfl | rfl <;> rcases hnb with rfl | rfl <;> rcases hnp with rfl | rfl)
  -- in each, every equation holds on the integers, and their weighted sum is `arithSum`
  all_goals
    simp only [fabZ, naFbZ, nbFaZ] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    have e0 := lift_zero hp h0 (by omega) (by omega)
    have e1 := lift_zero hp h1 (by omega) (by omega)
    have e2 := lift_zero hp h2 (by omega) (by omega)
    have e3 := lift_zero hp h3 (by omega) (by omega)
    have e4 := lift_zero hp h4 (by omega) (by omega)
    have e5 := lift_zero hp h5 (by omega) (by omega)
    have e6 := lift_zero hp h6 (by omega) (by omega)
    have e7 := lift_zero hp h7 (by omega) (by omega)
    simp only [arithSum, fabZ, naFbZ, nbFaZ, chunks4, hP] at *
    linear_combination e0 + 2 ^ 16 * e1 + 2 ^ 32 * e2 + 2 ^ 48 * e3 + 2 ^ 64 * e4 +
      2 ^ 80 * e5 + 2 ^ 96 * e6 + 2 ^ 112 * e7

/-- **A multiplication row.** With `div = 0` and no remainder sign, the sum of the equations is
`|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`, written out. For a 32-bit multiplication, whose
signs are all 0, it is `a · b = c + 2⁶⁴ d`. -/
theorem mul_form {na nb np m32 : ℤ} {a b c d : ℕ → ℤ} (hm32 : m32 = 0 ∨ m32 = 1)
    (hm : m32 = 1 → na = 0 ∧ nb = 0 ∧ np = 0) (h : arithSum na nb np 0 m32 0 a b c d = 0) :
    (1 - 2 * na) * (1 - 2 * nb) * chunks4 a * chunks4 b +
        2 ^ 64 * (nb * (1 - 2 * na) * chunks4 a + na * (1 - 2 * nb) * chunks4 b) +
        2 ^ 128 * (na * nb - np) = (1 - 2 * np) * (chunks4 c + 2 ^ 64 * chunks4 d) := by
  rcases hm32 with rfl | rfl
  · simp only [arithSum, fabZ, naFbZ, nbFaZ] at h
    linear_combination h
  · obtain ⟨rfl, rfl, rfl⟩ := hm rfl
    simp only [arithSum, fabZ, naFbZ, nbFaZ, chunks4] at h ⊢
    linear_combination h

/-- **A 64-bit division row.** With `div = 1` and `m32 = 0`, the sum of the equations says that
the dividend `c` is the quotient `a` times the divisor `b` plus the remainder `d`, on magnitudes,
written out as `div_result64` takes it. -/
theorem div64_form {na nb np nr : ℤ} {a b c d : ℕ → ℤ} (h : arithSum na nb np nr 0 1 a b c d = 0) :
    (1 - 2 * na) * (1 - 2 * nb) * chunks4 a * chunks4 b +
        2 ^ 64 * (nb * (1 - 2 * na) * chunks4 a + na * (1 - 2 * nb) * chunks4 b) +
        2 ^ 128 * (na * nb) - (1 - 2 * np) * chunks4 c + (1 - 2 * nr) * chunks4 d +
        2 ^ 64 * (nr - np) = 0 := by
  simp only [arithSum, fabZ, naFbZ, nbFaZ] at h
  linear_combination h

/-- **A 32-bit division row.** With `div = 1` and `m32 = 1`, and the high halves of `a`, `b`, `c`
and `d` 0, the sum of the equations is what `div_result32` takes, on the low halves. -/
theorem div32_form {na nb np nr : ℤ} {a b c d : ℕ → ℤ} (ha2 : a 2 = 0) (ha3 : a 3 = 0)
    (hb2 : b 2 = 0) (hb3 : b 3 = 0) (hc2 : c 2 = 0) (hc3 : c 3 = 0) (hd2 : d 2 = 0)
    (hd3 : d 3 = 0) (h : arithSum na nb np nr 1 1 a b c d = 0) :
    (1 - 2 * na) * (1 - 2 * nb) * (a 0 + 2 ^ 16 * a 1) * (b 0 + 2 ^ 16 * b 1) +
        2 ^ 32 * (nb * (1 - 2 * na) * (a 0 + 2 ^ 16 * a 1) +
          na * (1 - 2 * nb) * (b 0 + 2 ^ 16 * b 1)) +
        2 ^ 64 * (na * nb) - (1 - 2 * np) * (c 0 + 2 ^ 16 * c 1) +
        (1 - 2 * nr) * (d 0 + 2 ^ 16 * d 1) + 2 ^ 32 * (nr - np) = 0 := by
  simp only [arithSum, fabZ, naFbZ, nbFaZ, chunks4, ha2, ha3, hb2, hb3, hc2, hc3, hd2, hd3] at h
  linear_combination h


/-! ## What the table says -/


/-- Bit `k` of the packed flags: `m32` (0), `div` (1), `na` (2), `nb` (3), `np` (4), `nr` (5),
`sext` (6), `div_by_zero` (7), `div_overflow` (8), `main_mul` (9), `main_div` (10), `signed` (11),
`result_is_zero` (12), `remainder_is_zero` (13). -/
def bit (flags k : ℕ) : ℕ := flags / 2 ^ k % 2

/-- What a row `(op, flags, range_ab, range_cd)` of the table says about a multiplication. -/
def MulSpec (op flags rab rcd : ℕ) : Prop :=
  (op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH ∨ op = OP_MUL_W) ∧
    bit flags 1 = 0 ∧ bit flags 5 = 0 ∧ bit flags 7 = 0 ∧ bit flags 8 = 0 ∧ bit flags 10 = 0 ∧
    bit flags 13 = 0 ∧
    (bit flags 0 = 1 ↔ op = OP_MUL_W) ∧
    (bit flags 9 = 1 ↔ (op = OP_MULU ∨ op = OP_MUL ∨ op = OP_MUL_W)) ∧
    (bit flags 4 = 1 → bit flags 2 ≠ bit flags 3) ∧
    (bit flags 4 = 0 → bit flags 2 ≠ bit flags 3 → bit flags 12 = 1) ∧
    (bit flags 0 = 1 → bit flags 2 = 0 ∧ bit flags 3 = 0 ∧ bit flags 4 = 0) ∧
    (bit flags 0 = 0 → bit flags 6 = 0) ∧
    (op = OP_MULU ∨ op = OP_MULUH → bit flags 2 = 0) ∧
    (op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH → bit flags 3 = 0) ∧
    (op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH → slotRange rab = 1 + bit flags 2) ∧
    (op = OP_MUL ∨ op = OP_MULH → slotRange (rab + 2) = 1 + bit flags 3) ∧
    (op = OP_MUL_W → slotRange (rcd + 1) = 1 + bit flags 6)

/-- What a row of the table says about the flags of a division. -/
def DivSpec (op flags : ℕ) : Prop :=
  (op = OP_DIVU ∨ op = OP_REMU ∨ op = OP_DIV ∨ op = OP_REM ∨ op = OP_DIVU_W ∨ op = OP_REMU_W ∨
      op = OP_DIV_W ∨ op = OP_REM_W) ∧
    bit flags 1 = 1 ∧ bit flags 9 = 0 ∧
    (bit flags 0 = 1 ↔ (op = OP_DIVU_W ∨ op = OP_REMU_W ∨ op = OP_DIV_W ∨ op = OP_REM_W)) ∧
    (bit flags 10 = 1 ↔ (op = OP_DIVU ∨ op = OP_DIV ∨ op = OP_DIVU_W ∨ op = OP_DIV_W)) ∧
    (op = OP_DIVU ∨ op = OP_REMU ∨ op = OP_DIVU_W ∨ op = OP_REMU_W →
      bit flags 2 = 0 ∧ bit flags 3 = 0 ∧ bit flags 4 = 0 ∧ bit flags 5 = 0 ∧ bit flags 8 = 0) ∧
    (bit flags 7 = 1 → bit flags 3 = 0 ∧ bit flags 4 = bit flags 5 ∧
      (bit flags 0 = 1 → bit flags 10 = 1 → bit flags 6 = 1)) ∧
    (bit flags 8 = 1 → bit flags 2 = 1 ∧ bit flags 3 = 1 ∧ bit flags 4 = 1 ∧ bit flags 5 = 0 ∧
      bit flags 13 = 1 ∧ bit flags 7 = 0) ∧
    (bit flags 7 = 0 → bit flags 8 = 0 →
      (bit flags 2 = 1 ↔ (bit flags 4 ≠ bit flags 3 ∧ bit flags 12 = 0)) ∧
      (bit flags 5 = 1 ↔ (bit flags 4 = 1 ∧ bit flags 13 = 0))) ∧
    (bit flags 12 = 1 → bit flags 2 = 0) ∧ (bit flags 13 = 1 → bit flags 5 = 0) ∧
    (bit flags 0 = 0 → bit flags 6 = 0)

/-- What a row of the table says about the ranges of the chunks of a division: the signs are the
top bits of `a`, `b`, `c` and `d` for the signed divisions, and `sext` the top bit of the result
for the unsigned 32-bit ones. -/
def DivRanges (op flags rab rcd : ℕ) : Prop :=
  (op = OP_DIV ∨ op = OP_REM → slotRange rab = 1 + bit flags 2 ∧
      slotRange (rab + 2) = 1 + bit flags 3 ∧ slotRange rcd = 1 + bit flags 4 ∧
      slotRange (rcd + 2) = 1 + bit flags 5) ∧
    (op = OP_DIV_W ∨ op = OP_REM_W → slotRange (rab + 1) = 1 + bit flags 2 ∧
      slotRange (rab + 3) = 1 + bit flags 3 ∧ slotRange (rcd + 1) = 1 + bit flags 4 ∧
      slotRange (rcd + 3) = 1 + bit flags 5 ∧ (bit flags 10 = 1 → bit flags 6 = bit flags 2) ∧
      (bit flags 10 = 0 → bit flags 6 = bit flags 5)) ∧
    (op = OP_DIVU_W → slotRange (rab + 1) = 1 + bit flags 6) ∧
    (op = OP_REMU_W → slotRange (rcd + 3) = 1 + bit flags 6)

/-- What a row `(op, flags, range_ab, range_cd)` of the table says: its flags fit in 14 bits, its
slots are slots of the range table, and it is a multiplication, with what `MulSpec` says, or a
division, with what `DivSpec` and `DivRanges` say. -/
def RowSpec (op flags rab rcd : ℕ) : Prop :=
  flags < 2 ^ 14 ∧ rab + 3 < 20 ∧ rcd + 3 < 20 ∧
    (MulSpec op flags rab rcd ∨ DivSpec op flags ∧ DivRanges op flags rab rcd)

/-- Whether a row says what `MulSpec` says can be decided. -/
instance (op flags rab rcd : ℕ) : Decidable (MulSpec op flags rab rcd) := by
  unfold MulSpec; infer_instance

set_option synthInstance.maxSize 2048 in
/-- Whether a row says what `DivSpec` says can be decided. -/
instance (op flags : ℕ) : Decidable (DivSpec op flags) := by
  unfold DivSpec; infer_instance

/-- Whether a row says what `DivRanges` says can be decided. -/
instance (op flags rab rcd : ℕ) : Decidable (DivRanges op flags rab rcd) := by
  unfold DivRanges; infer_instance

/-- Whether a row says what `RowSpec` says can be decided. -/
instance (op flags rab rcd : ℕ) : Decidable (RowSpec op flags rab rcd) := by
  unfold RowSpec; infer_instance

/-- Every row of the table says what `RowSpec` says, checked row by row. -/
theorem rowSpec_of_mem {r : ℕ × ℕ × ℕ × ℕ} (h : r ∈ arithTableRows) :
    RowSpec r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  revert r
  decide +kernel


/-! ## The AIR -/

/-! Witness columns: `carry` (0–6), `a` (7–10), `b` (11–14), `c` (15–18), `d` (19–22), then the
flags, `op`, `bus_res1`, `range_ab`, `range_cd`, the flags of divisions and `inv_sum_all_bs`. -/

/-- Witness column `carry[j]`: the signed carry from chunk equation `j` into equation `j + 1`. -/
def carry (j : ℕ) : Expr := .witness j 0
/-- Witness column `a[k]`: the `k`-th 16-bit chunk of `a`, the first operand of a multiplication or
the quotient of a division. -/
def a (k : ℕ) : Expr := .witness (7 + k) 0
/-- Witness column `b[k]`: the `k`-th 16-bit chunk of `b`, the second operand of a multiplication or
the divisor of a division. -/
def b (k : ℕ) : Expr := .witness (11 + k) 0
/-- Witness column `c[k]`: the `k`-th 16-bit chunk of `c`, the low half of the product of a
multiplication or the dividend of a division. -/
def c (k : ℕ) : Expr := .witness (15 + k) 0
/-- Witness column `d[k]`: the `k`-th 16-bit chunk of `d`, the high half of the product of a
multiplication or the remainder of a division. -/
def d (k : ℕ) : Expr := .witness (19 + k) 0
/-- Witness column `na`: `1` when `a` is negative, read as signed. -/
def na : Expr := .witness 23 0
/-- Witness column `nb`: `1` when `b` is negative, read as signed. -/
def nb : Expr := .witness 24 0
/-- Witness column `np`: `1` when the product of a multiplication is negative, or the dividend `c`
of a division is. -/
def np : Expr := .witness 25 0
/-- Witness column `sext`: `1` when a 32-bit result is sign-extended to 64 bits with ones. -/
def sext : Expr := .witness 26 0
/-- Witness column `m32`: `1` for a 32-bit operation. -/
def m32 : Expr := .witness 27 0
/-- Witness column `fab = (1 - 2·na)·(1 - 2·nb)`: `1` when `a` and `b` have the same sign, `-1`
otherwise. -/
def fab : Expr := .witness 28 0
/-- Witness column `na_fb = na·(1 - 2·nb)`: `1` when only `a` is negative, `-1` when both are, `0`
otherwise. -/
def naFb : Expr := .witness 29 0
/-- Witness column `nb_fa = nb·(1 - 2·na)`: `1` when only `b` is negative, `-1` when both are, `0`
otherwise. -/
def nbFa : Expr := .witness 30 0
/-- Witness column `main_mul`: `1` when the operation returns the low half `c` of a product. -/
def mainMul : Expr := .witness 31 0
/-- Witness column `signed`: `1` when `a` or `b` is signed. -/
def signed : Expr := .witness 32 0
/-- Witness column `result_is_zero`: `1` when the product, or the quotient, is 0, and so has no
sign. -/
def resultIsZero : Expr := .witness 33 0
/-- Witness column `op`: the op code of the operation. -/
def op : Expr := .witness 34 0
/-- Witness column `bus_res1`: the high 32-bit limb of the result on the bus: its sign extension,
all ones or all zeros, for a 32-bit operation, and the high limb of what is returned otherwise. -/
def busRes1 : Expr := .witness 35 0
/-- Witness column `range_ab`: the first of the four slots of the range table that `a[3]`, `a[1]`,
`b[3]` and `b[1]` are checked against. -/
def rangeAB : Expr := .witness 36 0
/-- Witness column `range_cd`: the first of the four slots of the range table that `c[3]`, `c[1]`,
`d[3]` and `d[1]` are checked against. -/
def rangeCD : Expr := .witness 37 0
/-- Witness column `nr`: `1` when the remainder `d` of a division is negative. -/
def nr : Expr := .witness 38 0
/-- Witness column `div`: `1` for a division. -/
def div : Expr := .witness 39 0
/-- Witness column `main_div`: `1` when the operation returns the quotient `a`, not the remainder
`d`. -/
def mainDiv : Expr := .witness 40 0
/-- Witness column `div_by_zero`: `1` for a division by 0. -/
def divByZero : Expr := .witness 41 0
/-- Witness column `div_overflow`: `1` for the signed division `-2⁶³ / -1`, or `-2³¹ / -1`, whose
quotient overflows. -/
def divOverflow : Expr := .witness 42 0
/-- Witness column `remainder_is_zero`: `1` when the remainder is 0, and so has no sign. -/
def remainderIsZero : Expr := .witness 43 0
/-- Witness column `inv_sum_all_bs`: the inverse of the sum of the chunks of `b`, which shows a
divisor is not 0. -/
def invSumBs : Expr := .witness 44 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `sum_all_as` -/
def sumAs : Expr := a 0 + a 1 + a 2 + a 3
/-- `sum_all_bs` -/
def sumBs : Expr := b 0 + b 1 + b 2 + b 3
/-- `sum_all_cs` -/
def sumCs : Expr := c 0 + c 1 + c 2 + c 3
/-- `sum_all_ds` -/
def sumDs : Expr := d 0 + d 1 + d 2 + d 3

/-- `eq[k]` -/
def eq : ℕ → Expr
  | 0 => fab * a 0 * b 0 - c 0 + 2 * np * c 0 + div * d 0 - 2 * nr * d 0
  | 1 => fab * a 1 * b 0 + fab * a 0 * b 1 - c 1 + 2 * np * c 1 + div * d 1 - 2 * nr * d 1
  | 2 => fab * a 2 * b 0 + fab * a 1 * b 1 + fab * a 0 * b 2 + a 0 * nbFa * m32 +
      b 0 * naFb * m32 - c 2 + 2 * np * c 2 + div * d 2 - 2 * nr * d 2 - np * div * m32 +
      nr * m32
  | 3 => fab * a 3 * b 0 + fab * a 2 * b 1 + fab * a 1 * b 2 + fab * a 0 * b 3 +
      a 1 * nbFa * m32 + b 1 * naFb * m32 - c 3 + 2 * np * c 3 + div * d 3 - 2 * nr * d 3
  | 4 => fab * a 3 * b 1 + fab * a 2 * b 2 + fab * a 1 * b 3 + na * nb * m32 +
      b 0 * naFb * (1 - m32) + a 0 * nbFa * (1 - m32) - np * m32 * (1 - div) -
      np * (1 - m32) * div + nr * (1 - m32) - d 0 * (1 - div) + 2 * np * d 0 * (1 - div)
  | 5 => fab * a 3 * b 2 + fab * a 2 * b 3 + a 1 * nbFa * (1 - m32) + b 1 * naFb * (1 - m32) -
      d 1 * (1 - div) + d 1 * 2 * np * (1 - div)
  | 6 => fab * a 3 * b 3 + a 2 * nbFa * (1 - m32) + b 2 * naFb * (1 - m32) - d 2 * (1 - div) +
      2 * np * d 2 * (1 - div)
  | 7 => 65536 * na * nb * (1 - m32) + a 3 * nbFa * (1 - m32) + b 3 * naFb * (1 - m32) -
      65536 * np * (1 - div) * (1 - m32) - d 3 * (1 - div) + 2 * np * d 3 * (1 - div)
  | _ => 0

/-- The constraint on `eq[k]`, with its carries. -/
def carried : ℕ → Expr
  | 0 => eq 0 - carry 0 * 65536
  | 1 => eq 1 + carry 0 - carry 1 * 65536
  | 2 => eq 2 + carry 1 - carry 2 * 65536
  | 3 => eq 3 + carry 2 - carry 3 * 65536
  | 4 => eq 4 + carry 3 - carry 4 * 65536
  | 5 => eq 5 + carry 4 - carry 5 * 65536
  | 6 => eq 6 + carry 5 - carry 6 * 65536
  | 7 => eq 7 + carry 6
  | _ => 0

/-- `bus_a0`, `bus_a1`: the first operand in two 32-bit limbs, the dividend `c` of a division and
`a` otherwise. -/
def busA (k : ℕ) : Expr :=
  div * (c (2 * k) + c (2 * k + 1) * 65536) + (1 - div) * (a (2 * k) + a (2 * k + 1) * 65536)
/-- `bus_b0`, `bus_b1` -/
def busB (k : ℕ) : Expr := b (2 * k) + b (2 * k + 1) * 65536
/-- `secondary`: the operation returns `d`, the high half of a product or the remainder. -/
def secondary : Expr := 1 - mainMul - mainDiv
/-- `bus_res0`: the low limb of what the operation returns: `c` for the low half of a product, `a`
for a quotient, `d` otherwise. -/
def busRes0 : Expr :=
  secondary * (d 0 + d 1 * 65536) + mainMul * (c 0 + c 1 * 65536) + mainDiv * (a 0 + a 1 * 65536)
/-- `bus_res1_64` -/
def busRes1_64 : Expr :=
  secondary * (d 2 + d 3 * 65536) + mainMul * (c 2 + c 3 * 65536) + mainDiv * (a 2 + a 3 * 65536)

/-- The flags, packed as the table packs them. -/
def flags : Expr :=
  m32 + 2 * div + 4 * na + 8 * nb + 16 * np + 32 * nr + 64 * sext + 128 * divByZero +
    256 * divOverflow + 512 * mainMul + 1024 * mainDiv + 2048 * signed + 4096 * resultIsZero +
    8192 * remainderIsZero

/-- `assumes_padding_operation(op: OP_MULU, padding_size:)` -/
def padding : BusTerm := assumesPaddingOperation (.const OP_MULU) (paddingSize := .airval 0)

/-- `proves_operation(op:, a: [bus_a0, bus_a1], b: [bus_b0, bus_b1], c: [bus_res0, bus_res1],
flag: div_by_zero)` -/
def proveOp : BusTerm :=
  provesOperation op [busA 0, busA 1] [busB 0, busB 1] [busRes0, busRes1] divByZero

/-- The comparison of `|d|` with `|b|` the remainder check pulls, chosen by their signs. -/
def ltOp : Expr :=
  (1 - nr) * (1 - nb) * .const OP_LTU + nr * (1 - nb) * .const OP_LT_ABS_NP +
    (1 - nr) * nb * .const OP_LT_ABS_PN + nr * nb * .const OP_GT

/-- `assumes_operation(op: ltOp, a: [d], b: [b], c: [1, 0], flag: 1, sel: div * (1 - div_by_zero))`:
the remainder of a division is smaller than its divisor, in magnitude. A 32-bit value that is
negative is sign-extended to 64 bits. -/
def ltCheck : BusTerm :=
  assumesOperation ltOp [d 0 + d 1 * 65536, d 2 + d 3 * 65536 + m32 * nr * 0xFFFFFFFF]
    [b 0 + b 1 * 65536, b 2 + b 3 * 65536 + m32 * nb * 0xFFFFFFFF] [1, 0] 1
    (div * (1 - divByZero))

/-- `arith_table_assumes(op, ..., range_ab, range_cd)` -/
def lookupTable : BusTerm := arithTableLookup op flags rangeAB rangeCD

/-- The range checks of the carries. -/
def carryChecks : List BusTerm :=
  (List.range 7).map fun j => arithRangeCheck (.const ARITH_RANGE_CARRY) (carry j)

/-- The range checks of the chunks: the second and fourth of each at the slots of the table, the
others 16-bit. -/
def chunkChecks : List BusTerm :=
  [arithRangeCheck (rangeAB + 1) (a 1), arithRangeCheck (rangeAB + 3) (b 1),
    arithRangeCheck (rangeCD + 1) (c 1), arithRangeCheck (rangeCD + 3) (d 1),
    arithRangeCheck rangeAB (a 3), arithRangeCheck (rangeAB + 2) (b 3),
    arithRangeCheck rangeCD (c 3), arithRangeCheck (rangeCD + 2) (d 3),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (a 0),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (b 0),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (c 0),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (d 0),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (a 2),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (b 2),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (c 2),
    arithRangeCheck (.const ARITH_RANGE_16_BITS) (d 2)]

end Arith

open Arith in
/-- ZisK's Arith: multiplications and divisions. -/
def arithAir : Air where
  name := "Arith"
  N := 2 ^ 18
  witness := (List.range 7).map (s!"carry[{·}]") ++ (List.range 4).map (s!"a[{·}]") ++
    (List.range 4).map (s!"b[{·}]") ++ (List.range 4).map (s!"c[{·}]") ++
    (List.range 4).map (s!"d[{·}]") ++
    ["na", "nb", "np", "sext", "m32", "fab", "na_fb", "nb_fa", "main_mul", "signed",
      "result_is_zero", "op", "bus_res1", "range_ab", "range_cd", "nr", "div", "main_div",
      "div_by_zero", "div_overflow", "remainder_is_zero", "inv_sum_all_bs"]
  airvals := ["padding_size"]
  constraints := [
    boolean resultIsZero, boolean remainderIsZero,
    mainDiv * (mainDiv - 1), mainMul * (mainMul - 1), mainMul * mainDiv, boolean signed,
    boolean divByZero, boolean divOverflow,
    fab - (1 - 2 * na - 2 * nb + 4 * na * nb), naFb - na * (1 - 2 * nb), nbFa - nb * (1 - 2 * na),
    divByZero * sumBs,
    divByZero * (a 0 - 0xFFFF), divByZero * (a 1 - 0xFFFF),
    divByZero * (a 2 - (1 - m32) * 0xFFFF), divByZero * (a 3 - (1 - m32) * 0xFFFF),
    divOverflow * (b 0 - 0xFFFF), divOverflow * (b 1 - 0xFFFF),
    divOverflow * (b 2 - (1 - m32) * 0xFFFF), divOverflow * (b 3 - (1 - m32) * 0xFFFF),
    divOverflow * c 0, divOverflow * (c 1 - m32 * 0x8000), divOverflow * c 2,
    divOverflow * (c 3 - (1 - m32) * 0x8000),
    (div - divByZero) * (1 - invSumBs * sumBs),
    divByZero * (1 - div), divOverflow * (1 - div), divOverflow * (1 - signed),
    divOverflow * divByZero,
    carried 0, carried 1, carried 2, carried 3, carried 4, carried 5, carried 6, carried 7,
    boolean div, boolean m32, boolean na, boolean nb, boolean nr, boolean np, boolean sext,
    resultIsZero * (1 - div) * (sumCs + sumDs), resultIsZero * div * sumAs,
    remainderIsZero * div * sumDs,
    busRes1 - (sext * 0xFFFFFFFF + (1 - m32) * busRes1_64),
    m32 * busA 1, m32 * busB 1, m32 * (a 2 + a 3 + d 2 + d 3)]
  busTerms := [padding, proveOp, ltCheck] ++ carryChecks ++ [lookupTable] ++ chunkChecks

/-! ## Soundness -/

namespace Arith

/-- The messages of the operation bus Arith relies on: the comparisons of its remainder checks. -/
def ltMsgs (bus : ℕ) (msg : Array (ZMod p)) : Prop :=
  bus = OPERATION_BUS_ID → ∃ x, msg[0]? = some x ∧ x.val ∈ [OP_LTU, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_GT]

/-- The messages of the operation bus Arith adds requirements to: its multiplications and
divisions. -/
def arithMsgs (_ : ℕ) (msg : Array (ZMod p)) : Prop :=
  ∃ x, msg[0]? = some x ∧ x.val ∈ mulOps ++ divOps

/-- No message of the operation bus is both one Arith relies on and one it adds requirements to:
a comparison is neither a multiplication nor a division. -/
theorem ltMsgs_disjoint {msg : Array (ZMod p)} :
    ¬ (ltMsgs OPERATION_BUS_ID msg ∧ arithMsgs OPERATION_BUS_ID msg) := by
  rintro ⟨h1, ⟨y, hy, hyv⟩⟩
  obtain ⟨x, hx, hxv⟩ := h1 rfl
  rw [hx, Option.some.injEq] at hy
  subst hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxv
  rcases hxv with h | h | h | h <;> rw [h] at hyv <;> revert hyv <;> decide

variable [Fact p.Prime]

/-! ### Reading a row -/

/-- A field element is the image of its value. -/
theorem eq_val (x : ZMod p) : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm

/-- A boolean column is 0 or 1, as a number. -/
theorem val_bool {x : ZMod p} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases h with h | h <;> simp [h, ZMod.val_one]

/-- A flag, as an integer, is 0 or 1. -/
theorem int_bool {n : ℕ} (h : n ≤ 1) : (n : ℤ) = 0 ∨ (n : ℤ) = 1 := by omega

/-- A chunk, as an integer, is 16-bit. -/
theorem int_chunk {n : ℕ} (h : n < 2 ^ 16) : 0 ≤ (n : ℤ) ∧ (n : ℤ) < 2 ^ 16 := by omega

/-- A check at a sign slot, `POS` for `n = 0` and `NEG` for `n = 1`, gives the sign: `n = 1`
exactly when the top bit of the chunk is set. -/
theorem sign_of_slot {s n v : ℕ} (hn : n ≤ 1) (hs : slotRange s = 1 + n)
    (h : InArithRange (slotRange s) v) : n = 1 ↔ 2 ^ 15 ≤ v := by
  rw [hs] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;> simp [InArithRange] at h <;> omega

/-- Two 16-bit chunks make a 32-bit value, with no wrap-around. -/
theorem val_limb16 [Fact (2 ^ 36 < p)] {lo hi : ZMod p} (hlo : lo.val < 2 ^ 16)
    (hhi : hi.val < 2 ^ 16) : (lo + hi * 65536).val = lo.val + 2 ^ 16 * hi.val := by
  have := (Fact.out : 2 ^ 36 < p)
  rw [mul_comm, show (65536 : ZMod p) = 2 ^ 16 by norm_num]
  exact val_lo_hi (B := 2 ^ 16) (by omega) hlo hhi

/-- Two 16-bit chunks that make 0 are 0. -/
theorem zero_of_limb16 [Fact (2 ^ 36 < p)] {lo hi : ZMod p} (hlo : lo.val < 2 ^ 16)
    (hhi : hi.val < 2 ^ 16) (h : lo + hi * 65536 = 0) : lo.val = 0 ∧ hi.val = 0 := by
  have e := val_limb16 hlo hhi
  rw [h, ZMod.val_zero] at e
  omega

/-- The high limb of a remainder check, `hi + m32 · n · (2³² - 1)`: the limb, sign-extended if the
value is 32-bit and negative. -/
theorem val_limbExt [Fact (2 ^ 36 < p)] {lo hi m n : ZMod p} (hlo : lo.val < 2 ^ 16)
    (hhi : hi.val < 2 ^ 16) (hm : m = 0 ∨ m = 1) (hn : n = 0 ∨ n = 1) :
    (lo + hi * 65536 + m * n * 4294967295).val =
      lo.val + 2 ^ 16 * hi.val + m.val * n.val * (2 ^ 32 - 1) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : lo + hi * 65536 + m * n * 4294967295 =
      ((lo.val + 2 ^ 16 * hi.val + m.val * n.val * (2 ^ 32 - 1) : ℕ) : ZMod p) := by
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp [ZMod.val_one] <;> ring
  rw [e, val_natCast_of_lt]
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp [ZMod.val_one] <;> omega

/-- Four 16-bit chunks whose sum is 0 are 0. -/
theorem zero_of_sum4 [Fact (2 ^ 36 < p)] {x0 x1 x2 x3 : ZMod p}
    (h0 : x0.val < 2 ^ 16) (h1 : x1.val < 2 ^ 16) (h2 : x2.val < 2 ^ 16) (h3 : x3.val < 2 ^ 16)
    (h : x0 + x1 + x2 + x3 = 0) : x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : x0 + x1 + x2 + x3 = ((x0.val + x1.val + x2.val + x3.val : ℕ) : ZMod p) := by simp
  rw [e] at h
  have := natCast_inj (p := p) (by omega) (by omega) (h.trans Nat.cast_zero.symm)
  omega

/-- Eight 16-bit chunks whose sum is 0 are 0. -/
theorem zero_of_sum8 [Fact (2 ^ 36 < p)] {x0 x1 x2 x3 x4 x5 x6 x7 : ZMod p}
    (h0 : x0.val < 2 ^ 16) (h1 : x1.val < 2 ^ 16) (h2 : x2.val < 2 ^ 16) (h3 : x3.val < 2 ^ 16)
    (h4 : x4.val < 2 ^ 16) (h5 : x5.val < 2 ^ 16) (h6 : x6.val < 2 ^ 16) (h7 : x7.val < 2 ^ 16)
    (h : x0 + x1 + x2 + x3 + (x4 + x5 + x6 + x7) = 0) :
    x0.val = 0 ∧ x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 ∧ x4.val = 0 ∧ x5.val = 0 ∧ x6.val = 0 ∧
      x7.val = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : x0 + x1 + x2 + x3 + (x4 + x5 + x6 + x7) =
      ((x0.val + x1.val + x2.val + x3.val + (x4.val + x5.val + x6.val + x7.val) : ℕ) : ZMod p) := by
    simp
  rw [e] at h
  have := natCast_inj (p := p) (by omega) (by omega) (h.trans Nat.cast_zero.symm)
  omega

/-- `bus_res0`: the low limb of `c`, `a` or `d`, as `main_mul` and `main_div` say. -/
theorem val_res0 [Fact (2 ^ 36 < p)] {mm md a0 a1 c0 c1 d0 d1 : ZMod p} (hmm : mm = 0 ∨ mm = 1)
    (hmd : md = 0 ∨ md = 1) (hmmd : mm * md = 0) (ha0 : a0.val < 2 ^ 16) (ha1 : a1.val < 2 ^ 16)
    (hc0 : c0.val < 2 ^ 16) (hc1 : c1.val < 2 ^ 16) (hd0 : d0.val < 2 ^ 16)
    (hd1 : d1.val < 2 ^ 16) :
    ((1 - mm - md) * (d0 + d1 * 65536) + mm * (c0 + c1 * 65536) + md * (a0 + a1 * 65536)).val =
      if mm.val = 1 then c0.val + 2 ^ 16 * c1.val
      else if md.val = 1 then a0.val + 2 ^ 16 * a1.val else d0.val + 2 ^ 16 * d1.val := by
  rcases hmm with rfl | rfl <;> rcases hmd with rfl | rfl
  · simp [val_limb16 hd0 hd1]
  · simp [ZMod.val_one, val_limb16 ha0 ha1]
  · simp [ZMod.val_one, val_limb16 hc0 hc1]
  · simp at hmmd

/-- `bus_res1`: all ones or all zeros for a sign-extended 32-bit result, the high limb of `c`, `a`
or `d` otherwise. -/
theorem val_res1 [Fact (2 ^ 36 < p)] {sext m32 mm md a2 a3 c2 c3 d2 d3 : ZMod p}
    (hs : sext = 0 ∨ sext = 1) (hm32 : m32 = 0 ∨ m32 = 1) (hmm : mm = 0 ∨ mm = 1)
    (hmd : md = 0 ∨ md = 1) (hmmd : mm * md = 0) (hsx : m32.val = 0 → sext.val = 0)
    (ha2 : a2.val < 2 ^ 16) (ha3 : a3.val < 2 ^ 16) (hc2 : c2.val < 2 ^ 16)
    (hc3 : c3.val < 2 ^ 16) (hd2 : d2.val < 2 ^ 16) (hd3 : d3.val < 2 ^ 16) :
    (sext * 4294967295 + (1 - m32) * ((1 - mm - md) * (d2 + d3 * 65536) +
        mm * (c2 + c3 * 65536) + md * (a2 + a3 * 65536))).val =
      sext.val * (2 ^ 32 - 1) + (1 - m32.val) * (if mm.val = 1 then c2.val + 2 ^ 16 * c3.val
        else if md.val = 1 then a2.val + 2 ^ 16 * a3.val else d2.val + 2 ^ 16 * d3.val) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  rcases hm32 with rfl | rfl
  · obtain rfl : sext = 0 := by
      rcases hs with rfl | rfl
      · rfl
      · simp [ZMod.val_one] at hsx
    simpa using val_res0 hmm hmd hmmd ha2 ha3 hc2 hc3 hd2 hd3
  · rcases hs with rfl | rfl
    · simp [ZMod.val_one]
    · simp only [one_mul, sub_self, zero_mul, add_zero, ZMod.val_one]
      rw [show (4294967295 : ZMod p) = ((4294967295 : ℕ) : ZMod p) by norm_num,
        val_natCast_of_lt (by omega)]
      norm_num

/-- `bus_a0`, `bus_a1`: a limb of `c` for a division, of `a` otherwise. -/
theorem val_busA [Fact (2 ^ 36 < p)] {dv a0 a1 c0 c1 : ZMod p} (hdv : dv = 0 ∨ dv = 1)
    (ha0 : a0.val < 2 ^ 16) (ha1 : a1.val < 2 ^ 16) (hc0 : c0.val < 2 ^ 16)
    (hc1 : c1.val < 2 ^ 16) :
    (dv * (c0 + c1 * 65536) + (1 - dv) * (a0 + a1 * 65536)).val =
      if dv.val = 1 then c0.val + 2 ^ 16 * c1.val else a0.val + 2 ^ 16 * a1.val := by
  rcases hdv with rfl | rfl
  · simp [val_limb16 ha0 ha1]
  · simp [ZMod.val_one, val_limb16 hc0 hc1]

/-- Two 16-bit chunks make a 32-bit limb. -/
theorem limb_lt {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) : x + 2 ^ 16 * y < 4294967296 := by
  omega

/-- `bus_res1` is a 32-bit limb. -/
theorem res1_lt {s m x : ℕ} (hs : s ≤ 1) (hm : m ≤ 1) (hsx : m = 0 → s = 0) (hx : x < 2 ^ 32) :
    s * (2 ^ 32 - 1) + (1 - m) * x < 4294967296 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl <;> simp <;> omega

/-- The comparison of a remainder check, on boolean signs: `cmpOp`. -/
theorem ltOp_eval {nr nb : ZMod p} (hnr : nr = 0 ∨ nr = 1) (hnb : nb = 0 ∨ nb = 1) :
    (1 - nr) * (1 - nb) * ((OP_LTU : ℕ) : ZMod p) + nr * (1 - nb) * ((OP_LT_ABS_NP : ℕ) : ZMod p) +
        (1 - nr) * nb * ((OP_LT_ABS_PN : ℕ) : ZMod p) + nr * nb * ((OP_GT : ℕ) : ZMod p) =
      ((cmpOp nr.val nb.val : ℕ) : ZMod p) := by
  rcases hnr with rfl | rfl <;> rcases hnb with rfl | rfl <;> simp [cmpOp, ZMod.val_one]

/-- The comparison of a remainder check is one of those Arith relies on. -/
theorem cmpOp_ltMsgs {nr nb : ℕ} : cmpOp nr nb ∈ [OP_LTU, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_GT] := by
  unfold cmpOp; split_ifs <;> simp

/-- An operation of Arith is not `PUBOUT`. -/
theorem arithOp_ne_pubout {o : ℕ} (h : o ∈ mulOps ++ divOps) : o ≠ OP_PUBOUT := by
  simp only [mulOps, divOps, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> decide

-- `simp only` closes some of the cases and leaves one goal in the others, which the linter
-- misreads as `<;>` being needed nowhere.
set_option linter.unusedTactic false in
/-- The constraint on `eq[k]` is the cast of its integer form, on the values of the columns, once
`fab`, `na_fb` and `nb_fa` are what their constraints make them. -/
theorem carried_eval {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {i : ℕ}
    (hi : i < arithAir.N) {κ : ℕ → ℤ}
    (hκ : ∀ j < 7, (κ j : ZMod p) = inst.witness j i)
    (hfab : inst.witness 28 i = 1 - 2 * inst.witness 23 i - 2 * inst.witness 24 i +
      4 * inst.witness 23 i * inst.witness 24 i)
    (hnafb : inst.witness 29 i = inst.witness 23 i * (1 - 2 * inst.witness 24 i))
    (hnbfa : inst.witness 30 i = inst.witness 24 i * (1 - 2 * inst.witness 23 i))
    (j : ℕ) (hj : j < 8) :
    ((arithCarried (inst.witness 23 i).val (inst.witness 24 i).val (inst.witness 25 i).val
      (inst.witness 38 i).val (inst.witness 27 i).val (inst.witness 39 i).val
      (fun j => ((inst.witness (7 + j) i).val : ℤ))
      (fun j => ((inst.witness (11 + j) i).val : ℤ)) (fun j => ((inst.witness (15 + j) i).val : ℤ))
      (fun j => ((inst.witness (19 + j) i).val : ℤ)) κ
      (fun j l => ((inst.witness (7 + j) i).val : ℤ) * ((inst.witness (11 + l) i).val : ℤ)) j : ℤ) :
        ZMod p) = (carried j).eval (arithAir.env publics inst) i := by
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  have k0 := hκ 0 (by norm_num); have k1 := hκ 1 (by norm_num); have k2 := hκ 2 (by norm_num)
  have k3 := hκ 3 (by norm_num); have k4 := hκ 4 (by norm_num); have k5 := hκ 5 (by norm_num)
  have k6 := hκ 6 (by norm_num)
  interval_cases j <;>
  · simp only [carried, Arith.eq, fab, naFb, nbFa, na, nb, np, nr, m32, Arith.div, Arith.a,
      Arith.b, Arith.c, Arith.d, carry, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_one,
      Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r, hfab, hnafb, hnbfa,
      Nat.reduceAdd]
    simp only [arithCarried, arithEq, fabZ, naFbZ, nbFaZ]
    push_cast
    simp only [ZMod.natCast_zmod_val, k0, k1, k2, k3, k4, k5, k6] <;> ring

end Arith

variable [Fact p.Prime]

namespace Arith

/-- A field element equal to a number below `p` has that number as its value. -/
theorem val_of_eq {x : ZMod p} {n : ℕ} (hn : n < p) (h : x = (n : ZMod p)) : x.val = n := by
  rw [h]; exact val_natCast_of_lt hn

end Arith

open Arith in
/-- The remainder check of a division row, by the guarantee of Binary's comparison: if the high
limbs it compares, sign-extended for a negative 32-bit value, are 32-bit, then `|d| < |b|`, as the
comparison its signs choose says. -/
theorem ltCheck_holds [Fact (2 ^ 36 < p)] {channels : Channels (ZMod p)}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)}
    (hg : arithAir.Guarantees channels [ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID,
      OPERATION_BUS_ID] publics inst ltMsgs)
    {i : ℕ} (hi : i < arithAir.N)
    (bNr : inst.witness 38 i = 0 ∨ inst.witness 38 i = 1)
    (bNb : inst.witness 24 i = 0 ∨ inst.witness 24 i = 1)
    (bM32 : inst.witness 27 i = 0 ∨ inst.witness 27 i = 1)
    (hdiv : inst.witness 39 i = 1) (hdz : inst.witness 41 i = 0)
    (hb0 : (inst.witness 11 i).val < 2 ^ 16) (hb1 : (inst.witness 12 i).val < 2 ^ 16)
    (hb2 : (inst.witness 13 i).val < 2 ^ 16) (hb3 : (inst.witness 14 i).val < 2 ^ 16)
    (hd0 : (inst.witness 19 i).val < 2 ^ 16) (hd1 : (inst.witness 20 i).val < 2 ^ 16)
    (hd2 : (inst.witness 21 i).val < 2 ^ 16) (hd3 : (inst.witness 22 i).val < 2 ^ 16)
    (hdhi : (inst.witness 21 i).val + 2 ^ 16 * (inst.witness 22 i).val +
      (inst.witness 27 i).val * (inst.witness 38 i).val * (2 ^ 32 - 1) < 2 ^ 32)
    (hbhi : (inst.witness 13 i).val + 2 ^ 16 * (inst.witness 14 i).val +
      (inst.witness 27 i).val * (inst.witness 24 i).val * (2 ^ 32 - 1) < 2 ^ 32) :
    aluResult 64 (cmpOp (inst.witness 38 i).val (inst.witness 24 i).val)
        ((inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val +
          2 ^ 32 * ((inst.witness 21 i).val + 2 ^ 16 * (inst.witness 22 i).val +
            (inst.witness 27 i).val * (inst.witness 38 i).val * (2 ^ 32 - 1)))
        ((inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val +
          2 ^ 32 * ((inst.witness 13 i).val + 2 ^ 16 * (inst.witness 14 i).val +
            (inst.witness 27 i).val * (inst.witness 24 i).val * (2 ^ 32 - 1))) = 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  have hop := ltOp_eval bNr bNb
  have hcmp := cmpOp_ltMsgs (nr := (inst.witness 38 i).val) (nb := (inst.witness 24 i).val)
  have hlt : cmpOp (inst.witness 38 i).val (inst.witness 24 i).val < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmp
    rcases hcmp with h | h | h | h <;> rw [h] <;> simp [opcodes] <;> omega
  have hopE : ltOp.eval (arithAir.env publics inst) i =
      ((cmpOp (inst.witness 38 i).val (inst.witness 24 i).val : ℕ) : ZMod p) := by
    simp only [ltOp, nr, nb, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Expr.eval_const, Expr.eval_witness, Air.env_witness, Air.env_N, r, Int.cast_natCast]
    exact hop
  -- the guarantee of the comparison: the selector is 1, and its op code one Arith relies on
  have g := BusTerm.assumes_guarantees (t := ltCheck) h_op rfl
    (by simp [ltCheck, Arith.div, divByZero, r, hdiv, hdz]) rfl
    (Air.guarantees_of_rowTerm_msg hg (t := ltCheck)
      (List.mem_filter.2 ⟨by simp [arithAir], by simp [ltCheck]⟩) (by simp [ltCheck]) hi
      (fun _ => ⟨ltOp.eval (arithAir.env publics inst) i, by simp [ltCheck, BusTerm.eval],
        by rw [hopE, val_natCast_of_lt hlt]; exact hcmp⟩))
  simp only [operation] at g
  simp [ltCheck, nr, nb, Arith.d, Arith.b, m32, r, hopE] at g
  simp only [limbs, ZMod.val_one, ZMod.val_zero, mul_zero, add_zero] at g
  rw [val_limb16 hd0 hd1, val_limbExt hd2 hd3 bM32 bNr, val_limb16 hb0 hb1,
    val_limbExt hb2 hb3 bM32 bNb] at g
  -- a modelled operation on 32-bit limbs, so its result is 1
  have hmod : cmpOp (inst.witness 38 i).val (inst.witness 24 i).val ∈ modelledOps :=
    mem_modelledOps_of_alu cmpOp_mem
  obtain ⟨-, gs⟩ := g (by simpa [Nat.mod_eq_of_lt hlt] using hmod) (limb_lt hd0 hd1) hdhi
    (limb_lt hb0 hb1) hbhi
  rw [opSpec_iff (by omega) hmod] at gs
  obtain ⟨gc, -, -⟩ := gs
  rw [(opResult_of_alu cmpOp_mem).1] at gc
  exact gc.symm

open Arith in
/-- The push of a row meets its requirement once its result limbs are 32-bit and make what its
operation, one of Arith's, computes on its operands, with its flag. -/
theorem proveOp_holds [Fact (2 ^ 36 < p)] {channels : Channels (ZMod p)}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)} {i : ℕ}
    (hi : i < arithAir.N) (hop : (inst.witness 34 i).val ∈ mulOps ++ divOps)
    (hres0 : (busRes0.eval (arithAir.env publics inst) i).val < 2 ^ 32)
    (hres1 : (busRes1.eval (arithAir.env publics inst) i).val < 2 ^ 32)
    (hkey : (busRes0.eval (arithAir.env publics inst) i).val +
        2 ^ 32 * (busRes1.eval (arithAir.env publics inst) i).val =
      opResult (inst.witness 34 i).val
        (((busA 0).eval (arithAir.env publics inst) i).val + 2 ^ 32 *
            ((busA 1).eval (arithAir.env publics inst) i).val)
        (((busB 0).eval (arithAir.env publics inst) i).val + 2 ^ 32 *
            ((busB 1).eval (arithAir.env publics inst) i).val))
    (hflag : inst.witness 41 i = (opFlag (inst.witness 34 i).val
        (((busA 0).eval (arithAir.env publics inst) i).val + 2 ^ 32 *
            ((busA 1).eval (arithAir.env publics inst) i).val)
        (((busB 0).eval (arithAir.env publics inst) i).val + 2 ^ 32 *
            ((busB 1).eval (arithAir.env publics inst) i).val) :
          ZMod p)) :
    (proveOp.eval (arithAir.env publics inst) i).Requirements
        (channels OPERATION_BUS_ID) publics := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  have hpub := arithOp_ne_pubout hop
  refine BusTerm.proves_requirements (t := proveOp) h_op rfl rfl fun _ => ?_
  simp only [operation]
  simp only [proveOp, provesOperation, lookupProves, operationMsg, BusTerm.msgOn_getElem, limbs,
    List.cons_append,
    List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ, Arith.op, divByZero,
    Expr.eval_witness, Air.env_witness, Air.env_N, r]
  exact fun _ _ _ _ _ => ⟨hres0, hres1, hkey, hflag, opPublic_of_ne hpub⟩

namespace Arith

/-- A flag whose value is 1 is 1. -/
theorem one_of_val {x : ZMod p} (h : x.val = 1) : x = 1 := by
  rw [eq_val x, h, Nat.cast_one]

/-- A flag whose value is 0 is 0. -/
theorem zero_of_val {x : ZMod p} (h : x.val = 0) : x = 0 := by
  rw [eq_val x, h, Nat.cast_zero]

/-- Four 16-bit chunks, as two 32-bit limbs. -/
theorem chunksN_limbs (x : ℕ → ℕ) :
    chunksN x = x 0 + 2 ^ 16 * x 1 + 2 ^ 32 * (x 2 + 2 ^ 16 * x 3) := by
  unfold chunksN; ring

/-- Four 16-bit chunks make a 64-bit value. -/
theorem chunksN_lt {x : ℕ → ℕ} (h0 : x 0 < 2 ^ 16) (h1 : x 1 < 2 ^ 16) (h2 : x 2 < 2 ^ 16)
    (h3 : x 3 < 2 ^ 16) : chunksN x < 2 ^ 64 := by
  unfold chunksN; omega

/-- The sign of a 64-bit value is the top bit of its highest chunk. -/
theorem top64 {x : ℕ → ℕ} (h0 : x 0 < 2 ^ 16) (h1 : x 1 < 2 ^ 16) (h2 : x 2 < 2 ^ 16) :
    2 ^ 15 ≤ x 3 ↔ 2 ^ 63 ≤ chunksN x := by
  unfold chunksN; omega

/-- The sign of a 32-bit value is the top bit of its high chunk. -/
theorem top32 {lo hi : ℕ} (h : lo < 2 ^ 16) : 2 ^ 15 ≤ hi ↔ 2 ^ 31 ≤ lo + 2 ^ 16 * hi := by
  omega

omit [Fact p.Prime] in
/-- The messages of the buses other than the operation bus are all relied on. -/
theorem ltMsgs_of_ne {bus : ℕ} (h : bus ≠ OPERATION_BUS_ID) (msg : Array (ZMod p)) :
    ltMsgs bus msg :=
  fun h' => absurd h' h

end Arith

-- A row reads every column and every constraint of the AIR, which takes more than the default
-- heartbeats to elaborate.
set_option maxHeartbeats 1000000 in
open Arith in
/-- On every row, the operation Arith proves is the one ZisK's emulator computes. -/
theorem arithAir_row [Fact (2 ^ 36 < p)] {channels : Channels (ZMod p)}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_BUS_ID = arithRange.toRaw) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)}
    (hc : arithAir.ConstraintsHold publics inst)
    (hg : arithAir.Guarantees channels [ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID,
      OPERATION_BUS_ID] publics inst ltMsgs)
    {i : ℕ} (hi : i < arithAir.N) :
    (proveOp.eval (arithAir.env publics inst) i).Requirements
        (channels OPERATION_BUS_ID) publics := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  -- the constraints of the row
  have holds (e : Expr) (he : e ∈ arithAir.constraints) : e.eval
    (arithAir.env publics inst) i = 0 :=
    hc e he i hi
  have bool (x : Expr) (hx : boolean x ∈ arithAir.constraints) :
      x.eval (arithAir.env publics inst) i = 0 ∨ x.eval (arithAir.env publics inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bool' (x : Expr) (hx : x * (x - 1) ∈ arithAir.constraints) :
      x.eval (arithAir.env publics inst) i = 0 ∨ x.eval (arithAir.env publics inst) i = 1 := by
    have e := holds _ hx
    simp only [Expr.eval_mul, Expr.eval_sub, Expr.eval_one] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  have bRz := bool resultIsZero (by simp [arithAir])
  have bRemz := bool remainderIsZero (by simp [arithAir])
  have bSigned := bool signed (by simp [arithAir])
  have bDz := bool divByZero (by simp [arithAir])
  have bDov := bool divOverflow (by simp [arithAir])
  have bDiv := bool Arith.div (by simp [arithAir])
  have bM32 := bool m32 (by simp [arithAir])
  have bNa := bool na (by simp [arithAir])
  have bNb := bool nb (by simp [arithAir])
  have bNr := bool nr (by simp [arithAir])
  have bNp := bool np (by simp [arithAir])
  have bSext := bool sext (by simp [arithAir])
  have bMul := bool' mainMul (by simp [arithAir])
  have bMd := bool' mainDiv (by simp [arithAir])
  simp only [resultIsZero, remainderIsZero, signed, divByZero, divOverflow, Arith.div, m32, na, nb,
    nr, np, sext, mainMul, mainDiv, Expr.eval_witness, Air.env_witness, Air.env_N, r]
    at bRz bRemz bSigned bDz bDov bDiv bM32 bNa bNb bNr bNp bSext bMul bMd
  have hmmd := holds _ (show mainMul * mainDiv ∈ arithAir.constraints by simp [arithAir])
  have hfab := holds _ (show fab - (1 - 2 * na - 2 * nb + 4 * na * nb) ∈ arithAir.constraints by
    simp [arithAir])
  have hnafb := holds _ (show naFb - na * (1 - 2 * nb) ∈ arithAir.constraints by simp [arithAir])
  have hnbfa := holds _ (show nbFa - nb * (1 - 2 * na) ∈ arithAir.constraints by simp [arithAir])
  have hres1 := holds _ (show busRes1 - (sext * 0xFFFFFFFF + (1 - m32) * busRes1_64) ∈
    arithAir.constraints by simp [arithAir])
  have hcar (j : ℕ) (hj : j < 8) := holds (carried j) (by interval_cases j <;> simp [arithAir])
  simp only [mainMul, mainDiv, Expr.eval_mul, Expr.eval_witness, Air.env_witness, Air.env_N, r]
    at hmmd
  simp [fab, naFb, nbFa, na, nb, r, sub_eq_zero] at hfab hnafb hnbfa
  simp only [busRes1, busRes1_64, secondary, sext, m32, mainMul, mainDiv, Arith.a, Arith.c, Arith.d,
    Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_one, Expr.eval_ofNat, Expr.eval_witness,
    Air.env_witness, Air.env_N, r, sub_eq_zero, Nat.reduceAdd] at hres1
  -- the guarantees of the row: its lookup is a row of the table, and its range checks hold
  have gt := arithTableLookup_guarantees h_table (Air.guarantees_of_rowTerm_msg hg (t := lookupTable)
    (List.mem_filter.2 ⟨by simp [arithAir], by simp [lookupTable]⟩) (by simp [lookupTable]) hi
    (ltMsgs_of_ne (by decide) _))
  have rg (rid v : Expr) (ht : arithRangeCheck rid v ∈ arithAir.busTerms) :=
    arithRangeCheck_guarantees h_range (Air.guarantees_of_rowTerm_msg hg
      (t := arithRangeCheck rid v) (List.mem_filter.2 ⟨ht, by simp⟩) (by simp) hi
      (ltMsgs_of_ne (by simp [OPERATION_BUS_ID, ARITH_RANGE_TABLE_BUS_ID]) _))
  have r16 (v : Expr) (ht : arithRangeCheck (.const ARITH_RANGE_16_BITS) v ∈ arithAir.busTerms) :
      (v.eval (arithAir.env publics inst) i).val < 2 ^ 16 :=
    (InArithRange.of_slot (s := 3) (by omega) (by norm_num) (by simp [ARITH_RANGE_16_BITS])
      (rg _ _ ht)).lt
  have hk (j : ℕ) (hj : j < 7) :
      ∃ k : ℤ, -(MAX_CARRY : ℤ) ≤ k ∧ k ≤ MAX_CARRY ∧ (k : ZMod p) = inst.witness j i := by
    have hmem : arithRangeCheck (.const ARITH_RANGE_CARRY) (carry j) ∈ arithAir.busTerms :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
    obtain ⟨k, h1, h2, h3⟩ := carry_of_check (by omega) (by simp)
      (rg (.const ARITH_RANGE_CARRY) (carry j) hmem)
    exact ⟨k, h1, h2, by simpa [carry, r] using h3.symm⟩
  choose! κ hκ using hk
  -- the flags, as numbers
  have vM32 := val_bool bM32; have vNa := val_bool bNa; have vNb := val_bool bNb
  have vNp := val_bool bNp; have vNr := val_bool bNr; have vSext := val_bool bSext
  have vMul := val_bool bMul; have vMd := val_bool bMd; have vSigned := val_bool bSigned
  have vRz := val_bool bRz; have vRemz := val_bool bRemz; have vDz := val_bool bDz
  have vDov := val_bool bDov; have vDiv := val_bool bDiv
  have hF : (flags.eval (arithAir.env publics inst) i).val = (inst.witness 27 i).val +
      2 * (inst.witness 39 i).val + 4 * (inst.witness 23 i).val + 8 * (inst.witness 24 i).val +
      16 * (inst.witness 25 i).val + 32 * (inst.witness 38 i).val + 64 * (inst.witness 26 i).val +
      128 * (inst.witness 41 i).val + 256 * (inst.witness 42 i).val +
      512 * (inst.witness 31 i).val + 1024 * (inst.witness 40 i).val +
      2048 * (inst.witness 32 i).val + 4096 * (inst.witness 33 i).val +
      8192 * (inst.witness 43 i).val := by
    have e : flags.eval (arithAir.env publics inst) i = (((inst.witness 27 i).val +
        2 * (inst.witness 39 i).val + 4 * (inst.witness 23 i).val + 8 * (inst.witness 24 i).val +
        16 * (inst.witness 25 i).val + 32 * (inst.witness 38 i).val +
        64 * (inst.witness 26 i).val + 128 * (inst.witness 41 i).val +
        256 * (inst.witness 42 i).val + 512 * (inst.witness 31 i).val +
        1024 * (inst.witness 40 i).val + 2048 * (inst.witness 32 i).val +
        4096 * (inst.witness 33 i).val + 8192 * (inst.witness 43 i).val : ℕ) : ZMod p) := by
      simp [flags, m32, Arith.div, na, nb, np, nr, sext, divByZero, divOverflow, mainMul, mainDiv,
        signed, resultIsZero, remainderIsZero, r]
    rw [e, val_natCast_of_lt (by omega)]
  -- the row of the table it looks up: what it says about the operation and the flags
  simp only [Arith.op, rangeAB, rangeCD, Expr.eval_witness, Air.env_witness, Air.env_N, r] at gt
  have spec := rowSpec_of_mem gt
  simp only [RowSpec] at spec
  obtain ⟨-, sAB, sCD, spec⟩ := spec
  generalize (flags.eval (arithAir.env publics inst) i).val = F at *
  have bits : bit F 0 = (inst.witness 27 i).val ∧ bit F 1 = (inst.witness 39 i).val ∧
      bit F 2 = (inst.witness 23 i).val ∧ bit F 3 = (inst.witness 24 i).val ∧
      bit F 4 = (inst.witness 25 i).val ∧ bit F 5 = (inst.witness 38 i).val ∧
      bit F 6 = (inst.witness 26 i).val ∧ bit F 7 = (inst.witness 41 i).val ∧
      bit F 8 = (inst.witness 42 i).val ∧ bit F 9 = (inst.witness 31 i).val ∧
      bit F 10 = (inst.witness 40 i).val ∧
      bit F 12 = (inst.witness 33 i).val ∧ bit F 13 = (inst.witness 43 i).val := by
    simp only [bit, Nat.reducePow]
    omega
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d12, d13⟩ := bits
  simp only [MulSpec, DivSpec, DivRanges, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d12, d13]
    at spec
  -- the ranges of the chunks: at the slots of the table, or 16-bit
  have slot (rid v : Expr) (s : ℕ) (hs : s < 20) (ht : arithRangeCheck rid v ∈ arithAir.busTerms)
      (hrid : rid.eval (arithAir.env publics inst) i = (s : ZMod p)) :
      InArithRange (slotRange s) (v.eval (arithAir.env publics inst) i).val :=
    InArithRange.of_slot (by omega) hs hrid (rg rid v ht)
  have ia1 := slot (rangeAB + 1) (a 1) ((inst.witness 36 i).val + 1) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeAB, r])
  have ib1 := slot (rangeAB + 3) (b 1) ((inst.witness 36 i).val + 3) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeAB, r])
  have ic1 := slot (rangeCD + 1) (c 1) ((inst.witness 37 i).val + 1) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeCD, r])
  have id1 := slot (rangeCD + 3) (d 1) ((inst.witness 37 i).val + 3) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeCD, r])
  have ia3 := slot rangeAB (a 3) (inst.witness 36 i).val (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeAB, r])
  have ib3 := slot (rangeAB + 2) (b 3) ((inst.witness 36 i).val + 2) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeAB, r])
  have ic3 := slot rangeCD (c 3) (inst.witness 37 i).val (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeCD, r])
  have id3 := slot (rangeCD + 2) (d 3) ((inst.witness 37 i).val + 2) (by omega)
    (by simp [arithAir, chunkChecks]) (by simp [rangeCD, r])
  have ia0 := r16 (a 0) (by simp [arithAir, chunkChecks])
  have ib0 := r16 (b 0) (by simp [arithAir, chunkChecks])
  have ic0 := r16 (c 0) (by simp [arithAir, chunkChecks])
  have id0 := r16 (d 0) (by simp [arithAir, chunkChecks])
  have ia2 := r16 (a 2) (by simp [arithAir, chunkChecks])
  have ib2 := r16 (b 2) (by simp [arithAir, chunkChecks])
  have ic2 := r16 (c 2) (by simp [arithAir, chunkChecks])
  have id2 := r16 (d 2) (by simp [arithAir, chunkChecks])
  simp only [Arith.a, Arith.b, Arith.c, Arith.d, Expr.eval_witness, Air.env_witness, Air.env_N, r,
    Nat.reduceAdd] at ia1 ib1 ic1 id1 ia3 ib3 ic3 id3 ia0 ib0 ic0 id0 ia2 ib2 ic2 id2
  have ha1 := ia1.lt; have hb1 := ib1.lt; have hc1 := ic1.lt; have hd1 := id1.lt
  have ha3 := ia3.lt; have hb3 := ib3.lt; have hc3 := ic3.lt; have hd3 := id3.lt
  -- what the constraints on the divisions say, on numbers
  have ev (e : Expr) (he : e ∈ arithAir.constraints) := holds e he
  have cDzB : (inst.witness 41 i).val = 1 → (inst.witness 11 i).val = 0 ∧
      (inst.witness 12 i).val = 0 ∧ (inst.witness 13 i).val = 0 ∧ (inst.witness 14 i).val = 0 :=
    fun h => by
      have e := ev (divByZero * sumBs) (by simp [arithAir])
      simp [divByZero, sumBs, Arith.b, r, one_of_val h] at e
      exact zero_of_sum4 ib0 hb1 ib2 hb3 e
  have cDzA : (inst.witness 41 i).val = 1 → inst.witness 7 i = 65535 ∧
      inst.witness 8 i = 65535 ∧ inst.witness 9 i = (1 - inst.witness 27 i) * 65535 ∧
      inst.witness 10 i = (1 - inst.witness 27 i) * 65535 := fun h => by
    have e0 := ev (divByZero * (a 0 - 0xFFFF)) (by simp [arithAir])
    have e1 := ev (divByZero * (a 1 - 0xFFFF)) (by simp [arithAir])
    have e2 := ev (divByZero * (a 2 - (1 - m32) * 0xFFFF)) (by simp [arithAir])
    have e3 := ev (divByZero * (a 3 - (1 - m32) * 0xFFFF)) (by simp [arithAir])
    simp only [divByZero, Arith.a, m32, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r, one_of_val h, one_mul,
      sub_eq_zero, Nat.reduceAdd] at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  have cDovB : (inst.witness 42 i).val = 1 → inst.witness 11 i = 65535 ∧
      inst.witness 12 i = 65535 ∧ inst.witness 13 i = (1 - inst.witness 27 i) * 65535 ∧
      inst.witness 14 i = (1 - inst.witness 27 i) * 65535 := fun h => by
    have e0 := ev (divOverflow * (b 0 - 0xFFFF)) (by simp [arithAir])
    have e1 := ev (divOverflow * (b 1 - 0xFFFF)) (by simp [arithAir])
    have e2 := ev (divOverflow * (b 2 - (1 - m32) * 0xFFFF)) (by simp [arithAir])
    have e3 := ev (divOverflow * (b 3 - (1 - m32) * 0xFFFF)) (by simp [arithAir])
    simp only [divOverflow, Arith.b, m32, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r, one_of_val h, one_mul,
      sub_eq_zero, Nat.reduceAdd] at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  have cDovC : (inst.witness 42 i).val = 1 → inst.witness 15 i = 0 ∧
      inst.witness 16 i = inst.witness 27 i * 32768 ∧ inst.witness 17 i = 0 ∧
      inst.witness 18 i = (1 - inst.witness 27 i) * 32768 := fun h => by
    have e0 := ev (divOverflow * c 0) (by simp [arithAir])
    have e1 := ev (divOverflow * (c 1 - m32 * 0x8000)) (by simp [arithAir])
    have e2 := ev (divOverflow * c 2) (by simp [arithAir])
    have e3 := ev (divOverflow * (c 3 - (1 - m32) * 0x8000)) (by simp [arithAir])
    simp only [divOverflow, Arith.c, m32, Expr.eval_mul, Expr.eval_sub, Expr.eval_one,
      Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r, one_of_val h, one_mul,
      sub_eq_zero, Nat.reduceAdd] at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3⟩
  -- a division by a non-zero divisor has one: its chunks do not sum to 0
  have cB : (inst.witness 39 i).val = 1 → (inst.witness 41 i).val = 0 →
      ¬ ((inst.witness 11 i).val = 0 ∧ (inst.witness 12 i).val = 0 ∧
        (inst.witness 13 i).val = 0 ∧ (inst.witness 14 i).val = 0) := fun h h' hb => by
    have e := ev ((Arith.div - divByZero) * (1 - invSumBs * sumBs)) (by simp [arithAir])
    obtain ⟨z0, z1, z2, z3⟩ := hb
    simp [Arith.div, divByZero, invSumBs, sumBs, Arith.b, r, one_of_val h, zero_of_val h',
      zero_of_val z0, zero_of_val z1, zero_of_val z2, zero_of_val z3] at e
  -- the zero flags: a zero product, quotient or remainder
  have cRzM : (inst.witness 33 i).val = 1 → (inst.witness 39 i).val = 0 →
      (inst.witness 15 i).val = 0 ∧ (inst.witness 16 i).val = 0 ∧ (inst.witness 17 i).val = 0 ∧
      (inst.witness 18 i).val = 0 ∧ (inst.witness 19 i).val = 0 ∧ (inst.witness 20 i).val = 0 ∧
      (inst.witness 21 i).val = 0 ∧ (inst.witness 22 i).val = 0 := fun h h' => by
    have e := ev (resultIsZero * (1 - Arith.div) * (sumCs + sumDs)) (by simp [arithAir])
    simp only [resultIsZero, Arith.div, sumCs, sumDs, Arith.c, Arith.d, Expr.eval_mul,
      Expr.eval_sub, Expr.eval_add, Expr.eval_one, Expr.eval_witness, Air.env_witness, Air.env_N,
      r, one_of_val h, zero_of_val h', one_mul, sub_zero, Nat.reduceAdd] at e
    exact zero_of_sum8 ic0 hc1 ic2 hc3 id0 hd1 id2 hd3 e
  have cRzD : (inst.witness 33 i).val = 1 → (inst.witness 39 i).val = 1 →
      (inst.witness 7 i).val = 0 ∧ (inst.witness 8 i).val = 0 ∧ (inst.witness 9 i).val = 0 ∧
      (inst.witness 10 i).val = 0 := fun h h' => by
    have e := ev (resultIsZero * Arith.div * sumAs) (by simp [arithAir])
    simp only [resultIsZero, Arith.div, sumAs, Arith.a, Expr.eval_mul, Expr.eval_add,
      Expr.eval_witness, Air.env_witness, Air.env_N, r, one_of_val h, one_of_val h', one_mul,
      Nat.reduceAdd] at e
    exact zero_of_sum4 ia0 ha1 ia2 ha3 e
  have cRemz : (inst.witness 43 i).val = 1 → (inst.witness 39 i).val = 1 →
      (inst.witness 19 i).val = 0 ∧ (inst.witness 20 i).val = 0 ∧ (inst.witness 21 i).val = 0 ∧
      (inst.witness 22 i).val = 0 := fun h h' => by
    have e := ev (remainderIsZero * Arith.div * sumDs) (by simp [arithAir])
    simp only [remainderIsZero, Arith.div, sumDs, Arith.d, Expr.eval_mul, Expr.eval_add,
      Expr.eval_witness, Air.env_witness, Air.env_N, r, one_of_val h, one_of_val h', one_mul,
      Nat.reduceAdd] at e
    exact zero_of_sum4 id0 hd1 id2 hd3 e
  -- the high limbs of the operands of a 32-bit operation are 0
  have hhiA : (inst.witness 27 i).val = 1 → ((busA 1).eval (arithAir.env publics inst) i).val = 0 :=
    fun h => by
      have e := ev (m32 * busA 1) (by simp [arithAir])
      simp only [Expr.eval_mul, m32, Expr.eval_witness, Air.env_witness, Air.env_N, r,
        one_of_val h, one_mul] at e
      rw [e, ZMod.val_zero]
  have hhiB : (inst.witness 27 i).val = 1 → ((busB 1).eval (arithAir.env publics inst) i).val = 0 :=
    fun h => by
      have e := ev (m32 * busB 1) (by simp [arithAir])
      simp only [Expr.eval_mul, m32, Expr.eval_witness, Air.env_witness, Air.env_N, r,
        one_of_val h, one_mul] at e
      rw [e, ZMod.val_zero]
  -- the quotient and the remainder of a 32-bit division have no high half
  have hhiAD : (inst.witness 27 i).val = 1 → (inst.witness 9 i).val = 0 ∧
      (inst.witness 10 i).val = 0 ∧ (inst.witness 21 i).val = 0 ∧ (inst.witness 22 i).val = 0 :=
    fun h => by
      have e := ev (m32 * (a 2 + a 3 + d 2 + d 3)) (by simp [arithAir])
      simp only [Expr.eval_mul, Expr.eval_add, m32, Arith.a, Arith.d, Expr.eval_witness,
        Air.env_witness, Air.env_N, r, one_of_val h, one_mul, Nat.reduceAdd] at e
      exact zero_of_sum4 ia2 ha3 id2 hd3 e
  -- the limbs on the bus
  have eA0 : ((busA 0).eval (arithAir.env publics inst) i).val = if (inst.witness 39 i).val = 1 then
      (inst.witness 15 i).val + 2 ^ 16 * (inst.witness 16 i).val
      else (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val := by
    simp only [busA, Arith.div, Arith.a, Arith.c, Expr.eval_add, Expr.eval_sub, Expr.eval_mul,
      Expr.eval_one, Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r,
      Nat.reduceAdd, Nat.reduceMul]
    exact val_busA bDiv ia0 ha1 ic0 hc1
  have eA1 : ((busA 1).eval (arithAir.env publics inst) i).val = if (inst.witness 39 i).val = 1 then
      (inst.witness 17 i).val + 2 ^ 16 * (inst.witness 18 i).val
      else (inst.witness 9 i).val + 2 ^ 16 * (inst.witness 10 i).val := by
    simp only [busA, Arith.div, Arith.a, Arith.c, Expr.eval_add, Expr.eval_sub, Expr.eval_mul,
      Expr.eval_one, Expr.eval_ofNat, Expr.eval_witness, Air.env_witness, Air.env_N, r,
      Nat.reduceAdd, Nat.reduceMul]
    exact val_busA bDiv ia2 ha3 ic2 hc3
  have eB0 : ((busB 0).eval (arithAir.env publics inst) i).val =
      (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val := by
    simp only [busB, Arith.b, Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat, Expr.eval_witness,
      Air.env_witness, Air.env_N, r, Nat.reduceAdd, Nat.reduceMul]
    exact val_limb16 ib0 hb1
  have eB1 : ((busB 1).eval (arithAir.env publics inst) i).val =
      (inst.witness 13 i).val + 2 ^ 16 * (inst.witness 14 i).val := by
    simp only [busB, Arith.b, Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat, Expr.eval_witness,
      Air.env_witness, Air.env_N, r, Nat.reduceAdd, Nat.reduceMul]
    exact val_limb16 ib2 hb3
  have eR0 : (busRes0.eval (arithAir.env publics inst) i).val = if (inst.witness 31 i).val = 1 then
      (inst.witness 15 i).val + 2 ^ 16 * (inst.witness 16 i).val
      else if (inst.witness 40 i).val = 1 then
        (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val
      else (inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val := by
    simp only [busRes0, secondary, mainMul, mainDiv, Arith.a, Arith.c, Arith.d, Expr.eval_add,
      Expr.eval_sub, Expr.eval_mul, Expr.eval_one, Expr.eval_ofNat, Expr.eval_witness,
      Air.env_witness, Air.env_N, r, Nat.reduceAdd]
    exact val_res0 bMul bMd hmmd ia0 ha1 ic0 hc1 id0 hd1
  have hsx : (inst.witness 27 i).val = 0 → (inst.witness 26 i).val = 0 := fun h => by
    rcases spec with ⟨-, -, -, -, -, -, -, -, -, -, -, -, sSx, -⟩ | ⟨⟨-, -, -, -, -, -, -, -, -, -, -,
      dSx⟩, -⟩
    · exact sSx h
    · exact dSx h
  have eR1 : (busRes1.eval (arithAir.env publics inst) i).val = (inst.witness 26 i).val *
    (2 ^ 32 - 1) +
      (1 - (inst.witness 27 i).val) * (if (inst.witness 31 i).val = 1 then
        (inst.witness 17 i).val + 2 ^ 16 * (inst.witness 18 i).val
      else if (inst.witness 40 i).val = 1 then
        (inst.witness 9 i).val + 2 ^ 16 * (inst.witness 10 i).val
      else (inst.witness 21 i).val + 2 ^ 16 * (inst.witness 22 i).val) := by
    simp only [busRes1, Expr.eval_witness, Air.env_witness, Air.env_N, r]
    rw [hres1]
    exact val_res1 bSext bM32 bMul bMd hmmd hsx ia2 ha3 ic2 hc3 id2 hd3
  have lR0 : (busRes0.eval (arithAir.env publics inst) i).val < 2 ^ 32 := by
    rw [eR0]; split_ifs <;> omega
  have lR1 : (busRes1.eval (arithAir.env publics inst) i).val < 2 ^ 32 := by
    rw [eR1]
    exact res1_lt vSext vM32 hsx (by split_ifs <;> omega)
  -- the chunk equations, on integers
  have hint := arith_identity hp (na := ((inst.witness 23 i).val : ℤ))
    (nb := ((inst.witness 24 i).val : ℤ)) (np := ((inst.witness 25 i).val : ℤ))
    (nr := ((inst.witness 38 i).val : ℤ)) (m32 := ((inst.witness 27 i).val : ℤ))
    (dv := ((inst.witness 39 i).val : ℤ))
    (a := fun j => ((inst.witness (7 + j) i).val : ℤ))
    (b := fun j => ((inst.witness (11 + j) i).val : ℤ))
    (c := fun j => ((inst.witness (15 + j) i).val : ℤ))
    (d := fun j => ((inst.witness (19 + j) i).val : ℤ)) (k := κ)
    (P := fun j l => ((inst.witness (7 + j) i).val : ℤ) * ((inst.witness (11 + l) i).val : ℤ))
    (int_bool vNa) (int_bool vNb) (int_bool vNp) (int_bool vNr) (int_bool vM32) (int_bool vDiv)
    (fun h => by
      have h' : (inst.witness 39 i).val = 0 := by exact_mod_cast h
      rcases spec with ⟨-, -, h5, -⟩ | ⟨⟨-, h1, -⟩, -⟩
      · exact_mod_cast h5
      · omega)
    (fun h hm => by
      have h' : (inst.witness 39 i).val = 0 := by exact_mod_cast h
      have hm' : (inst.witness 27 i).val = 1 := by exact_mod_cast hm
      rcases spec with ⟨-, -, -, -, -, -, -, -, -, -, -, sW, -⟩ | ⟨⟨-, h1, -⟩, -⟩
      · obtain ⟨e1, e2, e3⟩ := sW hm'
        exact ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3⟩
      · omega)
    (fun j hj => by
      interval_cases j
      exacts [int_chunk ia0, int_chunk ha1, int_chunk ia2, int_chunk ha3])
    (fun j hj => by
      interval_cases j
      exacts [int_chunk ib0, int_chunk hb1, int_chunk ib2, int_chunk hb3])
    (fun j hj => by
      interval_cases j
      exacts [int_chunk ic0, int_chunk hc1, int_chunk ic2, int_chunk hc3])
    (fun j hj => by
      interval_cases j
      exacts [int_chunk id0, int_chunk hd1, int_chunk id2, int_chunk hd3])
    (fun j hj => ⟨by simpa [MAX_CARRY] using (hκ j hj).1, by simpa [MAX_CARRY] using (hκ j hj).2.1⟩)
    (fun _ _ => rfl)
    (fun j hj => (carried_eval hi (fun j hj => (hκ j hj).2.2) hfab hnafb hnbfa j hj).trans
      (hcar j hj))
  -- in numbers: four chunks each
  have e4 (o : ℕ) : (chunks4 fun j => ((inst.witness (o + j) i).val : ℤ)) =
      ((chunksN fun j => (inst.witness (o + j) i).val : ℕ) : ℤ) := by
    simp [chunks4, chunksN]
  rcases spec with ⟨sOp, sDiv, sNr, sDz, -, sMd, -, sM32, sMul, sNeg, sZero, sW, sSx, sUa, sUb,
    sSa, sSb, sSc⟩ | ⟨⟨dOp, dDiv, dMm, dW, dMd, dU, dDz, dDov, dNorm, dRz, dRemz, -⟩,
    dSa64, dSa32, dSu, dSr⟩
  · -- a multiplication: what `mul_result` says
    have hop : (inst.witness 34 i).val ∈ mulOps := by
      rcases sOp with h | h | h | h | h | h <;> simp [h, mulOps]
    rw [show ((inst.witness 39 i).val : ℤ) = 0 by exact_mod_cast sDiv,
      show ((inst.witness 38 i).val : ℤ) = 0 by exact_mod_cast sNr] at hint
    have hmf := mul_form (int_bool vM32) (fun h => by
      obtain ⟨e1, e2, e3⟩ := sW (by exact_mod_cast h)
      simp [e1, e2, e3]) hint
    rw [e4, e4, e4, e4] at hmf
    have key := mul_result (op := (inst.witness 34 i).val) (rz := (inst.witness 33 i).val)
      (a := fun j => (inst.witness (7 + j) i).val) (b := fun j => (inst.witness (11 + j) i).val)
      (c := fun j => (inst.witness (15 + j) i).val) (d := fun j => (inst.witness (19 + j) i).val)
      vM32 vNa vNb vNp vSext vMul
      (fun j hj => by interval_cases j; exacts [ia0, ha1, ia2, ha3])
      (fun j hj => by interval_cases j; exacts [ib0, hb1, ib2, hb3])
      (fun j hj => by interval_cases j; exacts [ic0, hc1, ic2, hc3])
      (fun j hj => by interval_cases j; exacts [id0, hd1, id2, hd3])
      hmf sOp sM32 sMul sNeg sZero sW sSx sUa sUb
      (fun hop => sign_of_slot vNa (sSa hop) ia3) (fun hop => sign_of_slot vNb (sSb hop) ib3)
      (fun hop => sign_of_slot vSext (sSc hop) ic1)
      (fun h => by
        obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := cRzM h sDiv
        simp [chunksN, z0, z1, z2, z3, z4, z5, z6, z7])
      (fun h => by
        have e := hhiA h
        have e' := hhiB h
        rw [eA1] at e
        rw [eB1] at e'
        split_ifs at e with hh
        · exact absurd hh (by rw [sDiv]; decide)
        · obtain ⟨z0, z1⟩ : (inst.witness 9 i).val = 0 ∧ (inst.witness 10 i).val = 0 := by
            clear * - e; omega
          obtain ⟨z2, z3⟩ : (inst.witness 13 i).val = 0 ∧ (inst.witness 14 i).val = 0 := by
            clear * - e'; omega
          exact ⟨z0, z1, z2, z3⟩)
    simp only [chunksN_limbs, Nat.reduceAdd] at key
    refine proveOp_holds h_op hi (List.mem_append_left _ hop) lR0 lR1 ?_ ?_
    · rw [eR0, eR1, eA0, eA1, eB0, eB1]
      simp only [sMd, sDiv, Nat.zero_ne_one, ↓reduceIte]
      exact key
    · rw [(opResult_of_mul hop).2, zero_of_val sDz, Nat.cast_zero]
  · -- a division: what `div_result64` or `div_result32` says
    have hop : (inst.witness 34 i).val ∈ divOps := by
      rcases dOp with h | h | h | h | h | h | h | h <;> simp [h, divOps]
    have oDiv : inst.witness 39 i = 1 := one_of_val dDiv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 vM32 with hm0 | hm1
    · -- a 64-bit division
      have hop4 : (inst.witness 34 i).val = OP_DIVU ∨ (inst.witness 34 i).val = OP_REMU ∨
          (inst.witness 34 i).val = OP_DIV ∨ (inst.witness 34 i).val = OP_REM := by
        rcases dOp with h | h | h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        all_goals exact absurd (dW.2 (by simp [h])) (by rw [hm0]; decide)
      -- the operands and the results, as numbers
      have zA := chunksN_lt (x := fun j => (inst.witness (7 + j) i).val) ia0 ha1 ia2 ha3
      have zB := chunksN_lt (x := fun j => (inst.witness (11 + j) i).val) ib0 hb1 ib2 hb3
      have zC := chunksN_lt (x := fun j => (inst.witness (15 + j) i).val) ic0 hc1 ic2 hc3
      have zD := chunksN_lt (x := fun j => (inst.witness (19 + j) i).val) id0 hd1 id2 hd3
      -- a zero divisor: `b = 0`, and the quotient all ones
      have cDz : (inst.witness 41 i).val = 1 → (chunksN fun j => (inst.witness (11 + j) i).val) = 0 ∧
          (chunksN fun j => (inst.witness (7 + j) i).val) = 2 ^ 64 - 1 := fun h => by
        obtain ⟨z0, z1, z2, z3⟩ := cDzB h
        obtain ⟨e0, e1, e2, e3⟩ := cDzA h
        rw [zero_of_val hm0, sub_zero, one_mul] at e2 e3
        have v0 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e0)
        have v1 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e1)
        have v2 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e2)
        have v3 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e3)
        simp only [chunksN, Nat.reduceAdd, z0, z1, z2, z3, v0, v1, v2, v3]
        norm_num
      -- an overflow: `b = -1` and `c = -2⁶³`
      have cDov : (inst.witness 42 i).val = 1 →
          (chunksN fun j => (inst.witness (11 + j) i).val) = 2 ^ 64 - 1 ∧
          (chunksN fun j => (inst.witness (15 + j) i).val) = 2 ^ 63 := fun h => by
        obtain ⟨e0, e1, e2, e3⟩ := cDovB h
        obtain ⟨f0, f1, f2, f3⟩ := cDovC h
        rw [zero_of_val hm0, sub_zero, one_mul] at e2 e3 f3
        rw [zero_of_val hm0, zero_mul] at f1
        have v0 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e0)
        have v1 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e1)
        have v2 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e2)
        have v3 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e3)
        have w3 := val_of_eq (p := p) (n := 32768) (by omega) (by simpa using f3)
        simp only [chunksN, Nat.reduceAdd, v0, v1, v2, v3, f0, f1, f2, w3, ZMod.val_zero]
        norm_num
      have cB64 : (inst.witness 41 i).val = 0 → (chunksN fun j => (inst.witness (11 + j) i).val) ≠ 0 :=
        fun h hb => cB dDiv h (by
          simp only [chunksN, Nat.reduceAdd] at hb
          clear * - hb; omega)
      have cRz64 : (inst.witness 33 i).val = 1 → (chunksN fun j => (inst.witness (7 + j) i).val) = 0 :=
        fun h => by
          obtain ⟨z0, z1, z2, z3⟩ := cRzD h dDiv
          simp only [chunksN, Nat.reduceAdd, z0, z1, z2, z3]; norm_num
      have cRemz64 : (inst.witness 43 i).val = 1 →
          (chunksN fun j => (inst.witness (19 + j) i).val) = 0 := fun h => by
        obtain ⟨z0, z1, z2, z3⟩ := cRemz h dDiv
        simp only [chunksN, Nat.reduceAdd, z0, z1, z2, z3]; norm_num
      -- the remainder check
      have hlt : (inst.witness 41 i).val = 0 → aluResult 64 (cmpOp (inst.witness 38 i).val
          (inst.witness 24 i).val) (chunksN fun j => (inst.witness (19 + j) i).val)
          (chunksN fun j => (inst.witness (11 + j) i).val) = 1 := fun h => by
        have := ltCheck_holds h_op hg hi bNr bNb bM32 oDiv (zero_of_val h) ib0 hb1 ib2 hb3
          id0 hd1 id2 hd3 (by rw [hm0, zero_mul, zero_mul, add_zero]; exact limb_lt id2 hd3)
          (by rw [hm0, zero_mul, zero_mul, add_zero]; exact limb_lt ib2 hb3)
        simp only [hm0, zero_mul, add_zero] at this
        simpa only [chunksN_limbs, Nat.reduceAdd] using this
      -- the sum of the chunk equations
      rw [show ((inst.witness 39 i).val : ℤ) = 1 by exact_mod_cast dDiv,
        show ((inst.witness 27 i).val : ℤ) = 0 by exact_mod_cast hm0] at hint
      have h64 := div64_form hint
      rw [e4, e4, e4, e4] at h64
      have res := div_result64 (op := (inst.witness 34 i).val) (md := (inst.witness 40 i).val)
        zA zB zC zD vNa vNb vNp vNr vDz vDov vRz vRemz hop4
        (by rw [dMd]; rcases hop4 with h | h | h | h <;> simp [h, opcodes])
        (fun h => dU (by rcases h with h | h <;> simp [h]))
        (fun h => ⟨(dDz h).1, (dDz h).2.1⟩) dDov dNorm dRz dRemz
        (fun h => by
          obtain ⟨s1, s2, s3, s4⟩ := dSa64 h
          exact ⟨(sign_of_slot vNa s1 ia3).trans
              (top64 (x := fun j => (inst.witness (7 + j) i).val) ia0 ha1 ia2),
            (sign_of_slot vNb s2 ib3).trans
              (top64 (x := fun j => (inst.witness (11 + j) i).val) ib0 hb1 ib2),
            (sign_of_slot vNp s3 ic3).trans
              (top64 (x := fun j => (inst.witness (15 + j) i).val) ic0 hc1 ic2),
            (sign_of_slot vNr s4 id3).trans
              (top64 (x := fun j => (inst.witness (19 + j) i).val) id0 hd1 id2)⟩)
        cDz cDov cB64 cRz64 cRemz64 hlt (by push_cast at h64 ⊢; linear_combination h64)
      simp only [chunksN_limbs, Nat.reduceAdd] at res
      refine proveOp_holds h_op hi (List.mem_append_right _ hop) lR0 lR1 ?_ ?_
      · rw [eR0, eR1, eA0, eA1, eB0, eB1, (opResult_of_div hop).1, hm0, hsx hm0, dMm, dDiv]
        have := res.1
        simp only [Nat.zero_ne_one, ↓reduceIte, zero_mul, zero_add, Nat.sub_zero, one_mul]
          at this ⊢
        split_ifs at this ⊢ <;> omega
      · rw [(opResult_of_div hop).2, eB0, eB1, eq_val (inst.witness 41 i), res.2]
    · -- a 32-bit division
      have hopW : (inst.witness 34 i).val = OP_DIVU_W ∨ (inst.witness 34 i).val = OP_REMU_W ∨
          (inst.witness 34 i).val = OP_DIV_W ∨ (inst.witness 34 i).val = OP_REM_W := dW.1 hm1
      -- the high halves of the operands, the quotient and the remainder are 0
      obtain ⟨za2, za3, zd2, zd3⟩ := hhiAD hm1
      obtain ⟨zb2, zb3⟩ : (inst.witness 13 i).val = 0 ∧ (inst.witness 14 i).val = 0 := by
        have e := hhiB hm1
        rw [eB1] at e
        clear * - e; omega
      obtain ⟨zc2, zc3⟩ : (inst.witness 17 i).val = 0 ∧ (inst.witness 18 i).val = 0 := by
        have e := hhiA hm1
        rw [eA1, ite_eq_left dDiv] at e
        clear * - e; omega
      -- the halves, as numbers
      have lA := limb_lt ia0 ha1; have lB := limb_lt ib0 hb1
      have lC := limb_lt ic0 hc1; have lD := limb_lt id0 hd1
      -- what the table says, on the halves
      have tMd : (inst.witness 40 i).val = 1 ↔ ((inst.witness 34 i).val = OP_DIVU_W ∨
          (inst.witness 34 i).val = OP_DIV_W) := by
        rw [dMd]; rcases hopW with h | h | h | h <;> simp [h, opcodes]
      have tU : (inst.witness 34 i).val = OP_DIVU_W ∨ (inst.witness 34 i).val = OP_REMU_W →
          (inst.witness 23 i).val = 0 ∧ (inst.witness 24 i).val = 0 ∧
          (inst.witness 25 i).val = 0 ∧ (inst.witness 38 i).val = 0 ∧
          (inst.witness 42 i).val = 0 ∧
          ((inst.witness 40 i).val = 1 → ((inst.witness 26 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val)) ∧
          ((inst.witness 40 i).val = 0 → ((inst.witness 26 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val)) := fun h => by
        obtain ⟨u1, u2, u3, u4, u5⟩ := dU (by rcases h with h | h <;> simp [h])
        refine ⟨u1, u2, u3, u4, u5, fun hmd => ?_, fun hmd => ?_⟩
        · have hd : (inst.witness 34 i).val = OP_DIVU_W := by
            rcases h with h | h
            · exact h
            · exfalso; rcases tMd.1 hmd with h' | h' <;> rw [h] at h' <;> simp [opcodes] at h'
          exact (sign_of_slot vSext (dSu hd) ia1).trans (top32 ia0)
        · have hd : (inst.witness 34 i).val = OP_REMU_W := by
            rcases h with h | h
            · exfalso; have := tMd.2 (.inl h); omega
            · exact h
          exact (sign_of_slot vSext (dSr hd) id1).trans (top32 id0)
      have sgn : (inst.witness 34 i).val = OP_DIV_W ∨ (inst.witness 34 i).val = OP_REM_W →
          ((inst.witness 23 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val) ∧
          ((inst.witness 24 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val) ∧
          ((inst.witness 25 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 15 i).val + 2 ^ 16 * (inst.witness 16 i).val) ∧
          ((inst.witness 38 i).val = 1 ↔
            2 ^ 31 ≤ (inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val) ∧
          ((inst.witness 40 i).val = 1 → (inst.witness 26 i).val = (inst.witness 23 i).val) ∧
          ((inst.witness 40 i).val = 0 → (inst.witness 26 i).val = (inst.witness 38 i).val) :=
        fun h => by
          obtain ⟨s1, s2, s3, s4, s5, s6⟩ := dSa32 h
          exact ⟨(sign_of_slot vNa s1 ia1).trans (top32 ia0),
            (sign_of_slot vNb s2 ib1).trans (top32 ib0),
            (sign_of_slot vNp s3 ic1).trans (top32 ic0),
            (sign_of_slot vNr s4 id1).trans (top32 id0), s5, s6⟩
      -- what the constraints say, on the halves
      have cDz : (inst.witness 41 i).val = 1 →
          (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val = 0 ∧
          (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val = 2 ^ 32 - 1 := fun h => by
        obtain ⟨z0, z1, -, -⟩ := cDzB h
        obtain ⟨e0, e1, -, -⟩ := cDzA h
        have v0 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e0)
        have v1 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e1)
        rw [z0, z1, v0, v1]; norm_num
      have cDov : (inst.witness 42 i).val = 1 →
          (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val = 2 ^ 32 - 1 ∧
          (inst.witness 15 i).val + 2 ^ 16 * (inst.witness 16 i).val = 2 ^ 31 := fun h => by
        obtain ⟨e0, e1, -, -⟩ := cDovB h
        obtain ⟨f0, f1, -, -⟩ := cDovC h
        rw [one_of_val hm1, one_mul] at f1
        have v0 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e0)
        have v1 := val_of_eq (p := p) (n := 65535) (by omega) (by simpa using e1)
        have w1 := val_of_eq (p := p) (n := 32768) (by omega) (by simpa using f1)
        rw [v0, v1, f0, w1, ZMod.val_zero]; norm_num
      have cB32 : (inst.witness 41 i).val = 0 →
          (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val ≠ 0 := fun h hb =>
        cB dDiv h (by clear * - hb zb2 zb3; omega)
      have cRz32 : (inst.witness 33 i).val = 1 →
          (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val = 0 := fun h => by
        obtain ⟨z0, z1, -, -⟩ := cRzD h dDiv
        rw [z0, z1]; norm_num
      have cRemz32 : (inst.witness 43 i).val = 1 →
          (inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val = 0 := fun h => by
        obtain ⟨z0, z1, -, -⟩ := cRemz h dDiv
        rw [z0, z1]; norm_num
      -- the remainder check
      have hlt : (inst.witness 41 i).val = 0 →
          aluResult 64 (cmpOp (inst.witness 38 i).val (inst.witness 24 i).val)
            ((inst.witness 19 i).val + 2 ^ 16 * (inst.witness 20 i).val +
              2 ^ 32 * ((inst.witness 38 i).val * (2 ^ 32 - 1)))
            ((inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val +
              2 ^ 32 * ((inst.witness 24 i).val * (2 ^ 32 - 1))) = 1 := fun h => by
        have := ltCheck_holds h_op hg hi bNr bNb bM32 oDiv (zero_of_val h) ib0 hb1 ib2 hb3
          id0 hd1 id2 hd3 (by rw [zd2, zd3, hm1]; clear * - vNr; omega)
          (by rw [zb2, zb3, hm1]; clear * - vNb; omega)
        simpa only [hm1, zd2, zd3, zb2, zb3, one_mul, mul_zero, zero_add] using this
      -- the sum of the chunk equations
      rw [show ((inst.witness 39 i).val : ℤ) = 1 by exact_mod_cast dDiv,
        show ((inst.witness 27 i).val : ℤ) = 1 by exact_mod_cast hm1] at hint
      have h32 := div32_form (by simp [za2]) (by simp [za3]) (by simp [zb2]) (by simp [zb3])
        (by simp [zc2]) (by simp [zc3]) (by simp [zd2]) (by simp [zd3]) hint
      simp only [Nat.reduceAdd] at h32
      have res := div_result32 (op := (inst.witness 34 i).val) lA lB lC lD
        vNa vNb vNp vNr vSext vMd vDz vDov vRz vRemz hopW tMd tU
        (fun h => ⟨(dDz h).1, (dDz h).2.1, (dDz h).2.2 hm1⟩) dDov dNorm dRz dRemz sgn
        cDz cDov cB32 cRz32 cRemz32 hlt (by push_cast; linear_combination h32)
      refine proveOp_holds h_op hi (List.mem_append_right _ hop) lR0 lR1 ?_ ?_
      · rw [eR0, eR1, eA0, eA1, eB0, eB1, (opResult_of_div hop).1, hm1, dMm, dDiv, zb2, zb3, zc2,
          zc3]
        have := res.1
        simp only [Nat.zero_ne_one, ↓reduceIte, mul_zero, add_zero, Nat.sub_self, zero_mul]
          at this ⊢
        exact this
      · rw [(opResult_of_div hop).2, eB0, eB1, zb2, zb3, eq_val (inst.witness 41 i), res.2]
        simp

namespace Arith

/-- Every row of the table is a multiplication or a division. -/
theorem op_mem_of_row {r : ℕ × ℕ × ℕ × ℕ} (h : r ∈ arithTableRows) : r.1 ∈ mulOps ++ divOps := by
  revert r
  decide +kernel

end Arith

open Arith in
/-- The remainder check is a pull: its selector, `div · (1 - div_by_zero)`, is 0 or 1. -/
theorem ltCheck_requirements {channels : Channels (ZMod p)}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)}
    (hc : arithAir.ConstraintsHold publics inst) {i : ℕ} (hi : i < arithAir.N) :
    (ltCheck.eval (arithAir.env publics inst) i).Requirements (channels ltCheck.busId) publics := by
  have holds (x : Expr) (hx : boolean x ∈ arithAir.constraints) :
      x.eval (arithAir.env publics inst) i = 0 ∨ x.eval (arithAir.env publics inst) i = 1 := by
    have e := hc _ hx i hi
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bDiv := holds Arith.div (by simp [arithAir])
  have bDz := holds divByZero (by simp [arithAir])
  apply BusTerm.assumes_requirements h_op rfl
  simp only [ltCheck, assumesOperation, lookupAssumes, Expr.eval_mul, Expr.eval_sub, Expr.eval_one]
  rcases bDiv with h | h <;> rcases bDz with h' | h' <;> simp [h, h']

open Arith in
/-- Arith is sound in every system that gives the operation bus, the arithmetic table and the
arithmetic range table their meanings: every multiplication and division it proves is the one
ZisK's emulator computes. It relies on the table, the range table and Binary's comparisons of its
remainder checks. Its lookups are pulls, and its padding is `0 * 0 = 0`. -/
theorem arithAir_soundness [Fact (2 ^ 36 < p)] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_BUS_ID = arithRange.toRaw) :
    arithAir.Soundness channels [ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID, OPERATION_BUS_ID]
      (fun _ _ => True) ltMsgs := by
  have hp := (Fact.out : 2 ^ 36 < p)
  apply Air.soundness_of_rows
  · intro _ inst hc hg i hi x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    simp only [Air.rowTerms, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨ht, hs⟩ := ht
    simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, carryChecks,
      chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
      or_assoc] at ht
    rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [padding] at hs
    · exact arithAir_row h_op h_table h_range hc hg hi
    · exact ltCheck_requirements h_op hc hi
    all_goals first
      | exact arithRangeCheck_requirements h_range _ _ _ _
      | exact arithTableLookup_requirements h_table _ _ _ _ _ _
  · -- the padding: it pulls `padding_size` copies of `0 * 0 = 0`, which is true
    intro _ inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, arithAir, padding, proveOp, ltCheck,
      carryChecks, chunkChecks, lookupTable] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    intro _
    exact (opSpec_iff (by omega) (by simp [modelledOps, mulOps])).2
      ⟨by rw [(opResult_of_mul (by simp [mulOps])).1]; simp [mulResult, opcodes],
        by rw [(opResult_of_mul (by simp [mulOps])).2]; simp, opPublic_of_ne (by simp [opcodes])⟩
  · intros
    trivial

open Arith in
/-- Arith relies on the arithmetic table, its range table and the comparisons of its remainder
checks, which Binary proves on the operation bus. It adds requirements to the operation bus only,
and there to its own operations, the multiplications and divisions, only: by the table, it pushes
no other. -/
def arithFormal [Fact (2 ^ 36 < p)] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_BUS_ID = arithRange.toRaw) :
    FormalAir (ZMod p) channels where
  air := arithAir
  guaranteeBuses := [ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID, OPERATION_BUS_ID]
  guaranteeMsgs := ltMsgs
  soundness := arithAir_soundness channels h_op h_table h_range
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ _ inst _ i _
    simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, carryChecks,
      chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
      or_assoc] at ht
    rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [padding] at hQ
    · simp [proveOp] at hQ
    · simp [ltCheck] at hQ
    all_goals first
      | exact arithRangeCheck_requirements h_range _ _ _ _
      | exact arithTableLookup_requirements h_table _ _ _ _ _ _)
  requirementMsgs := arithMsgs
  groundBuses := [ARITH_TABLE_BUS_ID]
  requirementMsgs_complete := by
    have hp := (Fact.out : 2 ^ 36 < p)
    intro _ inst hc hg m hm _ hmsg
    obtain ⟨t, ht, ⟨hs, i, hi, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hm
    · simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, carryChecks,
        chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
        or_assoc] at ht
      rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [padding] at hs
      · -- the push: its op code is one of Arith's, by the table
        have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
        have gt := arithTableLookup_guarantees h_table (Air.guarantees_of_rowTerm hg
          (t := lookupTable) (List.mem_filter.2 ⟨by simp [arithAir], by simp [lookupTable]⟩)
          (by simp [lookupTable]) hi)
        simp only [Arith.op, Expr.eval_witness, Air.env_witness, Air.env_N, r] at gt
        exact absurd ⟨inst.witness 34 i, by simp [proveOp, BusTerm.eval, Arith.op, r],
          op_mem_of_row gt⟩ hmsg
      · exact ltCheck_requirements h_op hc hi
      all_goals first
        | exact arithRangeCheck_requirements h_range _ _ _ _
        | exact arithTableLookup_requirements h_table _ _ _ _ _ _
    · -- the padding: an `MULU`
      simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, carryChecks,
        chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
        or_assoc] at ht
      rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ⟨(OP_MULU : ZMod p), by simp [padding, BusTerm.eval],
          by rw [val_natCast_of_lt (by simp [opcodes]; omega)]; simp [mulOps]⟩ hmsg
      all_goals simp [proveOp, ltCheck, lookupTable] at hs
end Zisk
