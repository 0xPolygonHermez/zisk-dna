import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Arithmetic in `ZMod p`

Facts about natural-number representatives (`ZMod.val`) that AIR proofs use to move from field
equations to equations on numbers, when nothing wraps around `p`.
-/

namespace PilLean.Examples.Utils

variable {p : ℕ}

/-- A natural number below `p` is determined by its image in `ZMod p`. -/
theorem natCast_inj {m n : ℕ} (hm : m < p) (hn : n < p) (h : (m : ZMod p) = n) : m = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h
  exact h

/-- The value of a natural number below `p`. -/
theorem val_natCast_of_lt {n : ℕ} (h : n < p) : (n : ZMod p).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- Two 16-bit chunks recombine to a 32-bit value without wrapping. -/
theorem val_chunks [Fact p.Prime] [Fact (2 ^ 36 < p)] {l h : ZMod p} (rl : l.val < 2 ^ 16)
    (rh : h.val < 2 ^ 16) : (h * 2 ^ 16 + l).val = h.val * 2 ^ 16 + l.val := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : h * 2 ^ 16 + l = ((h.val * 2 ^ 16 + l.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [e, val_natCast_of_lt (by omega)]

/-- Four bytes recombine to a 32-bit value without wrapping. -/
theorem val_bytes4 [Fact p.Prime] [Fact (2 ^ 36 < p)] {x0 x1 x2 x3 : ZMod p}
    (h0 : x0.val < 2 ^ 8) (h1 : x1.val < 2 ^ 8) (h2 : x2.val < 2 ^ 8) (h3 : x3.val < 2 ^ 8) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 =
      ((x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [e, val_natCast_of_lt (by omega)]

/-- A boolean field element is `0` or `1`. -/
theorem val_le_one_of_bool [Fact p.Prime] {x : ZMod p} (h : x * (1 - x) = 0) : x.val ≤ 1 := by
  rcases mul_eq_zero.1 h with h | h
  · simp [h]
  · rw [sub_eq_zero] at h
    rw [← h, ZMod.val_one]

end PilLean.Examples.Utils
