import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Bytes

The number a little-endian list of bytes stands for, and why bitwise operations can be checked
byte by byte: xor commutes with the decomposition.
-/

namespace PilLean.Examples.Utils

/-- The number the little-endian bytes `[b₀, b₁, …]` stand for: `b₀ + 2⁸ b₁ + 2¹⁶ b₂ + …`. -/
def bytesValue : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 ^ 8 * bytesValue bs

/-- Xor of two numbers split at bit `k`: the low and high parts are xored separately. -/
theorem xor_split {k a b a' b' : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * a') ^^^ (b + 2 ^ k * b') = (a ^^^ b) + 2 ^ k * (a' ^^^ b') := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have mod (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) % 2 ^ k = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have div (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) / 2 ^ k = y := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hx, zero_add]
  conv_lhs => rw [← Nat.mod_add_div ((a + 2 ^ k * a') ^^^ (b + 2 ^ k * b')) (2 ^ k)]
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, mod a a' ha, mod b b' hb, div a a' ha,
    div b b' hb]

/-- Xor of two byte decompositions is the decomposition of the bytewise xor. -/
theorem xor_bytesValue :
    ∀ (as bs : List ℕ), as.length = bs.length → (∀ x ∈ as, x < 2 ^ 8) → (∀ x ∈ bs, x < 2 ^ 8) →
      bytesValue as ^^^ bytesValue bs = bytesValue (List.zipWith (· ^^^ ·) as bs)
  | [], [], _, _, _ => by simp [bytesValue]
  | a :: as, b :: bs, hlen, ha, hb => by
    simp only [bytesValue, List.zipWith_cons_cons]
    rw [xor_split (ha a (by simp)) (hb b (by simp)),
      xor_bytesValue as bs (by simpa using hlen) (fun x hx => ha x (by simp [hx]))
        (fun x hx => hb x (by simp [hx]))]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/-- And of two numbers split at bit `k`: the low and high parts are anded separately. -/
theorem and_split {k a b a' b' : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * a') &&& (b + 2 ^ k * b') = (a &&& b) + 2 ^ k * (a' &&& b') := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have mod (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) % 2 ^ k = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have div (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) / 2 ^ k = y := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hx, zero_add]
  conv_lhs => rw [← Nat.mod_add_div ((a + 2 ^ k * a') &&& (b + 2 ^ k * b')) (2 ^ k)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, mod a a' ha, mod b b' hb, div a a' ha,
    div b b' hb]

/-- And of two byte decompositions is the decomposition of the bytewise and. -/
theorem and_bytesValue :
    ∀ (as bs : List ℕ), as.length = bs.length → (∀ x ∈ as, x < 2 ^ 8) → (∀ x ∈ bs, x < 2 ^ 8) →
      bytesValue as &&& bytesValue bs = bytesValue (List.zipWith (· &&& ·) as bs)
  | [], [], _, _, _ => by simp [bytesValue]
  | a :: as, b :: bs, hlen, ha, hb => by
    simp only [bytesValue, List.zipWith_cons_cons]
    rw [and_split (ha a (by simp)) (hb b (by simp)),
      and_bytesValue as bs (by simpa using hlen) (fun x hx => ha x (by simp [hx]))
        (fun x hx => hb x (by simp [hx]))]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

end PilLean.Examples.Utils
