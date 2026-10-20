import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Bytes

The number a little-endian list of bytes stands for, and why operations can be checked byte by
byte: bitwise operations commute with the decomposition, and comparisons are carry chains that run
from the low byte up, the highest byte that differs deciding.
-/

namespace PilLean.Utils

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

/-! ## Comparisons -/

/-- Comparing `a · M + x` with `b · M + y`, where `x, y < M`, is comparing `a` with `b`, and `x`
with `y` when `a = b`. -/
theorem lex_lt {M a b x y : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x < b * M + y ↔ a < b ∨ (a = b ∧ x < y) := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    constructor
    · intro; exact .inl h
    · intro; omega
  · simp
  · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    constructor
    · intro; omega
    · rintro (h' | ⟨h', _⟩) <;> omega

/-- `a · M + x = b · M + y`, where `x, y < M`, exactly when `a = b` and `x = y`. -/
theorem lex_eq {M a b x y : ℕ} (hx : x < M) (hy : y < M) :
    a * M + x = b * M + y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    have h1 := (lex_lt (a := a) (b := b) hx hy).not.1 (by omega)
    have h2 := (lex_lt (a := b) (b := a) hy hx).not.1 (by omega)
    omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- One step of the less-than chain: byte `a` against byte `b`, given `cin`, whether the lower
bytes of the first number are less than those of the second. -/
def ltStep (a b cin : ℕ) : ℕ := if a < b then 1 else if a = b then cin else 0

/-- The less-than chain over two little-endian byte lists, from the carry `cin` up. -/
def ltChain : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, cin => ltChain as bs (ltStep a b cin)
  | _, _, cin => cin

/-- One step of the not-equal chain: byte `a` against byte `b`, given `cin`, whether the lower
bytes differ. -/
def neStep (a b cin : ℕ) : ℕ := if cin = 0 ∧ a = b then 0 else 1

/-- The not-equal chain over two little-endian byte lists, from the carry `cin` up. -/
def neChain : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, cin => neChain as bs (neStep a b cin)
  | _, _, cin => cin

/-- A less-than step adds a higher digit to the comparison. -/
theorem ltStep_lex {M a b x y : ℕ} (hx : x < M) (hy : y < M) :
    ltStep a b (if x < y then 1 else 0) = if a * M + x < b * M + y then 1 else 0 := by
  simp only [lex_lt hx hy]
  unfold ltStep
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · simp
  · simp [h.ne', Nat.not_lt.2 h.le]

/-- A not-equal step adds a higher digit to the comparison. -/
theorem neStep_lex {M a b x y : ℕ} (hx : x < M) (hy : y < M) :
    neStep a b (if x = y then 0 else 1) = if a * M + x = b * M + y then 0 else 1 := by
  simp only [lex_eq hx hy]
  unfold neStep
  by_cases h : x = y <;> by_cases h' : a = b <;> simp [h, h']

/-- The less-than chain compares the numbers the bytes stand for, above the lower part
`x < M` against `y < M`. -/
theorem ltChain_lex : ∀ (as bs : List ℕ), as.length = bs.length → (∀ v ∈ as, v < 2 ^ 8) →
    (∀ v ∈ bs, v < 2 ^ 8) → ∀ {M x y : ℕ}, x < M → y < M →
      ltChain as bs (if x < y then 1 else 0) =
        if bytesValue as * M + x < bytesValue bs * M + y then 1 else 0
  | [], [], _, _, _, _, _, _, _, _ => by simp [ltChain, bytesValue]
  | a :: as, b :: bs, hlen, ha, hb, M, x, y, hx, hy => by
    have ha' := ha a (by simp)
    have hb' := hb b (by simp)
    have hxa := Nat.mul_le_mul_right M (show a ≤ 2 ^ 8 - 1 by omega)
    have hyb := Nat.mul_le_mul_right M (show b ≤ 2 ^ 8 - 1 by omega)
    simp only [ltChain]
    rw [ltStep_lex hx hy, ltChain_lex as bs (by simpa using hlen)
      (fun v hv => ha v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
      (M := 2 ^ 8 * M) (by omega) (by omega)]
    rw [show bytesValue as * (2 ^ 8 * M) + (a * M + x) = bytesValue (a :: as) * M + x by
        simp only [bytesValue]; ring,
      show bytesValue bs * (2 ^ 8 * M) + (b * M + y) = bytesValue (b :: bs) * M + y by
        simp only [bytesValue]; ring]
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen

/-- The not-equal chain compares the numbers the bytes stand for, above the lower part `x < M`
against `y < M`. -/
theorem neChain_lex : ∀ (as bs : List ℕ), as.length = bs.length → (∀ v ∈ as, v < 2 ^ 8) →
    (∀ v ∈ bs, v < 2 ^ 8) → ∀ {M x y : ℕ}, x < M → y < M →
      neChain as bs (if x = y then 0 else 1) =
        if bytesValue as * M + x = bytesValue bs * M + y then 0 else 1
  | [], [], _, _, _, _, _, _, _, _ => by simp [neChain, bytesValue]
  | a :: as, b :: bs, hlen, ha, hb, M, x, y, hx, hy => by
    have ha' := ha a (by simp)
    have hb' := hb b (by simp)
    have hxa := Nat.mul_le_mul_right M (show a ≤ 2 ^ 8 - 1 by omega)
    have hyb := Nat.mul_le_mul_right M (show b ≤ 2 ^ 8 - 1 by omega)
    simp only [neChain]
    rw [neStep_lex hx hy, neChain_lex as bs (by simpa using hlen)
      (fun v hv => ha v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
      (M := 2 ^ 8 * M) (by omega) (by omega)]
    rw [show bytesValue as * (2 ^ 8 * M) + (a * M + x) = bytesValue (a :: as) * M + x by
        simp only [bytesValue]; ring,
      show bytesValue bs * (2 ^ 8 * M) + (b * M + y) = bytesValue (b :: bs) * M + y by
        simp only [bytesValue]; ring]
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen

/-- From no carry, the less-than chain says whether the first number is less than the second. -/
theorem ltChain_bytesValue (as bs : List ℕ) (hlen : as.length = bs.length)
    (ha : ∀ v ∈ as, v < 2 ^ 8) (hb : ∀ v ∈ bs, v < 2 ^ 8) :
    ltChain as bs 0 = if bytesValue as < bytesValue bs then 1 else 0 := by
  simpa using ltChain_lex as bs hlen ha hb (M := 1) (x := 0) (y := 0) one_pos one_pos

/-- From no carry, the not-equal chain says whether the numbers differ. -/
theorem neChain_bytesValue (as bs : List ℕ) (hlen : as.length = bs.length)
    (ha : ∀ v ∈ as, v < 2 ^ 8) (hb : ∀ v ∈ bs, v < 2 ^ 8) :
    neChain as bs 0 = if bytesValue as = bytesValue bs then 0 else 1 := by
  simpa using neChain_lex as bs hlen ha hb (M := 1) (x := 0) (y := 0) one_pos one_pos

/-! ## Signed comparison -/

/-- A 64-bit number as a signed integer, in two's complement. -/
def toSigned64 (n : ℕ) : ℤ := if n < 2 ^ 63 then n else n - 2 ^ 64

/-- The sign bit of a byte. -/
def signBit (a : ℕ) : ℕ := if a < 2 ^ 7 then 0 else 1

/-- The less-than step of the highest byte, for signed numbers: if the signs differ, the negative
number is the smaller one. -/
def ltSignedStep (a b cin : ℕ) : ℕ := if signBit a ≠ signBit b then signBit a else ltStep a b cin

/-- The highest less-than step, on 7 lower bytes `x` and `y`. -/
theorem ltStep_last {a b x y : ℕ} (hx : x < 2 ^ 56) (hy : y < 2 ^ 56) :
    ltStep a b (if x < y then 1 else 0) =
      if x + 2 ^ 56 * a < y + 2 ^ 56 * b then 1 else 0 := by
  rw [ltStep_lex hx hy, mul_comm a, mul_comm b, add_comm (2 ^ 56 * a), add_comm (2 ^ 56 * b)]

/-- The highest signed less-than step, on 7 lower bytes `x` and `y`, compares the 64-bit numbers
as signed integers. -/
theorem ltSignedStep_last {a b x y : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) (hx : x < 2 ^ 56)
    (hy : y < 2 ^ 56) :
    ltSignedStep a b (if x < y then 1 else 0) =
      if toSigned64 (x + 2 ^ 56 * a) < toSigned64 (y + 2 ^ 56 * b) then 1 else 0 := by
  unfold ltSignedStep signBit ltStep toSigned64
  split_ifs
  all_goals (try push_cast at *)
  all_goals omega

/-- The highest equality step, on 7 lower bytes `x` and `y`: the not-equal chain turned around. -/
theorem eqStep_last {a b x y : ℕ} (hx : x < 2 ^ 56) (hy : y < 2 ^ 56) :
    1 - neStep a b (if x = y then 0 else 1) =
      if x + 2 ^ 56 * a = y + 2 ^ 56 * b then 1 else 0 := by
  unfold neStep
  by_cases h : x = y <;> by_cases h' : a = b <;> (simp [h, h']; try omega)

end PilLean.Utils
