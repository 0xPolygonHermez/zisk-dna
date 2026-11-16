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

/-- From carry 1, the less-than chain says whether the first number is at most the second. -/
theorem ltChain_one_bytesValue (as bs : List ℕ) (hlen : as.length = bs.length)
    (ha : ∀ v ∈ as, v < 2 ^ 8) (hb : ∀ v ∈ bs, v < 2 ^ 8) :
    ltChain as bs 1 = if bytesValue as ≤ bytesValue bs then 1 else 0 := by
  have := ltChain_lex as bs hlen ha hb (M := 2) (x := 0) (y := 1) (by norm_num) (by norm_num)
  simp only [show (0 : ℕ) < 1 from one_pos, ite_true] at this
  rw [this]
  congr 1
  exact propext (by omega)

/-! ## Complements -/

/-- The bitwise complement of a byte is `255` minus it. -/
theorem xor_255 {b : ℕ} (hb : b < 2 ^ 8) : b ^^^ 255 = 255 - b := by
  have h : ∀ x : Fin 256, x.val ^^^ 255 = 255 - x.val := by decide +kernel
  exact h ⟨b, hb⟩

/-- The bytes of the bitwise complement. -/
def notBytes (bs : List ℕ) : List ℕ := bs.map (255 - ·)

/-- A number and its complement add up to all ones. -/
theorem bytesValue_notBytes : ∀ bs : List ℕ, (∀ v ∈ bs, v < 2 ^ 8) →
    bytesValue (notBytes bs) + bytesValue bs + 1 = 2 ^ (8 * bs.length)
  | [], _ => by simp [notBytes, bytesValue]
  | b :: bs, hb => by
    have hb' := hb b (by simp)
    have ih := bytesValue_notBytes bs fun v hv => hb v (by simp [hv])
    simp only [notBytes, List.map_cons, bytesValue, List.length_cons] at ih ⊢
    rw [show 8 * (bs.length + 1) = 8 + 8 * bs.length by ring, pow_add, ← ih]
    omega

/-- The complement of bytes is made of bytes. -/
theorem notBytes_lt {bs : List ℕ} : ∀ v ∈ notBytes bs, v < 2 ^ 8 := by
  intro v hv
  simp only [notBytes, List.mem_map] at hv
  obtain ⟨b, -, rfl⟩ := hv
  omega

/-! ## Comparing an absolute value: `|a| < b` for a negative `a`

The table compares `-a`, the two's complement of `a`, with `b`, byte by byte. The negation
`(~a) + 1` carries from the low byte up just as the comparison does, so both carries travel
together: the chain's carry is `lt + 2 · neg`, where `neg` is the carry of the negation and `lt`
that of the comparison. -/

/-- One step of the chain: the byte of `-a` is `~a + neg`, compared with `b`. -/
def npStep (a b cin : ℕ) : ℕ :=
  ltStep ((255 - a + cin / 2) % 2 ^ 8) b (cin % 2) + 2 * ((255 - a + cin / 2) / 2 ^ 8)

/-- The chain over two little-endian byte lists, from the carry `cin` up. -/
def npChain : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, cin => npChain as bs (npStep a b cin)
  | _, _, cin => cin

/-- The carry of the chain on lower parts `x`, `y` below `M`: whether `-x`, modulo `M`, is less
than `y`, plus twice whether the negation carries out, that is whether `x` is zero. -/
def npState (M x y : ℕ) : ℕ :=
  (if (M - x) % M < y then 1 else 0) + 2 * (if x = 0 then 1 else 0)

/-- A step of the chain adds a higher digit. -/
theorem npStep_lex {M a b x y : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) (hx : x < M) (hy : y < M) :
    npStep a b (npState M x y) = npState (2 ^ 8 * M) (a * M + x) (b * M + y) := by
  have hM : 0 < M := by omega
  have haM := Nat.mul_le_mul_right M (show a ≤ 255 by omega)
  have hbM := Nat.mul_le_mul_right M (show b ≤ 255 by omega)
  unfold npStep npState
  by_cases hx0 : x = 0
  · subst hx0
    -- the negation carries in: the byte of `-a` is `256 - a`
    have e1 : (M - 0) % M = 0 := by rw [Nat.sub_zero, Nat.mod_self]
    have hlt : (if 0 < y then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have e2 : ((if 0 < y then 1 else 0) + 2 * 1) / 2 = 1 := by omega
    have e3 : ((if 0 < y then 1 else 0) + 2 * 1) % 2 = if 0 < y then 1 else 0 := by omega
    simp only [e1, ite_true, e2, e3]
    by_cases ha0 : a = 0
    · -- `-0 = 0`, and the negation carries out
      subst ha0
      have e4 : (255 - 0 + 1) % 2 ^ 8 = 0 := by norm_num
      have e5 : (255 - 0 + 1) / 2 ^ 8 = 1 := by norm_num
      have e6 : (2 ^ 8 * M - (0 * M + 0)) % (2 ^ 8 * M) = 0 := by simp
      rw [e4, e5, e6]
      simp only [Nat.zero_mul, Nat.zero_add, ite_true]
      congr 1
      unfold ltStep
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · simp
      · have := Nat.mul_le_mul_right M hb0
        have h2 : 0 < b * M + y := by omega
        simp only [hb0, h2, ite_true]
    · -- the byte of `-a` is `256 - a`, and nothing carries out
      have hpos : M ≤ a * M := Nat.le_mul_of_pos_left M (by omega)
      have e4 : (255 - a + 1) % 2 ^ 8 = 255 - a + 1 := Nat.mod_eq_of_lt (by omega)
      have e5 : (255 - a + 1) / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by omega)
      have e6 : (2 ^ 8 * M - a * M) % (2 ^ 8 * M) = 2 ^ 8 * M - a * M :=
        Nat.mod_eq_of_lt (by omega)
      have e7 : (255 - a + 1) * M = 2 ^ 8 * M - a * M := by
        rw [show 255 - a + 1 = 2 ^ 8 - a by omega, Nat.sub_mul]
      have hz : ¬ a * M = 0 := by omega
      simp only [e4, e5, Nat.mul_zero, Nat.add_zero, e6, hz, ite_false]
      rw [ltStep_lex (a := 255 - a + 1) (b := b) hM hy, e7, Nat.add_zero]
  · -- the negation does not carry in: the byte of `-a` is `255 - a`
    have e1 : (M - x) % M = M - x := Nat.mod_eq_of_lt (by omega)
    have hlt : (if M - x < y then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have e2 : (if M - x < y then 1 else 0) / 2 = 0 := by omega
    have e3 : (if M - x < y then 1 else 0) % 2 = if M - x < y then 1 else 0 := by omega
    have e4 : (255 - a + 0) % 2 ^ 8 = 255 - a := Nat.mod_eq_of_lt (by omega)
    have e5 : (255 - a + 0) / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by omega)
    have e6 : (2 ^ 8 * M - (a * M + x)) % (2 ^ 8 * M) = 2 ^ 8 * M - (a * M + x) :=
      Nat.mod_eq_of_lt (by omega)
    have e7 : (255 - a) * M + (M - x) = 2 ^ 8 * M - (a * M + x) := by
      rw [Nat.sub_mul]; omega
    have hne : ¬ a * M + x = 0 := by omega
    simp only [e1, hx0, ite_false, Nat.mul_zero, Nat.add_zero, e2, e3, e6, hne]
    rw [show 255 - a + 0 = 255 - a from rfl] at e4 e5
    rw [e4, e5, ltStep_lex (a := 255 - a) (b := b) (show M - x < M by omega) hy, e7, Nat.mul_zero,
      Nat.add_zero]

/-- The chain compares `-x` with `y` on the numbers the bytes stand for, above lower parts. -/
theorem npChain_lex : ∀ (as bs : List ℕ), as.length = bs.length → (∀ v ∈ as, v < 2 ^ 8) →
    (∀ v ∈ bs, v < 2 ^ 8) → ∀ {M x y : ℕ}, x < M → y < M →
      npChain as bs (npState M x y) =
        npState (2 ^ (8 * as.length) * M) (bytesValue as * M + x) (bytesValue bs * M + y)
  | [], [], _, _, _, _, _, _, _, _ => by simp [npChain, bytesValue]
  | a :: as, b :: bs, hlen, ha, hb, M, x, y, hx, hy => by
    have ha' := ha a (by simp)
    have hb' := hb b (by simp)
    have hxa := Nat.mul_le_mul_right M (show a ≤ 2 ^ 8 - 1 by omega)
    have hyb := Nat.mul_le_mul_right M (show b ≤ 2 ^ 8 - 1 by omega)
    simp only [npChain]
    rw [npStep_lex ha' hb' hx hy, npChain_lex as bs (by simpa using hlen)
      (fun v hv => ha v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
      (M := 2 ^ 8 * M) (by omega) (by omega)]
    rw [show bytesValue as * (2 ^ 8 * M) + (a * M + x) = bytesValue (a :: as) * M + x by
        simp only [bytesValue]; ring,
      show bytesValue bs * (2 ^ 8 * M) + (b * M + y) = bytesValue (b :: bs) * M + y by
        simp only [bytesValue]; ring,
      show 2 ^ (8 * as.length) * (2 ^ 8 * M) = 2 ^ (8 * (a :: as).length) * M by
        simp only [List.length_cons]; ring]
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen

/-- From the carry `2` (the `+1` of the negation, and nothing compared yet), the chain compares
`-x`, modulo the bytes' range, with `y`, and says whether `x` is zero. -/
theorem npChain_bytesValue (as bs : List ℕ) (hlen : as.length = bs.length)
    (ha : ∀ v ∈ as, v < 2 ^ 8) (hb : ∀ v ∈ bs, v < 2 ^ 8) :
    npChain as bs 2 = npState (2 ^ (8 * as.length)) (bytesValue as) (bytesValue bs) := by
  simpa [npState] using npChain_lex as bs hlen ha hb (M := 1) (x := 0) (y := 0) one_pos one_pos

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
