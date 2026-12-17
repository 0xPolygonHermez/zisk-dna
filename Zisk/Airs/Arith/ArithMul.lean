import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Zisk.OperationBus

/-!
# Multiplication, on Numbers

What a multiplication row of Arith computes, on numbers. A row holds the operands `a` and `b` and
the 128-bit product `c + 2⁶⁴ d` as 64-bit values, with the signs `na`, `nb` and `np`. Its chunk
equations say `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`: so `c + 2⁶⁴ d` is the product of
`a` and `b`, signed as the operation says, modulo `2¹²⁸` (`signed_product`), and the half the row
returns is what ZisK computes (`mul_result`).
-/

namespace Zisk.Arith

open PilLean.Utils

/-- **The signed product.** If `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`, with `c` and `d`
64-bit, `np = 1` only for operands of different signs, and a zero product (`np = 0` with different
signs) in `c = d = 0`, then `c` is the low 64 bits of `a · b`, and `d` the high 64 bits of the
product of `a` and `b` read as signed by `na` and `nb`. -/
lemma signed_product {na nb np A B C D : ℤ} (hna : na = 0 ∨ na = 1) (hnb : nb = 0 ∨ nb = 1)
    (hnp : np = 0 ∨ np = 1) (hC : 0 ≤ C) (hC' : C < 2 ^ 64) (hD : 0 ≤ D) (hD' : D < 2 ^ 64)
    (h : (1 - 2 * na) * (1 - 2 * nb) * A * B +
      2 ^ 64 * (nb * (1 - 2 * na) * A + na * (1 - 2 * nb) * B) + 2 ^ 128 * (na * nb - np) =
        (1 - 2 * np) * (C + 2 ^ 64 * D))
    (hneg : np = 1 → na ≠ nb) (hzero : np = 0 → na ≠ nb → C = 0 ∧ D = 0) :
    C = A * B % 2 ^ 64 ∧ D = (A - 2 ^ 64 * na) * (B - 2 ^ 64 * nb) / 2 ^ 64 % 2 ^ 64 := by
  rw [show (A - 2 ^ 64 * na) * (B - 2 ^ 64 * nb) =
    A * B - 2 ^ 64 * (nb * A) - 2 ^ 64 * (na * B) + 2 ^ 128 * (na * nb) by ring]
  rw [show (1 - 2 * na) * (1 - 2 * nb) * A * B = (1 - 2 * na) * (1 - 2 * nb) * (A * B) by ring]
    at h
  generalize A * B = X at h ⊢
  rcases hna with rfl | rfl <;> rcases hnb with rfl | rfl <;> rcases hnp with rfl | rfl <;>
    norm_num at h ⊢ <;> omega

/-- A 64-bit value whose sign `na` is its top bit is `A - 2⁶⁴ na`, read as signed. -/
lemma toSigned64_of_sign {A na : ℕ} (hA : A < 2 ^ 64) (hna : na ≤ 1) (h : na = 1 ↔ 2 ^ 63 ≤ A) :
    toSigned64 A = (A : ℤ) - 2 ^ 64 * na := by
  unfold toSigned64
  split_ifs <;> omega

/-- The value of four 16-bit chunks. -/
def chunksN (x : ℕ → ℕ) : ℕ := x 0 + 2 ^ 16 * x 1 + 2 ^ 32 * x 2 + 2 ^ 48 * x 3

/-- **What a row computes.** On numbers: given the chunk identity of `mul_form`, what the table
says about the operation and its flags, and the signs the range table reads off the top chunks,
the result a row puts on the bus, `bus_res0 + 2³² · bus_res1`, is what the operation computes
(`mulResult`). -/
lemma mul_result {op m32 na nb np sext mm rz : ℕ} {a b c d : ℕ → ℕ}
    (hm32 : m32 ≤ 1) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hsext : sext ≤ 1) (hmm : mm ≤ 1)
    (ha : ∀ j < 4, a j < 2 ^ 16) (hb : ∀ j < 4, b j < 2 ^ 16) (hc : ∀ j < 4, c j < 2 ^ 16)
    (hd : ∀ j < 4, d j < 2 ^ 16)
    (h : (1 - 2 * (na : ℤ)) * (1 - 2 * (nb : ℤ)) * chunksN a * chunksN b +
        2 ^ 64 * ((nb : ℤ) * (1 - 2 * na) * chunksN a + na * (1 - 2 * nb) * chunksN b) +
        2 ^ 128 * (na * nb - np) = (1 - 2 * (np : ℤ)) * (chunksN c + 2 ^ 64 * chunksN d))
    -- what the table says
    (hop : op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH ∨ op = OP_MUL_W)
    (hm32op : m32 = 1 ↔ op = OP_MUL_W)
    (hmmop : mm = 1 ↔ (op = OP_MULU ∨ op = OP_MUL ∨ op = OP_MUL_W))
    (hneg : np = 1 → na ≠ nb) (hzero : np = 0 → na ≠ nb → rz = 1)
    (hw : m32 = 1 → na = 0 ∧ nb = 0 ∧ np = 0) (hsx : m32 = 0 → sext = 0)
    (hua : op = OP_MULU ∨ op = OP_MULUH → na = 0)
    (hub : op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH → nb = 0)
    (hsa : op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH → (na = 1 ↔ 2 ^ 15 ≤ a 3))
    (hsb : op = OP_MUL ∨ op = OP_MULH → (nb = 1 ↔ 2 ^ 15 ≤ b 3))
    (hsc : op = OP_MUL_W → (sext = 1 ↔ 2 ^ 15 ≤ c 1))
    -- what the constraints say
    (hrz : rz = 1 → chunksN c = 0 ∧ chunksN d = 0)
    (hhi : m32 = 1 → a 2 = 0 ∧ a 3 = 0 ∧ b 2 = 0 ∧ b 3 = 0) :
    (if mm = 1 then c 0 + 2 ^ 16 * c 1 else d 0 + 2 ^ 16 * d 1) +
        2 ^ 32 * (sext * (2 ^ 32 - 1) +
          (1 - m32) * (if mm = 1 then c 2 + 2 ^ 16 * c 3 else d 2 + 2 ^ 16 * d 3)) =
      opResult op (chunksN a) (chunksN b) := by
  have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num)
  have a2 := ha 2 (by norm_num); have a3 := ha 3 (by norm_num)
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num)
  have c0 := hc 0 (by norm_num); have c1 := hc 1 (by norm_num)
  have c2 := hc 2 (by norm_num); have c3 := hc 3 (by norm_num)
  have d0 := hd 0 (by norm_num); have d1 := hd 1 (by norm_num)
  have d2 := hd 2 (by norm_num); have d3 := hd 3 (by norm_num)
  have hA : chunksN a < 2 ^ 64 := by unfold chunksN; omega
  have hB : chunksN b < 2 ^ 64 := by unfold chunksN; omega
  have hC : chunksN c < 2 ^ 64 := by unfold chunksN; omega
  have hD : chunksN d < 2 ^ 64 := by unfold chunksN; omega
  -- the low and the high 64 bits of the product, as the signs make it
  obtain ⟨eC, eD⟩ := signed_product (A := chunksN a) (B := chunksN b) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) h
    (fun h1 => by exact_mod_cast hneg (by exact_mod_cast h1))
    (fun h0 hne => by
      have := hrz (hzero (by exact_mod_cast h0) (fun e => hne (by exact_mod_cast e)))
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩)
  have lo : c 0 + 2 ^ 16 * c 1 + 2 ^ 32 * (c 2 + 2 ^ 16 * c 3) = chunksN c := by unfold chunksN; ring
  have hi : d 0 + 2 ^ 16 * d 1 + 2 ^ 32 * (d 2 + 2 ^ 16 * d 3) = chunksN d := by unfold chunksN; ring
  have hAB : chunksN a * chunksN b < 2 ^ 128 := by
    calc chunksN a * chunksN b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hA hB
      _ = 2 ^ 128 := by norm_num
  -- the sign of a 64-bit value is the top bit of its highest chunk
  have topA : 2 ^ 63 ≤ chunksN a ↔ 2 ^ 15 ≤ a 3 := by unfold chunksN; omega
  have topB : 2 ^ 63 ≤ chunksN b ↔ 2 ^ 15 ≤ b 3 := by unfold chunksN; omega
  have ops : OP_MULU = 0xB0 ∧ OP_MULUH = 0xB1 ∧ OP_MULSUH = 0xB3 ∧ OP_MUL = 0xB4 ∧
      OP_MULH = 0xB5 ∧ OP_MUL_W = 0xB6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ops
  -- a multiplication computes `mulResult`
  rw [(opResult_of_mul (by rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mulOps])).1]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `MULU`: the low 64 bits of the product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 1 := hmmop.2 (.inl rfl)
    subst h0 h1
    rw [hsx rfl]
    simp [mulResult, opcodes]
    omega
  · -- `MULUH`: the high 64 bits of the unsigned product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 0 := by have := hmmop.not.2 (by decide); omega
    obtain rfl := hua (.inr rfl)
    obtain rfl := hub (.inr (.inl rfl))
    subst h0 h1
    rw [hsx rfl]
    simp at eD
    simp [mulResult, opcodes]
    omega
  · -- `MULSUH`: the high 64 bits of the product of a signed `a` and an unsigned `b`
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 0 := by have := hmmop.not.2 (by decide); omega
    obtain rfl := hub (.inr (.inr rfl))
    subst h0 h1
    rw [hsx rfl]
    have sA := toSigned64_of_sign hA hna ((hsa (.inl rfl)).trans topA.symm)
    simp only [Nat.cast_zero, mul_zero, sub_zero] at eD
    rw [← sA] at eD
    simp [mulResult, opcodes, high64]
    omega
  · -- `MUL`: the low 64 bits of the product, the same signed or unsigned
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 1 := hmmop.2 (.inr (.inl rfl))
    subst h0 h1
    rw [hsx rfl]
    simp [mulResult, opcodes]
    omega
  · -- `MULH`: the high 64 bits of the signed product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 0 := by have := hmmop.not.2 (by decide); omega
    subst h0 h1
    rw [hsx rfl]
    have sA := toSigned64_of_sign hA hna ((hsa (.inr (.inr rfl))).trans topA.symm)
    have sB := toSigned64_of_sign hB hnb ((hsb (.inr rfl)).trans topB.symm)
    rw [← sA, ← sB] at eD
    simp [mulResult, opcodes, high64]
    omega
  · -- `MUL_W`: the low 32 bits of the product of 32-bit values, sign-extended
    have h0 : m32 = 1 := hm32op.2 rfl
    have h1 : mm = 1 := hmmop.2 (.inr (.inr rfl))
    obtain ⟨rfl, rfl, rfl⟩ := hw h0
    obtain ⟨e2, e3, f2, f3⟩ := hhi h0
    have hs := hsc rfl
    subst h0 h1
    simp [mulResult, opcodes, sext32]
    split_ifs <;> omega

end Zisk.Arith
