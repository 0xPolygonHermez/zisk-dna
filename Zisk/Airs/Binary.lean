import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import Zisk.OperationChannel
import PilLean.Utils.Bytes
import Zisk.Airs.BinaryTable

/-!
# Binary

`state-machines/binary/pil/binary.pil`: the binary operations proven by ZisK, byte by byte
against the binary table.

```
airtemplate Binary(const int N = 2**21, const int RC = 2, const int bits = 64) {
    col witness bits(7) b_op;                  // binary operation code
    col witness bits(8) free_in_a[8];          // input A per byte
    col witness bits(8) free_in_b[8];          // input B per byte
    col witness bits(8) free_in_c[8];          // output C per byte
    col witness bits(4) carry[8];              // per-byte carry chain (cin[i]=carry[i-1], cout[i]=carry[i])

    col witness bits(1) mode32;                // 1 if operation is in 32-bit mode; 0 if in 64-bit mode
    col witness bits(1) result_is_a;           // 1 if operation result is A (MIN/MAX family)
    col witness bits(1) use_first_byte;        // 1 if operation uses first byte (LT_ABS_*)
    col witness bits(1) c_is_signed;           // 1 if output C is signed

    col witness bits(10) b_op_or_sext;
    col witness bits(1) mode32_and_c_is_signed;

    const expr mode64 = 1 - mode32;
    const expr cout = carry[7];

    mode32 * (1 - mode32) === 0;
    cout * (1 - cout) === 0;
    result_is_a * (1 - result_is_a) === 0;
    use_first_byte * (1 - use_first_byte) === 0;
    c_is_signed * (1 - c_is_signed) === 0;

    b_op_or_sext <== mode32 * (c_is_signed * (OP_SEXT_FF - OP_SEXT_00) + OP_SEXT_00 - b_op) + b_op;
    mode32_and_c_is_signed <== mode32 * c_is_signed;

    // [pos_ind, opid, a, b, cin, c, cout + flags], one lookup per byte
    lookup_assumes(BINARY_TABLE_ID, [2*use_first_byte, b_op, free_in_a[0], free_in_b[0], 0, free_in_c[0],
                   carry[0] + 16*result_is_a + 32*use_first_byte]);
    for (int i = 1; i < 8; i++) {
        if (i < 3) {
            lookup_assumes(BINARY_TABLE_ID, [0, b_op, free_in_a[i], free_in_b[i], carry[i-1], free_in_c[i],
                           carry[i] + 16*result_is_a + 32*use_first_byte]);
        } else if (i == 3) {
            lookup_assumes(BINARY_TABLE_ID, [mode32, b_op, free_in_a[i], free_in_b[i], carry[i-1], free_in_c[i],
                           carry[i] + 16*result_is_a + 32*use_first_byte + 64*mode32_and_c_is_signed]);
        } else if (i < 7) {
            lookup_assumes(BINARY_TABLE_ID, [0, b_op_or_sext, free_in_a[i], free_in_b[i], carry[i-1], free_in_c[i],
                           carry[i] + 16*result_is_a + 32*use_first_byte + 64*mode32_and_c_is_signed]);
        } else {
            lookup_assumes(BINARY_TABLE_ID, [mode64, b_op_or_sext, free_in_a[i], free_in_b[i], carry[i-1], free_in_c[i],
                           carry[i] + 16*result_is_a + 32*use_first_byte + 64*c_is_signed]);
        }
    }

    expr a[2], b[2], c[2];
    for (int i = 0; i < 2; i++) { a[i] = 0; b[i] = 0; c[i] = 0; }
    for (int i = 0; i < 8; i++) {
        const int byte_weight = 256 ** (i % 4);
        a[i / 4] += byte_weight * free_in_a[i];
        b[i / 4] += byte_weight * free_in_b[i];
        c[i / 4] += byte_weight * free_in_c[i];
    }

    // In comparison operations, we set c = 0 and so the result is cout
    c[0] += cout;

    proves_operation(op: b_op + 0x10 * mode32, a: a, b: b, c: c, flag: cout);

    airval padding_size;
    assumes_padding_operation(op: OP_ADD, padding_size:);
}
```

The table carries, in each row, its byte operation's carry out and three flags packed in one value:
`cout + 16·result_is_a + 32·use_first_byte + 64·c_is_signed`. Since every carry is below 16, the
lookups pin the AIR's flags to the table's (`decode_row`). A carry is below 4 because the next byte
looks it up as an input carry, and the table's input carries are at most 3.

This file deviates from ZisK in two ways:

* it proves one operation per row: ZisK's `lanes_x_row` parameter, which packs several
  independent operations side by side in a row, is fixed to 1 and dropped, and the columns are
  not indexed by lane;
* the table it looks up has only some of ZisK's operations (`tableOps`), and no sign extension
  rows (`OP_SEXT_00`, `OP_SEXT_FF`). With none, the lookups of bytes 4 to 7 force `mode32 = 0`:
  Binary proves 64-bit operations only.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime]

/-- The limb `x[4k] + 2⁸ x[4k+1] + 2¹⁶ x[4k+2] + 2²⁴ x[4k+3]` of the bytes `x`. -/
def limbOf (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  x (4 * k) + 256 * x (4 * k + 1) + 65536 * x (4 * k + 2) + 16777216 * x (4 * k + 3)

/-- The 64-bit number of the bytes `x`, from its two limbs. -/
def bytes8 (x : ℕ → ℕ) : ℕ := limbOf x 0 + 2 ^ 32 * limbOf x 1

/-- Xor of two 64-bit numbers given as two 32-bit limbs of four bytes each is the bytewise
xor. -/
theorem xor_eight_bytes {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (ha0 : a0 < 2 ^ 8) (ha1 : a1 < 2 ^ 8) (ha2 : a2 < 2 ^ 8) (ha3 : a3 < 2 ^ 8)
    (ha4 : a4 < 2 ^ 8) (ha5 : a5 < 2 ^ 8) (ha6 : a6 < 2 ^ 8) (ha7 : a7 < 2 ^ 8)
    (hb0 : b0 < 2 ^ 8) (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 8) (hb3 : b3 < 2 ^ 8)
    (hb4 : b4 < 2 ^ 8) (hb5 : b5 < 2 ^ 8) (hb6 : b6 < 2 ^ 8) (hb7 : b7 < 2 ^ 8) :
    (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
        2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7)) ^^^
      (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
        2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) =
    (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) + 16777216 * (a3 ^^^ b3) +
      2 ^ 32 * ((a4 ^^^ b4) + 256 * (a5 ^^^ b5) + 65536 * (a6 ^^^ b6) + 16777216 * (a7 ^^^ b7)) := by
  have h := xor_bytesValue [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (by simp; omega) (by simp; omega)
  simp only [bytesValue, List.zipWith, mul_zero, add_zero] at h
  have ea : a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
      2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7) =
      a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * (a3 + 2 ^ 8 * (a4 + 2 ^ 8 * (a5 + 2 ^ 8 *
        (a6 + 2 ^ 8 * a7)))))) := by ring
  have eb : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) =
      b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * (b3 + 2 ^ 8 * (b4 + 2 ^ 8 * (b5 + 2 ^ 8 *
        (b6 + 2 ^ 8 * b7)))))) := by ring
  rw [ea, eb, h]
  ring

/-- And of two 64-bit numbers given as two 32-bit limbs of four bytes each is the bytewise
and. -/
theorem and_eight_bytes {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (ha0 : a0 < 2 ^ 8) (ha1 : a1 < 2 ^ 8) (ha2 : a2 < 2 ^ 8) (ha3 : a3 < 2 ^ 8)
    (ha4 : a4 < 2 ^ 8) (ha5 : a5 < 2 ^ 8) (ha6 : a6 < 2 ^ 8) (ha7 : a7 < 2 ^ 8)
    (hb0 : b0 < 2 ^ 8) (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 8) (hb3 : b3 < 2 ^ 8)
    (hb4 : b4 < 2 ^ 8) (hb5 : b5 < 2 ^ 8) (hb6 : b6 < 2 ^ 8) (hb7 : b7 < 2 ^ 8) :
    (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
        2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7)) &&&
      (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
        2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) =
    (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) + 16777216 * (a3 &&& b3) +
      2 ^ 32 * ((a4 &&& b4) + 256 * (a5 &&& b5) + 65536 * (a6 &&& b6) + 16777216 * (a7 &&& b7)) := by
  have h := and_bytesValue [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (by simp; omega) (by simp; omega)
  simp only [bytesValue, List.zipWith, mul_zero, add_zero] at h
  have ea : a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
      2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7) =
      a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * (a3 + 2 ^ 8 * (a4 + 2 ^ 8 * (a5 + 2 ^ 8 *
        (a6 + 2 ^ 8 * a7)))))) := by ring
  have eb : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) =
      b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * (b3 + 2 ^ 8 * (b4 + 2 ^ 8 * (b5 + 2 ^ 8 *
        (b6 + 2 ^ 8 * b7)))))) := by ring
  rw [ea, eb, h]
  ring

/-- The 64-bit number of eight bytes is its seven low bytes, and the highest one above them. -/
theorem bytes8_eq (x : ℕ → ℕ) :
    bytes8 x = bytesValue [x 0, x 1, x 2, x 3, x 4, x 5, x 6] + 2 ^ 56 * x 7 := by
  simp [bytes8, limbOf, bytesValue]; ring

/-- The 64-bit number of eight bytes, as their little-endian value. -/
theorem bytes8_eq_bytesValue (x : ℕ → ℕ) :
    bytes8 x = bytesValue [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
  simp [bytes8, limbOf, bytesValue]; ring

/-- The position indicator of byte `k`, for an operation that uses the first byte (`u = 1`) or
not: `2u` on the lowest byte, `1` on the highest, `0` in between. -/
def bytePos (u k : ℕ) : ℕ := if k = 0 then 2 * u else if k = 7 then 1 else 0

/-- The first byte of `LT_ABS_PN` compares `a` with `~b + 1`: as the chain from carry 1 against
`~b`. -/
theorem ltStep_not_succ {a b : ℕ} : ltStep a (255 - b + 1) 0 = ltStep a (255 - b) 1 := by
  unfold ltStep; split_ifs <;> omega

/-- What the binary table's rows give on eight bytes, chained by their carries: the operation on
the 64-bit numbers, with the result in the result bytes plus the last carry, and the flag in the
last carry. The last carry must be 0 or 1, as Binary constrains it -/
theorem binary_bytes {o : ℕ} (ho : o ∈ tableOps) {a b c carry : ℕ → ℕ}
    (h : ∀ k < 8, a k < 2 ^ 8 ∧ b k < 2 ^ 8 ∧
      (c k, carry k) =
        byteOp o (bytePos (usesFirstByte o) k) (a k) (b k) (if k = 0 then 0 else carry (k - 1)))
    (hcout : carry 7 ≤ 1) :
    limbOf c 0 + carry 7 < 2 ^ 32 ∧ limbOf c 1 < 2 ^ 32 ∧
      limbOf c 0 + carry 7 + 2 ^ 32 * limbOf c 1 = opResult o (bytes8 a) (bytes8 b) ∧
      carry 7 = opFlag o (bytes8 a) (bytes8 b) := by
  obtain ⟨ha0, hb0, h0⟩ := h 0 (by norm_num)
  obtain ⟨ha1, hb1, h1⟩ := h 1 (by norm_num)
  obtain ⟨ha2, hb2, h2⟩ := h 2 (by norm_num)
  obtain ⟨ha3, hb3, h3⟩ := h 3 (by norm_num)
  obtain ⟨ha4, hb4, h4⟩ := h 4 (by norm_num)
  obtain ⟨ha5, hb5, h5⟩ := h 5 (by norm_num)
  obtain ⟨ha6, hb6, h6⟩ := h 6 (by norm_num)
  obtain ⟨ha7, hb7, h7⟩ := h 7 (by norm_num)
  simp only [bytePos] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  -- the seven low bytes of each operand, below `2⁵⁶`, and all eight, below `2⁶⁴`
  have hla : ∀ v ∈ [a 0, a 1, a 2, a 3, a 4, a 5, a 6], v < 2 ^ 8 := by simp; omega
  have hlb : ∀ v ∈ [b 0, b 1, b 2, b 3, b 4, b 5, b 6], v < 2 ^ 8 := by simp; omega
  have hla8 : ∀ v ∈ [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7], v < 2 ^ 8 := by simp; omega
  have hlb8 : ∀ v ∈ [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7], v < 2 ^ 8 := by simp; omega
  have hx : bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6] < 2 ^ 56 := by
    simp [bytesValue]; omega
  have hy : bytesValue [b 0, b 1, b 2, b 3, b 4, b 5, b 6] < 2 ^ 56 := by
    simp [bytesValue]; omega
  have hA : bytes8 a < 2 ^ 64 := by simp [bytes8, limbOf]; omega
  have hB : bytes8 b < 2 ^ 64 := by simp [bytes8, limbOf]; omega
  simp [tableOps] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- xor: byte by byte, with no carry
    simp [byteOp, OP_XOR]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, -⟩ := h0
    obtain ⟨c1, -⟩ := h1
    obtain ⟨c2, -⟩ := h2
    obtain ⟨c3, -⟩ := h3
    obtain ⟨c4, -⟩ := h4
    obtain ⟨c5, -⟩ := h5
    obtain ⟨c6, -⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have := Nat.xor_lt_two_pow ha0 hb0
    have := Nat.xor_lt_two_pow ha1 hb1
    have := Nat.xor_lt_two_pow ha2 hb2
    have := Nat.xor_lt_two_pow ha3 hb3
    have := Nat.xor_lt_two_pow ha4 hb4
    have := Nat.xor_lt_two_pow ha5 hb5
    have := Nat.xor_lt_two_pow ha6 hb6
    have := Nat.xor_lt_two_pow ha7 hb7
    simp only [limbOf, bytes8, opResult, opFlag, e7, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [OP_ADD, OP_XOR, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN]
    refine ⟨by omega, by omega, ?_⟩
    have e := xor_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    norm_num at e
    exact e.symm
  · -- and: byte by byte, with no carry
    simp [byteOp, OP_XOR, OP_AND]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, -⟩ := h0
    obtain ⟨c1, -⟩ := h1
    obtain ⟨c2, -⟩ := h2
    obtain ⟨c3, -⟩ := h3
    obtain ⟨c4, -⟩ := h4
    obtain ⟨c5, -⟩ := h5
    obtain ⟨c6, -⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have := Nat.and_lt_two_pow (a 0) hb0
    have := Nat.and_lt_two_pow (a 1) hb1
    have := Nat.and_lt_two_pow (a 2) hb2
    have := Nat.and_lt_two_pow (a 3) hb3
    have := Nat.and_lt_two_pow (a 4) hb4
    have := Nat.and_lt_two_pow (a 5) hb5
    have := Nat.and_lt_two_pow (a 6) hb6
    have := Nat.and_lt_two_pow (a 7) hb7
    simp only [limbOf, bytes8, opResult, opFlag, e7, c0, c1, c2, c3, c4, c5, c6, c7]
    norm_num [OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN]
    refine ⟨by omega, by omega, ?_⟩
    have e := and_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    norm_num at e
    exact e.symm
  · -- unsigned less-than: the chain over the seven low bytes, and the highest byte
    simp [byteOp, OP_XOR, OP_AND, OP_LTU]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have chain : carry 6 = ltChain [a 0, a 1, a 2, a 3, a 4, a 5, a 6]
        [b 0, b 1, b 2, b 3, b 4, b 5, b 6] 0 := by
      simp only [ltChain]; rw [e6, e5, e4, e3, e2, e1, e0]
    rw [ltChain_bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6] [b 0, b 1, b 2, b 3, b 4, b 5, b 6]
      rfl hla hlb] at chain
    rw [chain, ltStep_last hx hy] at e7
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, e7, opResult, opFlag, bytes8_eq,
      OP_ADD, OP_XOR, OP_AND, OP_LTU]
    split_ifs <;> norm_num
  · -- signed less-than: the chain over the seven low bytes, and the highest byte signed
    simp [byteOp, usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_LT_ABS_NP, OP_LT_ABS_PN]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have chain : carry 6 = ltChain [a 0, a 1, a 2, a 3, a 4, a 5, a 6]
        [b 0, b 1, b 2, b 3, b 4, b 5, b 6] 0 := by
      simp only [ltChain]; rw [e6, e5, e4, e3, e2, e1, e0]
    rw [ltChain_bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6] [b 0, b 1, b 2, b 3, b 4, b 5, b 6]
      rfl hla hlb] at chain
    rw [chain, ltSignedStep_last ha7 hb7 hx hy] at e7
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, e7, opResult, opFlag, bytes8_eq,
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT]
    split_ifs <;> norm_num
  · -- signed greater-than: signed less-than, with the operands swapped
    simp [byteOp, usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_LT_ABS_NP,
      OP_LT_ABS_PN]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have chain : carry 6 = ltChain [b 0, b 1, b 2, b 3, b 4, b 5, b 6]
        [a 0, a 1, a 2, a 3, a 4, a 5, a 6] 0 := by
      simp only [ltChain]; rw [e6, e5, e4, e3, e2, e1, e0]
    rw [ltChain_bytesValue [b 0, b 1, b 2, b 3, b 4, b 5, b 6] [a 0, a 1, a 2, a 3, a 4, a 5, a 6]
      rfl hlb hla] at chain
    rw [chain, ltSignedStep_last hb7 ha7 hy hx] at e7
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, e7, opResult, opFlag, bytes8_eq,
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT]
    split_ifs <;> norm_num
  · -- equality: the not-equal chain over the seven low bytes, turned around on the highest
    simp [byteOp, usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP,
      OP_LT_ABS_PN]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have chain : carry 6 = neChain [a 0, a 1, a 2, a 3, a 4, a 5, a 6]
        [b 0, b 1, b 2, b 3, b 4, b 5, b 6] 0 := by
      simp only [neChain]; rw [e6, e5, e4, e3, e2, e1, e0]
    rw [neChain_bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6] [b 0, b 1, b 2, b 3, b 4, b 5, b 6]
      rfl hla hlb] at chain
    rw [chain, eqStep_last hx hy] at e7
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, e7, opResult, opFlag, bytes8_eq,
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ]
    split_ifs <;> norm_num
  · -- `|a| < b` for a negative `a`: the negation and the comparison chained over all eight bytes
    simp [byteOp, usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    have chain : carry 7 = npChain [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7]
        [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] 2 := by
      simp only [npChain]; rw [e7, e6, e5, e4, e3, e2, e1, e0]
    rw [npChain_bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7]
      [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] rfl hla8 hlb8, ← bytes8_eq_bytesValue,
      ← bytes8_eq_bytesValue] at chain
    simp only [List.length_cons, List.length_nil] at chain
    norm_num at chain
    -- the last carry is 0 or 1, so the negation does not carry out: `a ≠ 0`
    unfold npState at chain
    have hA0 : bytes8 a ≠ 0 := by
      intro h0
      rw [h0] at chain
      simp at chain
      omega
    have hmod : (18446744073709551616 - bytes8 a) % 18446744073709551616 =
        18446744073709551616 - bytes8 a := Nat.mod_eq_of_lt (by omega)
    simp only [hA0, ite_false, hmod, Nat.mul_zero, Nat.add_zero] at chain
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, chain, opResult, opFlag,
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP]
    split_ifs <;> norm_num
  · -- `a < |b|` for a negative `b`: the less-than chain against `~b`, from carry 1
    simp [byteOp, usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP,
      OP_LT_ABS_PN]
      at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨c0, e0⟩ := h0
    obtain ⟨c1, e1⟩ := h1
    obtain ⟨c2, e2⟩ := h2
    obtain ⟨c3, e3⟩ := h3
    obtain ⟨c4, e4⟩ := h4
    obtain ⟨c5, e5⟩ := h5
    obtain ⟨c6, e6⟩ := h6
    obtain ⟨c7, e7⟩ := h7
    rw [ltStep_not_succ] at e0
    have chain : carry 7 = ltChain [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7]
        (notBytes [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7]) 1 := by
      simp only [notBytes, List.map_cons, List.map_nil, ltChain]
      rw [e7, e6, e5, e4, e3, e2, e1, e0]
    rw [ltChain_one_bytesValue _ _ (by simp [notBytes]) hla8 notBytes_lt] at chain
    have hnot := bytesValue_notBytes _ hlb8
    rw [← bytes8_eq_bytesValue] at chain hnot
    simp only [List.length_cons, List.length_nil] at hnot
    norm_num at hnot
    simp [limbOf, c0, c1, c2, c3, c4, c5, c6, c7, chain, opResult, opFlag,
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN]
    split_ifs <;> omega

/-- Four field elements weighted as bytes read back as the same sum of their values, when that
sum is below `p`. -/
theorem val_limb {x0 x1 x2 x3 : ZMod p}
    (h : x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val < p) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val := by
  rw [← val_natCast_of_lt h]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- The same, with a carry added. -/
theorem val_limb_add {x0 x1 x2 x3 y : ZMod p}
    (h : x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val + y.val < p) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 + y).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val + y.val := by
  rw [← val_natCast_of_lt h]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]


/-- A boolean constraint `x * (1 - x) - 0` gives `x = 0` or `x = 1`. -/
theorem bool_cases {x : ZMod p} (h : x * (1 - x) - 0 = 0) : x = 0 ∨ x = 1 := by
  rw [sub_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

/-- A boolean's value is at most 1. -/
theorem val_le_one_of_cases {x : ZMod p} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rcases h with rfl | rfl <;> simp [ZMod.val_one]

/-- What one lookup of Binary gives. The flags it looks up, `x + 16 r + 32 u + 64 m` with a carry
`x` below 4 and bits `r`, `u`, `m`, are the table's `cout + 32 · use_first_byte`: since the carry
is below 16, the two decompositions are the same. So the lookup is the table's byte operation,
`r` and `m` are 0, and `u` is the operation's `use_first_byte`. -/
theorem decode_row (hp : 2 ^ 8 < p) {pos op a b cin c x r u m : ZMod p} (hx : x.val ≤ 3)
    (hr : r.val ≤ 1) (hu : u.val ≤ 1) (hm : m.val ≤ 1)
    (h : TableRow pos.val op.val a.val b.val cin.val c.val (x + 16 * r + 32 * u + 64 * m).val) :
    op.val ∈ tableOps ∧ a.val < 2 ^ 8 ∧ b.val < 2 ^ 8 ∧ cin.val ≤ maxCin op.val ∧
      (c.val, x.val) = byteOp op.val pos.val a.val b.val cin.val ∧ r.val = 0 ∧
      u.val = usesFirstByte op.val ∧ m.val = 0 := by
  obtain ⟨hop, -, hcin, ha, hb, hc, hflags⟩ := h
  have hcin' : cin.val ≤ 3 := by unfold maxCin at hcin; split_ifs at hcin <;> omega
  have hcout := (byteOp_bound op.val pos.val ha hb hcin').2
  have hu' := (tableOps_facts hop).2
  -- the flags read back without wrapping around
  have e : x + 16 * r + 32 * u + 64 * m =
      ((x.val + 16 * r.val + 32 * u.val + 64 * m.val : ℕ) : ZMod p) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rw [e, val_natCast_of_lt (by omega)] at hflags
  unfold byteFlags at hflags
  refine ⟨hop, ha, hb, hcin, ?_, by omega, by omega, by omega⟩
  rw [hc, show x.val = (byteOp op.val pos.val a.val b.val cin.val).2 by omega]

/-- The same, for the lookups of the three lowest bytes, whose flags have no sign term. -/
theorem decode_row3 (hp : 2 ^ 8 < p) {pos op a b cin c x r u : ZMod p} (hx : x.val ≤ 3)
    (hr : r.val ≤ 1) (hu : u.val ≤ 1)
    (h : TableRow pos.val op.val a.val b.val cin.val c.val (x + 16 * r + 32 * u).val) :
    op.val ∈ tableOps ∧ a.val < 2 ^ 8 ∧ b.val < 2 ^ 8 ∧ cin.val ≤ maxCin op.val ∧
      (c.val, x.val) = byteOp op.val pos.val a.val b.val cin.val ∧ r.val = 0 ∧
      u.val = usesFirstByte op.val := by
  rw [show x + 16 * r + 32 * u = x + 16 * r + 32 * u + 64 * 0 by ring] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := decode_row hp hx hr hu (by simp) h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- An input carry of the table is at most 3. -/
theorem le_three_of_maxCin {op cin : ℕ} (h : cin ≤ maxCin op) : cin ≤ 3 := by
  unfold maxCin at h; split_ifs at h <;> omega

namespace Binary

/-! Witness columns: `b_op` (0), `free_in_a` (1–8), `free_in_b` (9–16), `free_in_c` (17–24),
`carry` (25–32), `mode32` (33), `result_is_a` (34), `use_first_byte` (35), `c_is_signed` (36),
`b_op_or_sext` (37), `mode32_and_c_is_signed` (38). -/

def bOp : Expr := .witness 0 0
def freeA (i : ℕ) : Expr := .witness (1 + i) 0
def freeB (i : ℕ) : Expr := .witness (9 + i) 0
def freeC (i : ℕ) : Expr := .witness (17 + i) 0
def carry (i : ℕ) : Expr := .witness (25 + i) 0
def mode32 : Expr := .witness 33 0
def resultIsA : Expr := .witness 34 0
def useFirstByte : Expr := .witness 35 0
def cIsSigned : Expr := .witness 36 0
def bOpOrSext : Expr := .witness 37 0
def mode32AndCIsSigned : Expr := .witness 38 0

/-- `mode64 = 1 - mode32` -/
def mode64 : Expr := .sub (.const 1) mode32

/-- `cout = carry[7]` -/
def cout : Expr := carry 7

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)

/-- `b_op_or_sext <== mode32 * (c_is_signed * (OP_SEXT_FF - OP_SEXT_00) + OP_SEXT_00 - b_op) + b_op`
-/
def bOpOrSextDef : Expr :=
  .sub bOpOrSext (.add (.mul mode32 (.sub (.add (.mul cIsSigned
    (.const (OP_SEXT_FF - OP_SEXT_00))) (.const OP_SEXT_00)) bOp)) bOp)

/-- `mode32_and_c_is_signed <== mode32 * c_is_signed` -/
def mode32AndCIsSignedDef : Expr := .sub mode32AndCIsSigned (.mul mode32 cIsSigned)

/-- The position indicator of byte `k`: `2*use_first_byte` on the lowest byte, `mode32` on byte 3,
`mode64` on the highest, 0 on the others. -/
def pos (k : ℕ) : Expr :=
  if k = 0 then .mul (.const 2) useFirstByte
  else if k = 3 then mode32
  else if k = 7 then mode64
  else .const 0

/-- The operation of byte `k`: `b_op` on the low half, `b_op_or_sext` on the high one. -/
def opOf (k : ℕ) : Expr := if k < 4 then bOp else bOpOrSext

/-- The carry into byte `k`: 0 into the lowest byte, `carry[k-1]` into the others. -/
def cin (k : ℕ) : Expr := if k = 0 then .const 0 else carry (k - 1)

/-- The flags of byte `k`: `carry[k] + 16*result_is_a + 32*use_first_byte`, plus
`64*mode32_and_c_is_signed` from byte 3 on, and `64*c_is_signed` on the highest. -/
def flags (k : ℕ) : Expr :=
  if k < 3 then .add (.add (carry k) (.mul (.const 16) resultIsA)) (.mul (.const 32) useFirstByte)
  else .add (.add (.add (carry k) (.mul (.const 16) resultIsA)) (.mul (.const 32) useFirstByte))
    (.mul (.const 64) (if k = 7 then cIsSigned else mode32AndCIsSigned))

/-- Chunk `k` of a byte array: `0 + 1·x[4k] + 2⁸·x[4k+1] + 2¹⁶·x[4k+2] + 2²⁴·x[4k+3]`. -/
def chunk (x : ℕ → Expr) (k : ℕ) : Expr :=
  .add (.add (.add (.add (.const 0) (.mul (.const 1) (x (4 * k))))
      (.mul (.const (2 ^ 8)) (x (4 * k + 1)))) (.mul (.const (2 ^ 16)) (x (4 * k + 2))))
    (.mul (.const (2 ^ 24)) (x (4 * k + 3)))

/-- `lookup_assumes(BINARY_TABLE_ID, [pos, op, free_in_a[k], free_in_b[k], cin, free_in_c[k],
flags])` -/
def lookupTable (k : ℕ) : BusTerm :=
  binaryLookup (pos k) (opOf k) (freeA k) (freeB k) (cin k) (freeC k) (flags k)

/-- `proves_operation(op: b_op + 0x10 * mode32, a: a, b: b, c: c, flag: cout)`, with
`c[0] += cout` -/
def proveOp : BusTerm :=
  provesOperation (.add bOp (.mul (.const 0x10) mode32)) [chunk freeA 0, chunk freeA 1]
    [chunk freeB 0, chunk freeB 1] [.add (chunk freeC 0) cout, chunk freeC 1] cout

/-- `assumes_padding_operation(op: OP_ADD, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_ADD) (paddingSize := .airval 0)

end Binary

open Binary in
def binaryAir : Air where
  name := "Binary"
  N := 2 ^ 21
  witness := ["b_op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++
    (List.range 8).map (s!"free_in_b[{·}]") ++ (List.range 8).map (s!"free_in_c[{·}]") ++
    (List.range 8).map (s!"carry[{·}]") ++
    ["mode32", "result_is_a", "use_first_byte", "c_is_signed", "b_op_or_sext",
      "mode32_and_c_is_signed"]
  airvals := ["padding_size"]
  constraints := [boolean mode32, boolean cout, boolean resultIsA, boolean useFirstByte,
    boolean cIsSigned, bOpOrSextDef, mode32AndCIsSignedDef]
  busTerms := [lookupTable 0, lookupTable 1, lookupTable 2, lookupTable 3, lookupTable 4,
    lookupTable 5, lookupTable 6, lookupTable 7, proveOp, padding]

open Binary in
/-- On every row, `mode32 = 0` and `b_op` is one of the table's operations. The table has no sign
extension rows, so the lookups of the high bytes, whose operation is `b_op_or_sext`, rule out
`mode32 = 1`: it would make that operation `OP_SEXT_00` or `OP_SEXT_FF`. -/
theorem binaryAir_row_op {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p)
    {inst : Instance (ZMod p)} (hc : binaryAir.ConstraintsHold inst)
    (hg : binaryAir.Guarantees channels [BINARY_TABLE_BUS_ID] inst) {i : ℕ} (hi : i < binaryAir.N) :
    inst.witness 33 i = 0 ∧ (inst.witness 0 i).val ∈ tableOps := by
  have hi' : i < binaryAir.N := hi
  have cst (e : Expr) (he : e ∈ binaryAir.constraints) : e.eval (binaryAir.env inst) i = 0 :=
    hc e he i hi
  -- `mode32` and `c_is_signed` are bits, and `b_op_or_sext` is `b_op` or a sign extension
  have bm32 : inst.witness 33 i = 0 ∨ inst.witness 33 i = 1 := bool_cases (by
    simpa [boolean, mode32, Air.eval_witness_cur _ _ hi'] using
      cst (boolean mode32) (by simp [binaryAir]))
  have bcs : inst.witness 36 i = 0 ∨ inst.witness 36 i = 1 := bool_cases (by
    simpa [boolean, cIsSigned, Air.eval_witness_cur _ _ hi'] using
      cst (boolean cIsSigned) (by simp [binaryAir]))
  have hbos : inst.witness 37 i = inst.witness 33 i * (inst.witness 36 i * 1 + 512 -
      inst.witness 0 i) + inst.witness 0 i := by
    have h := cst bOpOrSextDef (by simp [binaryAir])
    simp [bOpOrSextDef, bOpOrSext, mode32, cIsSigned, bOp, OP_SEXT_FF, OP_SEXT_00,
      Air.eval_witness_cur _ _ hi'] at h
    linear_combination h
  -- the lookups of bytes 0 and 4 are rows of the table
  have g (k : ℕ) (hk : k < 8) := binaryLookup_guarantees h_table
    (Air.guarantees_of_rowTerm hg (t := lookupTable k)
      (by interval_cases k <;> simp [Air.rowTerms, binaryAir, lookupTable])
      (by simp [lookupTable]) hi)
  have g0 := (g 0 (by norm_num)).1
  have g4 := (g 4 (by norm_num)).1
  simp only [opOf, bOp, bOpOrSext, Air.eval_witness_cur _ _ hi', reduceIte, Nat.reduceLT] at g0 g4
  refine ⟨?_, g0⟩
  rcases bm32 with h | h
  · exact h
  -- `mode32 = 1` makes byte 4 look up `0x200` or `0x201`, which no row has
  exfalso
  have hop := (tableOps_facts g4).1
  rw [hbos, h, one_mul, sub_add_cancel] at hop
  rcases bcs with h' | h' <;> rw [h'] at hop <;> norm_num at hop
  · rw [show (512 : ZMod p) = ((512 : ℕ) : ZMod p) by norm_num,
      val_natCast_of_lt (by omega)] at hop
    omega
  · rw [show (513 : ZMod p) = ((513 : ℕ) : ZMod p) by norm_num,
      val_natCast_of_lt (by omega)] at hop
    omega

/-- Binary is sound in every system that gives the operation bus and the binary table bus their
meanings.

Binary relies on the binary table bus and its spec is `True`, so its soundness reduces to its
interactions meeting their requirements, given that its lookups are rows of the table. On each
row it makes eight lookups and one operation push, and each instance makes one padding term:

* The lookups are pulls, with no requirement.
* The operation push `[b_op + 0x10·mode32, a, b, c, cout]` must establish the operation's meaning.
  By the booleanity constraints, the flags are bits. The table has no sign extension rows, so the
  lookups of bytes 4 to 7, whose operation is `b_op_or_sext`, force `mode32 = 0`. Each carry is
  then an input carry of the next lookup, so below 4, and `decode_row` reads every lookup as the
  table's byte operation at the byte's position; `binary_bytes` turns the eight of them into the
  operation on 64-bit values. The limbs are rebuilt from four bytes each, and the field does not
  wrap around, since `p > 2³²`.
* The padding term carries `0 + 0 = 0` with flag 0, which is true whatever its multiplicity. -/
theorem binaryAir_soundness (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    binaryAir.Soundness channels [BINARY_TABLE_BUS_ID] fun _ => True := by
  open Binary in
  apply Air.soundness_of_rows
  · -- on row `i`, given the constraints and the guarantees of the lookups
    intro inst hc hg i hi x hx
    have hi' : i < binaryAir.N := hi
    have hp8 : 2 ^ 8 < p := by omega
    have : Fact (1 < p) := ⟨by omega⟩
    have r : rowAt 2097152 i 0 = i := rowAt_zero hi
    have cst (e : Expr) (he : e ∈ binaryAir.constraints) : e.eval (binaryAir.env inst) i = 0 :=
      hc e he i hi
    -- the flags are bits
    have bm32 : inst.witness 33 i = 0 ∨ inst.witness 33 i = 1 := bool_cases (by
      simpa [boolean, mode32, Air.eval_witness_cur _ _ hi'] using
        cst (boolean mode32) (by simp [binaryAir]))
    have bcout : inst.witness 32 i = 0 ∨ inst.witness 32 i = 1 := bool_cases (by
      simpa [boolean, cout, carry, Air.eval_witness_cur _ _ hi'] using
        cst (boolean cout) (by simp [binaryAir]))
    have br : inst.witness 34 i = 0 ∨ inst.witness 34 i = 1 := bool_cases (by
      simpa [boolean, resultIsA, Air.eval_witness_cur _ _ hi'] using
        cst (boolean resultIsA) (by simp [binaryAir]))
    have bu : inst.witness 35 i = 0 ∨ inst.witness 35 i = 1 := bool_cases (by
      simpa [boolean, useFirstByte, Air.eval_witness_cur _ _ hi'] using
        cst (boolean useFirstByte) (by simp [binaryAir]))
    have bcs : inst.witness 36 i = 0 ∨ inst.witness 36 i = 1 := bool_cases (by
      simpa [boolean, cIsSigned, Air.eval_witness_cur _ _ hi'] using
        cst (boolean cIsSigned) (by simp [binaryAir]))
    have hbos : inst.witness 37 i = inst.witness 33 i * (inst.witness 36 i * 1 + 512 -
        inst.witness 0 i) + inst.witness 0 i := by
      have h := cst bOpOrSextDef (by simp [binaryAir])
      simp [bOpOrSextDef, bOpOrSext, mode32, cIsSigned, bOp, OP_SEXT_FF, OP_SEXT_00,
        Air.eval_witness_cur _ _ hi'] at h
      linear_combination h
    have hm32cs : inst.witness 38 i = inst.witness 33 i * inst.witness 36 i := by
      have h := cst mode32AndCIsSignedDef (by simp [binaryAir])
      simp [mode32AndCIsSignedDef, mode32AndCIsSigned, mode32, cIsSigned,
        Air.eval_witness_cur _ _ hi'] at h
      linear_combination h
    -- every lookup is a row of the table
    have g (k : ℕ) (hk : k < 8) := binaryLookup_guarantees h_table
      (Air.guarantees_of_rowTerm hg (t := lookupTable k)
        (by interval_cases k <;> simp [Air.rowTerms, binaryAir, lookupTable])
        (by simp [lookupTable]) hi)
    have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num)
    have g2 := g 2 (by norm_num); have g3 := g 3 (by norm_num)
    have g4 := g 4 (by norm_num); have g5 := g 5 (by norm_num)
    have g6 := g 6 (by norm_num); have g7 := g 7 (by norm_num)
    simp only [pos, opOf, cin, flags, freeA, freeB, freeC, carry, bOp, bOpOrSext, mode32, mode64,
      resultIsA, useFirstByte, cIsSigned, mode32AndCIsSigned, Expr.eval_mul', Expr.eval_add',
      Expr.eval_sub', Expr.eval_const, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
      Air.eval_witness_cur _ _ hi', reduceIte, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
      Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero] at g0 g1 g2 g3 g4 g5 g6 g7
    -- no sign extension rows: `mode32 = 0`, so the high bytes look up `b_op`
    obtain ⟨hm32, -⟩ := binaryAir_row_op h_table hp hc hg hi
    rw [hm32, zero_mul, zero_add] at hbos
    rw [hm32, zero_mul] at hm32cs
    rw [hbos, hm32cs] at g4 g5 g6
    rw [hbos] at g7
    rw [hm32cs, hm32] at g3
    rw [hm32, sub_zero] at g7
    -- each carry is an input carry of the next byte, so below 4
    have hx0 := le_three_of_maxCin g1.2.2.1
    have hx1 := le_three_of_maxCin g2.2.2.1
    have hx2 := le_three_of_maxCin g3.2.2.1
    have hx3 := le_three_of_maxCin g4.2.2.1
    have hx4 := le_three_of_maxCin g5.2.2.1
    have hx5 := le_three_of_maxCin g6.2.2.1
    have hx6 := le_three_of_maxCin g7.2.2.1
    have hx7 : (inst.witness 32 i).val ≤ 3 := by have := val_le_one_of_cases bcout; omega
    have hr := val_le_one_of_cases br
    have hu := val_le_one_of_cases bu
    have hcs := val_le_one_of_cases bcs
    -- so the flags decode: each lookup is the table's byte operation
    obtain ⟨hop, ha0, hb0, -, e0, -, hu0⟩ := decode_row3 hp8 hx0 hr hu g0
    obtain ⟨-, ha1, hb1, -, e1, -, -⟩ := decode_row3 hp8 hx1 hr hu g1
    obtain ⟨-, ha2, hb2, -, e2, -, -⟩ := decode_row3 hp8 hx2 hr hu g2
    obtain ⟨-, ha3, hb3, -, e3, -, -, -⟩ := decode_row hp8 hx3 hr hu (by simp) g3
    obtain ⟨-, ha4, hb4, -, e4, -, -, -⟩ := decode_row hp8 hx4 hr hu (by simp) g4
    obtain ⟨-, ha5, hb5, -, e5, -, -, -⟩ := decode_row hp8 hx5 hr hu (by simp) g5
    obtain ⟨-, ha6, hb6, -, e6, -, -, -⟩ := decode_row hp8 hx6 hr hu (by simp) g6
    obtain ⟨-, ha7, hb7, -, e7, -, -, -⟩ := decode_row hp8 hx7 hr hu hcs g7
    -- the positions: `2·use_first_byte` on the lowest byte, 1 on the highest
    have hpos0 : (2 * inst.witness 35 i).val = 2 * usesFirstByte (inst.witness 0 i).val := by
      rw [← hu0]
      rcases bu with h | h <;> rw [h] <;> simp [ZMod.val_one]
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, val_natCast_of_lt (by omega)]
    rw [hpos0] at e0
    simp only [ZMod.val_zero, ZMod.val_one] at e0 e1 e2 e3 e4 e5 e6 e7
    -- so the row computes the operation on 64-bit values
    obtain ⟨hlo, hhi, hval, hflag⟩ := binary_bytes hop
      (a := fun k => (inst.witness (1 + k) i).val) (b := fun k => (inst.witness (9 + k) i).val)
      (c := fun k => (inst.witness (17 + k) i).val) (carry := fun k => (inst.witness (25 + k) i).val)
      (by
        intro k hk
        interval_cases k <;> simp only [bytePos] <;> norm_num <;>
          first
          | exact ⟨ha0, hb0, e0⟩ | exact ⟨ha1, hb1, e1⟩ | exact ⟨ha2, hb2, e2⟩
          | exact ⟨ha3, hb3, e3⟩ | exact ⟨ha4, hb4, e4⟩ | exact ⟨ha5, hb5, e5⟩
          | exact ⟨ha6, hb6, e6⟩ | exact ⟨ha7, hb7, e7⟩)
      (by have := val_le_one_of_cases bcout; simpa using this)
    simp only [limbOf, bytes8] at hlo hhi hval hflag
    norm_num at hlo hhi hval hflag
    -- the interaction is one of the row's nine terms
    simp [Air.rowInteractions, Air.rowTerms, binaryAir, lookupTable, proveOp, padding] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the lookups are pulls, with no requirement
    any_goals (exact binaryLookup_requirements h_table _ _ _ _ _ _ _ _ _)
    -- the operation push: its requirement is the operation's meaning on the rebuilt limbs
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval, Air.env,
      bOp, mode32, chunk, freeA, freeB, freeC, carry, cout, r, hm32]
    -- the operands' limbs being 32-bit is not needed: the bytes give it anyway
    intro _ _ _ _
    norm_num at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    -- each limb is the sum of its four bytes, with no wrap-around in the field
    simp only [limbs, OpSpec]
    rw [val_limb_add (by omega), val_limb (x0 := inst.witness 21 i) (by omega),
      val_limb (x0 := inst.witness 1 i) (by omega), val_limb (x0 := inst.witness 5 i) (by omega),
      val_limb (x0 := inst.witness 9 i) (by omega), val_limb (x0 := inst.witness 13 i) (by omega)]
    -- the table's operations do not write public outputs
    have hpub : (inst.witness 0 i).val ≠ OP_PUBOUT := by
      simp [tableOps] at hop
      rcases hop with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    refine ⟨by omega, by omega, fun _ => ⟨?_, ?_, opPublic_of_ne hpub⟩⟩
    · rw [show (2 : ℕ) ^ 32 = 4294967296 by norm_num]
      exact hval
    · rw [show (2 : ℕ) ^ 32 = 4294967296 by norm_num, ← hflag, ZMod.natCast_zmod_val]
  · -- the padding: it pulls `padding_size` copies of `0 + 0 = 0`; whatever its multiplicity,
    -- that message is true
    intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, binaryAir, lookupTable,
      Binary.proveOp, Binary.padding] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    exact (opSpec_iff (by omega) (by simp [modelledOps])).2
      ⟨by simp [opResult], by simp [opFlag, OP_ADD, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP,
        OP_LT_ABS_PN], opPublic_of_ne (by simp [OP_ADD, OP_PUBOUT])⟩
  · -- the spec is `True`
    intros
    trivial

/-- Binary relies on the binary table bus only, and adds requirements to the operation bus
only. -/
def binaryFormal (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    FormalAir (ZMod p) channels where
  air := binaryAir
  guaranteeBuses := [BINARY_TABLE_BUS_ID]
  soundness := binaryAir_soundness channels h_op h_table hp
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ inst _ i _
    simp only [binaryAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals (exact binaryLookup_requirements h_table _ _ _ _ _ _ _ _ _)
    all_goals simp [Binary.proveOp, Binary.padding] at hQ)

end Zisk
