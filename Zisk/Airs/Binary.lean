import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import Zisk.OperationChannel
import PilLean.Utils.Bytes
import Zisk.Airs.BinaryTable

/-!
# Binary (xor, and, and comparisons)

A cut-down `state-machines/binary/pil/binary.pil`: the binary operations proven by ZisK, byte by
byte against the binary table.

```
airtemplate Binary(const int N = 2**21) {
    col witness bits(7) b_op;
    col witness bits(8) free_in_a[8];
    col witness bits(8) free_in_b[8];
    col witness bits(8) free_in_c[8];
    col witness bits(1) carry[8];       // the carry of byte i is cin of byte i + 1

    const expr cout = carry[7];
    cout * (1 - cout) === 0;

    lookup_assumes(BINARY_TABLE_ID, [0, b_op, free_in_a[0], free_in_b[0], 0, free_in_c[0], carry[0]]);
    for (int i = 1; i < 8; i++) {
        lookup_assumes(BINARY_TABLE_ID,
            [i == 7, b_op, free_in_a[i], free_in_b[i], carry[i-1], free_in_c[i], carry[i]]);
    }

    expr a[2], b[2], c[2];
    for (int i = 0; i < 2; i++) { a[i] = 0; b[i] = 0; c[i] = 0; }
    for (int i = 0; i < 8; i++) {
        const int byte_weight = 256 ** (i % 4);
        a[i / 4] += byte_weight * free_in_a[i];
        b[i / 4] += byte_weight * free_in_b[i];
        c[i / 4] += byte_weight * free_in_c[i];
    }

    // In comparison operations, c = 0 and so the result is cout; otherwise, it is c
    c[0] += cout;

    proves_operation(op: b_op, a: a, b: b, c: c, flag: cout);

    airval padding_size;
    assumes_padding_operation(op: OP_XOR, padding_size: padding_size);
}
```

Padding rows are `0 xor 0 = 0`, with `b_op = OP_XOR`.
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

/-- What the binary table's rows give on eight bytes, chained by their carries: the operation on
the 64-bit numbers, with the result in the result bytes plus the last carry, and the flag in the
last carry. -/
theorem binary_bytes {o : ℕ} (ho : o ∈ tableOps) {a b c carry : ℕ → ℕ}
    (h : ∀ k < 8, a k < 2 ^ 8 ∧ b k < 2 ^ 8 ∧
      (c k, carry k) = byteOp o (k = 7) (a k) (b k) (if k = 0 then 0 else carry (k - 1))) :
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
  -- the seven low bytes of each operand, below `2⁵⁶`
  have hla : ∀ v ∈ [a 0, a 1, a 2, a 3, a 4, a 5, a 6], v < 2 ^ 8 := by simp; omega
  have hlb : ∀ v ∈ [b 0, b 1, b 2, b 3, b 4, b 5, b 6], v < 2 ^ 8 := by simp; omega
  have hx : bytesValue [a 0, a 1, a 2, a 3, a 4, a 5, a 6] < 2 ^ 56 := by
    simp [bytesValue]; omega
  have hy : bytesValue [b 0, b 1, b 2, b 3, b 4, b 5, b 6] < 2 ^ 56 := by
    simp [bytesValue]; omega
  simp [tableOps] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · -- xor: byte by byte, with no carry
    simp [byteOp] at h0 h1 h2 h3 h4 h5 h6 h7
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
    norm_num [OP_ADD, OP_XOR, OP_LTU, OP_LT, OP_EQ]
    refine ⟨by omega, by omega, ?_⟩
    have e := xor_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    norm_num at e
    exact e.symm
  · -- and: byte by byte, with no carry
    simp [byteOp, OP_XOR, OP_AND] at h0 h1 h2 h3 h4 h5 h6 h7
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
    norm_num [OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ]
    refine ⟨by omega, by omega, ?_⟩
    have e := and_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    norm_num at e
    exact e.symm
  · -- unsigned less-than: the chain over the seven low bytes, and the highest byte
    simp [byteOp, OP_XOR, OP_AND, OP_LTU] at h0 h1 h2 h3 h4 h5 h6 h7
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
    simp [byteOp, OP_XOR, OP_AND, OP_LTU, OP_LT] at h0 h1 h2 h3 h4 h5 h6 h7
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
  · -- equality: the not-equal chain over the seven low bytes, turned around on the highest
    simp [byteOp, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ] at h0 h1 h2 h3 h4 h5 h6 h7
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
      OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ]
    split_ifs <;> norm_num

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

namespace Binary

/-! Witness columns: `b_op` (0), `free_in_a` (1–8), `free_in_b` (9–16), `free_in_c` (17–24),
`carry` (25–32). -/

def bOp : Expr := .witness 0 0
def freeA (i : ℕ) : Expr := .witness (1 + i) 0
def freeB (i : ℕ) : Expr := .witness (9 + i) 0
def freeC (i : ℕ) : Expr := .witness (17 + i) 0
def carry (i : ℕ) : Expr := .witness (25 + i) 0

/-- `cout = carry[7]` -/
def cout : Expr := carry 7

/-- The position indicator of byte `k`: 1 on the highest byte. -/
def pos (k : ℕ) : Expr := .const (if k = 7 then 1 else 0)

/-- The carry into byte `k`: 0 into the lowest byte, `carry[k-1]` into the others. -/
def cin (k : ℕ) : Expr := if k = 0 then .const 0 else carry (k - 1)

/-- Chunk `k` of a byte array: `0 + 1·x[4k] + 2⁸·x[4k+1] + 2¹⁶·x[4k+2] + 2²⁴·x[4k+3]`. -/
def chunk (x : ℕ → Expr) (k : ℕ) : Expr :=
  .add (.add (.add (.add (.const 0) (.mul (.const 1) (x (4 * k))))
      (.mul (.const (2 ^ 8)) (x (4 * k + 1)))) (.mul (.const (2 ^ 16)) (x (4 * k + 2))))
    (.mul (.const (2 ^ 24)) (x (4 * k + 3)))

/-- `cout * (1 - cout) === 0` -/
def coutBool : Expr := .sub (.mul cout (.sub (.const 1) cout)) (.const 0)

/-- `lookup_assumes(BINARY_TABLE_ID, [pos, b_op, free_in_a[k], free_in_b[k], cin, free_in_c[k],
carry[k]])` -/
def lookupTable (k : ℕ) : BusTerm :=
  binaryLookup (pos k) bOp (freeA k) (freeB k) (cin k) (freeC k) (carry k)

/-- `proves_operation(op: b_op, a: a, b: b, c: c, flag: cout)`, with `c[0] += cout` -/
def proveOp : BusTerm :=
  provesOperation bOp [chunk freeA 0, chunk freeA 1] [chunk freeB 0, chunk freeB 1]
    [.add (chunk freeC 0) cout, chunk freeC 1] cout

def padding : BusTerm :=
  assumesPaddingOperation (.const OP_XOR) (paddingSize := .airval 0)

end Binary

open Binary in
def binaryAir : Air where
  name := "Binary"
  N := 2 ^ 21
  witness := ["b_op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++
    (List.range 8).map (s!"free_in_b[{·}]") ++ (List.range 8).map (s!"free_in_c[{·}]") ++
    (List.range 8).map (s!"carry[{·}]")
  airvals := ["padding_size"]
  constraints := [coutBool]
  busTerms := [lookupTable 0, lookupTable 1, lookupTable 2, lookupTable 3, lookupTable 4,
    lookupTable 5, lookupTable 6, lookupTable 7, proveOp, padding]

/-- Binary is sound in every system that gives the operation bus and the binary table bus their
meanings.

Binary relies on the binary table bus and its spec is `True`, so its soundness reduces to its
interactions meeting their requirements, given that its lookups are honest table rows. On each
row it makes eight lookups and one operation push, and each instance makes one padding term:

* The lookups are pulls, with no requirement.
* The operation push `[b_op, a, b, c, cout]` must establish the operation's meaning. The lookups
  say that `b_op` is one of the table's operations, that every `a_k`, `b_k` is a byte, and that
  each `c_k` and carry are what the operation gives on them; `binary_bytes` turns that into the
  operation on 64-bit values. The limbs are rebuilt from four bytes each, and the field does not
  wrap around, since `p > 2³²`.
* The padding term carries `0 xor 0 = 0` with flag 0, which is true whatever its multiplicity. -/
theorem binaryAir_soundness (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    binaryAir.Soundness channels [BINARY_TABLE_BUS_ID] fun _ => True := by
  open Binary in
  apply Air.soundness_of_rows
  · -- on row `i`, given the guarantees of the lookups
    intro inst _ hg i hi x hx
    have hi' : i < binaryAir.N := hi
    have r : rowAt 2097152 i 0 = i := rowAt_zero hi
    -- every byte triple is a row of the table, under the row's operation
    have byte (k : ℕ) (hk : k < 8) :
        (inst.witness 0 i).val ∈ tableOps ∧ (inst.witness (1 + k) i).val < 2 ^ 8 ∧
          (inst.witness (9 + k) i).val < 2 ^ 8 ∧
          ((inst.witness (17 + k) i).val, (inst.witness (25 + k) i).val) =
            byteOp (inst.witness 0 i).val (k = 7) (inst.witness (1 + k) i).val
              (inst.witness (9 + k) i).val
              (if k = 0 then 0 else (inst.witness (25 + (k - 1)) i).val) := by
      have g := binaryLookup_guarantees h_table (Air.guarantees_of_rowTerm hg (t := lookupTable k)
        (by interval_cases k <;> simp [Air.rowTerms, binaryAir, lookupTable])
        (by simp [lookupTable]) hi)
      have : Fact (1 < p) := ⟨by omega⟩
      interval_cases k <;>
        simpa [lookupTable, pos, cin, bOp, freeA, freeB, freeC, carry, ZMod.val_one,
          Air.eval_witness_cur _ _ hi'] using g
    -- so the row computes the operation on 64-bit values
    obtain ⟨hlo, hhi, hval, hflag⟩ := binary_bytes (byte 0 (by norm_num)).1
      (a := fun k => (inst.witness (1 + k) i).val) (b := fun k => (inst.witness (9 + k) i).val)
      (c := fun k => (inst.witness (17 + k) i).val) (carry := fun k => (inst.witness (25 + k) i).val)
      (fun k hk => (byte k hk).2)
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
      bOp, chunk, freeA, freeB, freeC, carry, cout, r]
    -- the operands' limbs being 32-bit is not needed: the bytes give it anyway
    intro _ _ _ _
    -- the operand bytes
    have ha (k : ℕ) (hk : k < 8) := (byte k hk).2.1
    have hb (k : ℕ) (hk : k < 8) := (byte k hk).2.2.1
    have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num)
    have a2 := ha 2 (by norm_num); have a3 := ha 3 (by norm_num)
    have a4 := ha 4 (by norm_num); have a5 := ha 5 (by norm_num)
    have a6 := ha 6 (by norm_num); have a7 := ha 7 (by norm_num)
    have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num)
    have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num)
    have b4 := hb 4 (by norm_num); have b5 := hb 5 (by norm_num)
    have b6 := hb 6 (by norm_num); have b7 := hb 7 (by norm_num)
    norm_num at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    -- each limb is the sum of its four bytes, with no wrap-around in the field
    simp only [limbs, OpSpec]
    rw [val_limb_add (by omega), val_limb (x0 := inst.witness 21 i) (by omega),
      val_limb (x0 := inst.witness 1 i) (by omega), val_limb (x0 := inst.witness 5 i) (by omega),
      val_limb (x0 := inst.witness 9 i) (by omega), val_limb (x0 := inst.witness 13 i) (by omega)]
    -- the table's operations do not write public outputs
    have hpub : (inst.witness 0 i).val ≠ OP_PUBOUT := by
      have h := (byte 0 (by norm_num)).1
      simp [tableOps] at h
      rcases h with h | h | h | h | h <;> rw [h] <;> decide
    refine ⟨by omega, by omega, fun _ => ⟨?_, ?_, opPublic_of_ne hpub⟩⟩
    · rw [show (2 : ℕ) ^ 32 = 4294967296 by norm_num]
      exact hval
    · rw [show (2 : ℕ) ^ 32 = 4294967296 by norm_num, ← hflag, ZMod.natCast_zmod_val]
  · -- the padding: it pulls `padding_size` copies of `0 xor 0 = 0`; whatever its multiplicity,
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
      ⟨by simp [opResult, OP_ADD, OP_XOR], by simp [opFlag, OP_XOR, OP_LTU, OP_LT, OP_EQ],
        opPublic_of_ne (by simp [OP_XOR, OP_PUBOUT])⟩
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
