import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Utils.ZMod
import Zisk.OperationChannel
import Zisk.Airs.ArithTable
import Zisk.Airs.ArithRangeTable

/-!
# Arith (multiplications)

A cut-down `state-machines/arith/pil/arith.pil`: the multiplications `MULU`, `MULUH`, `MULSUH`,
`MUL`, `MULH` and `MUL_W`, proven chunk by chunk.

```
airtemplate Arith(const int N = 2**18) {
    const int CHUNK_SIZE = 2**16;
    const int CHUNKS_INPUT = 4;
    const int CHUNKS_OP = CHUNKS_INPUT * 2;

    // Every 64-bit value is four 16-bit chunks: a = a[0] + 2^16 a[1] + 2^32 a[2] + 2^48 a[3].
    // a and b are the operands; the 128-bit product is c + 2^64 d: c its low half, d its high.
    // A product of two chunks is below 2^32 and a column sums at most four of them, so every
    // equation below stays far below p and holds on the integers.
    col witness carry[CHUNKS_OP - 1];
    col witness a[CHUNKS_INPUT];
    col witness b[CHUNKS_INPUT];
    col witness c[CHUNKS_INPUT];
    col witness d[CHUNKS_INPUT];

    // na, nb: a, b are negative, read as signed (their top bits, by the range checks below)
    // np:     the product is negative, so c + 2^64 d holds it in two's complement: 2^128 - |a·b|
    // sext:   a 32-bit result is sign-extended to 64 bits
    // m32:    a 32-bit operation
    col witness na, nb, np, sext, m32;
    na * (1 - na) === 0;
    nb * (1 - nb) === 0;
    np * (1 - np) === 0;
    sext * (1 - sext) === 0;
    m32 * (1 - m32) === 0;

    // main_mul:       the operation returns the low half c, not the high d
    // signed:         a or b is signed
    // result_is_zero: the product is 0, and so has no sign (see below)
    col witness main_mul, signed, result_is_zero;
    main_mul * (main_mul - 1) === 0;
    signed * (1 - signed) === 0;
    result_is_zero * (1 - result_is_zero) === 0;

    // The AIR multiplies absolute values, so it never sign-extends to 128 bits. With
    //   |a| = (1 - 2·na)·a + 2^64·na        (a if na = 0, 2^64 - a if na = 1)
    // the product of absolute values expands to
    //   |a|·|b| = fab·a·b + 2^64·(na_fb·b + nb_fa·a) + 2^128·na·nb.
    // fab, na_fb and nb_fa are columns, not expressions, to keep every constraint of degree 3.
    col witness fab, na_fb, nb_fa;
    fab <== 1 - 2 * na - 2 * nb + 4 * na * nb;   // (1 - 2·na)·(1 - 2·nb): 1 if same sign, else -1
    na_fb <== na * (1 - 2 * nb);                 // 1 if only a is negative, -1 if both are, else 0
    nb_fa <== nb * (1 - 2 * na);                 // 1 if only b is negative, -1 if both are, else 0

    // Schoolbook multiplication: column k holds the products a[i]·b[j] with i + j = k, less the
    // result chunk that belongs there. On the product side,
    //   |a|·|b| = (1 - 2·np)(c + 2^64·d) + 2^128·np,
    // so -c[k] + 2·np·c[k] is -(1 - 2·np)·c[k], and so for d.
    //
    //   k:    0     1     2     3     4     5     6     7
    //       a0b0  a1b0  a2b0  a3b0  a3b1  a3b2  a3b3                 times fab
    //             a0b1  a1b1  a2b1  a2b2  a2b3
    //                   a0b2  a1b2  a1b3
    //                         a0b3
    //                               b0    b1    b2    b3             times na_fb: 2^64 na_fb b
    //                               a0    a1    a2    a3             times nb_fa: 2^64 nb_fa a
    //                                                 2^16 na nb     2^128 na nb
    //                                                 -2^16 np       the 2^128 np of the product
    //      -c0   -c1   -c2   -c3   -d0   -d1   -d2   -d3             times (1 - 2 np)
    //
    // With m32 = 1 the operands are 32-bit, and the 2^64 terms move to 2^32 (columns 2 to 4).
    // ZisK uses them for its signed 32-bit divisions; on multiplications the table makes
    // na = nb = np = 0 when m32 = 1, so they are 0.
    const expr eq[8];
    eq[0] = fab * a[0] * b[0] - c[0] + 2 * np * c[0];
    eq[1] = fab * a[1] * b[0] + fab * a[0] * b[1] - c[1] + 2 * np * c[1];
    eq[2] = fab * a[2] * b[0] + fab * a[1] * b[1] + fab * a[0] * b[2]
            + a[0] * nb_fa * m32 + b[0] * na_fb * m32 - c[2] + 2 * np * c[2];
    eq[3] = fab * a[3] * b[0] + fab * a[2] * b[1] + fab * a[1] * b[2] + fab * a[0] * b[3]
            + a[1] * nb_fa * m32 + b[1] * na_fb * m32 - c[3] + 2 * np * c[3];
    eq[4] = fab * a[3] * b[1] + fab * a[2] * b[2] + fab * a[1] * b[3] + na * nb * m32
            + b[0] * na_fb * (1 - m32) + a[0] * nb_fa * (1 - m32) - np * m32
            - d[0] + 2 * np * d[0];
    eq[5] = fab * a[3] * b[2] + fab * a[2] * b[3]
            + a[1] * nb_fa * (1 - m32) + b[1] * na_fb * (1 - m32) - d[1] + d[1] * 2 * np;
    eq[6] = fab * a[3] * b[3] + a[2] * nb_fa * (1 - m32) + b[2] * na_fb * (1 - m32)
            - d[2] + 2 * np * d[2];
    eq[7] = CHUNK_SIZE * na * nb * (1 - m32) + a[3] * nb_fa * (1 - m32) + b[3] * na_fb * (1 - m32)
            - CHUNK_SIZE * np * (1 - m32) - d[3] + 2 * np * d[3];

    // A column's sum does not fit in 16 bits: what is left over moves to the next column. Weighted
    // by 2^(16 k) and summed, the carries cancel in pairs, and what is left is
    //   sum_k eq[k] 2^(16 k) = 0,   that is   |a|·|b| = (1 - 2 np)(c + 2^64 d) + 2^128 np.
    // Carries are signed: the signs make columns negative, and a negative column borrows from the
    // next. The range table bounds them by 262142 < 2^18 in absolute value (column 3 adds four
    // products below 2^32: |carry| < 4·2^16).
    eq[0] - carry[0] * CHUNK_SIZE === 0;
    for (int index = 1; index < CHUNKS_OP - 1; ++index) {
        eq[index] + carry[index-1] - carry[index] * CHUNK_SIZE === 0;
    }
    eq[CHUNKS_OP - 1] + carry[CHUNKS_OP - 2] === 0;

    col witness op;

    // A zero product has no sign. In 0·(-5) the signs differ, so the table wants np = 1, but then
    // c + 2^64 d would be 2^128, which does not fit: no witness would prove it. result_is_zero is
    // the way out: the table allows np = 0 with different signs only with it, and then every
    // chunk of c and d is 0 (they are non-negative, so their sum is 0 only if each is).
    expr sum_all_cs = 0;
    expr sum_all_ds = 0;
    for (int index = 0; index < CHUNKS_INPUT; ++index) {
        sum_all_cs = sum_all_cs + c[index];
        sum_all_ds = sum_all_ds + d[index];
    }
    result_is_zero * (sum_all_cs + sum_all_ds) === 0;

    // On the bus, values are two 32-bit limbs. The result is the half the operation asks for: c for
    // MULU, MUL and MUL_W (main_mul), d for MULUH, MULSUH and MULH (secondary).
    const expr secondary = 1 - main_mul;
    const expr bus_a0 = a[0] + a[1] * CHUNK_SIZE;
    const expr bus_a1 = a[2] + a[3] * CHUNK_SIZE;
    const expr bus_b0 = b[0] + b[1] * CHUNK_SIZE;
    const expr bus_b1 = b[2] + b[3] * CHUNK_SIZE;
    const expr bus_res0 = secondary * (d[0] + d[1] * CHUNK_SIZE) + main_mul * (c[0] + c[1] * CHUNK_SIZE);
    const expr bus_res1_64 = secondary * (d[2] + d[3] * CHUNK_SIZE) + main_mul * (c[2] + c[3] * CHUNK_SIZE);

    // The high limb: for a 32-bit result, all ones or all zeros, its sign extension; otherwise
    // the high limb of the half returned.
    col witness bus_res1;
    bus_res1 <== sext * 0xFFFF_FFFF + (1 - m32) * bus_res1_64;

    // A 32-bit operation has 32-bit operands.
    m32 * bus_a1 === 0;
    m32 * bus_b1 === 0;

    // Rows that prove nothing prove 0 · 0 = 0; this term cancels them on the bus.
    airval padding_size;
    assumes_padding_operation(op: OP_MULU, a:[0,0], b:[0,0], c:[0,0], flag:0, padding_size:);

    proves_operation(op:, a: [bus_a0, bus_a1], b: [bus_b0, bus_b1], c: [bus_res0, bus_res1], flag: 0);

    for (int index = 0; index < length(carry); ++index) {
         arith_range_table_assumes(ARITH_RANGE_CARRY, carry[index]);
    }

    // The table ties the flags to the operation: which operands are signed (MULU and MULUH none,
    // MULSUH a, MUL and MULH both), np = na xor nb unless result_is_zero, main_mul, and, in
    // range_ab and range_cd, the slots of the range table to check the chunks against.
    col witness range_ab, range_cd;
    arith_table_assumes(op, m32, 0, na, nb, np, 0, sext, 0, 0, main_mul, 0, signed,
                        result_is_zero, 0, range_ab, range_cd);

    // The range checks make the flags the bits they claim to be. The top chunk of a signed value
    // is checked at a slot whose range is POS, [0, 2^15), if its sign flag is 0, and NEG,
    // [2^15, 2^16), if it is 1: so na is the top bit of a, nb of b, and np of d. For MUL_W, c[1]
    // gets the slot of sext, so sext is bit 31 of the result. Every other chunk gets a FULL
    // slot, any 16-bit value. One rid names four slots, read at offsets 0 to 3: range_ab for
    // a[3], a[1], b[3], b[1], and range_cd for c[3], c[1], d[3], d[1].
    arith_range_table_assumes(range_ab + 1, a[1]);
    arith_range_table_assumes(range_ab + 3, b[1]);
    arith_range_table_assumes(range_cd + 1, c[1]);
    arith_range_table_assumes(range_cd + 3, d[1]);
    arith_range_table_assumes(range_ab, a[3]);
    arith_range_table_assumes(range_ab + 2, b[3]);
    arith_range_table_assumes(range_cd, c[3]);
    arith_range_table_assumes(range_cd + 2, d[3]);
    for (int index = 0; index < 2; ++index) {
        arith_range_table_assumes(ARITH_RANGE_16_BITS, a[2 * index]);
        arith_range_table_assumes(ARITH_RANGE_16_BITS, b[2 * index]);
        arith_range_table_assumes(ARITH_RANGE_16_BITS, c[2 * index]);
        arith_range_table_assumes(ARITH_RANGE_16_BITS, d[2 * index]);
    }
}
```

## Why it is sound

Each row proves `op(a, b) = c` on the operation bus. Read as integers, the eight chunk equations,
weighted by `2¹⁶ᵏ` and summed, cancel the carries and leave

  `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`,

where `|a| = a` if `na = 0` and `2⁶⁴ - a` if `na = 1` (`mul_identity`). Each equation holds on the
integers, not only in the field, because its terms are bounded: chunks are 16-bit and carries are
below `2¹⁸` in absolute value, by the range table, so each side stays far below `p > 2³⁶`.

The table ties the flags to the operation: `na` and `nb` are the signs of `a` and `b` for the
signed operands, read off the top chunks by the ranges of their slots; `np` is the sign of the
product, unless it is zero (`result_is_zero`). Then `c + 2⁶⁴ d` is the product of `a` and `b`,
signed as the operation says, modulo `2¹²⁸` (`signed_product`), and the result on the bus, `c` or
`d`, is what ZisK's emulator computes (`mul_result`).

## An example: `MULH(-2, 3)`

The high 64 bits of the signed product `-2 · 3 = -6` are all ones: `-1`. The row holds, in chunks
written high to low,

| | value | chunks | flag |
|---|---|---|---|
| `a` | `2⁶⁴ - 2` | `FFFF FFFF FFFF FFFE` | `na = 1`: `a[3]` checked `NEG` |
| `b` | `3` | `0000 0000 0000 0003` | `nb = 0` |
| `c` | `2⁶⁴ - 6` | `FFFF FFFF FFFF FFFA` | `np = 1`: `c + 2⁶⁴ d = 2¹²⁸ - 6` |
| `d` | `2⁶⁴ - 1` | `FFFF FFFF FFFF FFFF` | returned, as `main_mul = 0` |

with `fab = -1`, `na_fb = 1` and `nb_fa = 0`. Column by column, with `m32 = 0`:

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
def mulEq (na nb np m32 : ℤ) (a b c d : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => fabZ na nb * P 0 0 - c 0 + 2 * np * c 0
  | 1 => fabZ na nb * P 1 0 + fabZ na nb * P 0 1 - c 1 + 2 * np * c 1
  | 2 => fabZ na nb * P 2 0 + fabZ na nb * P 1 1 + fabZ na nb * P 0 2 +
      a 0 * nbFaZ na nb * m32 + b 0 * naFbZ na nb * m32 - c 2 + 2 * np * c 2
  | 3 => fabZ na nb * P 3 0 + fabZ na nb * P 2 1 + fabZ na nb * P 1 2 +
      fabZ na nb * P 0 3 + a 1 * nbFaZ na nb * m32 + b 1 * naFbZ na nb * m32 - c 3 +
      2 * np * c 3
  | 4 => fabZ na nb * P 3 1 + fabZ na nb * P 2 2 + fabZ na nb * P 1 3 +
      na * nb * m32 + b 0 * naFbZ na nb * (1 - m32) + a 0 * nbFaZ na nb * (1 - m32) - np * m32 -
      d 0 + 2 * np * d 0
  | 5 => fabZ na nb * P 3 2 + fabZ na nb * P 2 3 + a 1 * nbFaZ na nb * (1 - m32) +
      b 1 * naFbZ na nb * (1 - m32) - d 1 + d 1 * 2 * np
  | 6 => fabZ na nb * P 3 3 + a 2 * nbFaZ na nb * (1 - m32) + b 2 * naFbZ na nb * (1 - m32) -
      d 2 + 2 * np * d 2
  | 7 => 65536 * na * nb * (1 - m32) + a 3 * nbFaZ na nb * (1 - m32) +
      b 3 * naFbZ na nb * (1 - m32) - 65536 * np * (1 - m32) - d 3 + 2 * np * d 3
  | _ => 0

/-- The constraints on `eq[k]`, with the carries. -/
def mulCarried (na nb np m32 : ℤ) (a b c d k : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : ℕ → ℤ
  | 0 => mulEq na nb np m32 a b c d P 0 - k 0 * 65536
  | 1 => mulEq na nb np m32 a b c d P 1 + k 0 - k 1 * 65536
  | 2 => mulEq na nb np m32 a b c d P 2 + k 1 - k 2 * 65536
  | 3 => mulEq na nb np m32 a b c d P 3 + k 2 - k 3 * 65536
  | 4 => mulEq na nb np m32 a b c d P 4 + k 3 - k 4 * 65536
  | 5 => mulEq na nb np m32 a b c d P 5 + k 4 - k 5 * 65536
  | 6 => mulEq na nb np m32 a b c d P 6 + k 5 - k 6 * 65536
  | 7 => mulEq na nb np m32 a b c d P 7 + k 6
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

/-- **The chunk equations on integers.** If the eight constraints on `eq[k]` hold in the field,
with 16-bit chunks, carries of at most `262142` in absolute value and boolean flags, then each holds
on the integers, since none reaches `p > 2³⁶`; weighted by `2¹⁶ᵏ` and summed, the carries cancel,
and what is left is `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`, written out. For a 32-bit
multiplication (`m32 = 1`) the signs are all 0, as the table says, and it is `a · b = c + 2⁶⁴ d`.
`P i j` is the partial product `a i * b j`. -/
theorem mul_identity (hp : 2 ^ 36 < p) {na nb np m32 : ℤ} {a b c d k : ℕ → ℤ} {P : ℕ → ℕ → ℤ}
    (hna : na = 0 ∨ na = 1) (hnb : nb = 0 ∨ nb = 1) (hnp : np = 0 ∨ np = 1)
    (hm32 : m32 = 0 ∨ m32 = 1) (hm : m32 = 1 → na = 0 ∧ nb = 0 ∧ np = 0)
    (ha : ∀ j < 4, 0 ≤ a j ∧ a j < 2 ^ 16) (hb : ∀ j < 4, 0 ≤ b j ∧ b j < 2 ^ 16)
    (hc : ∀ j < 4, 0 ≤ c j ∧ c j < 2 ^ 16) (hd : ∀ j < 4, 0 ≤ d j ∧ d j < 2 ^ 16)
    (hk : ∀ j < 7, -262142 ≤ k j ∧ k j ≤ 262142)
    (hP : ∀ i j, P i j = a i * b j)
    (h : ∀ j < 8, ((mulCarried na nb np m32 a b c d k P j : ℤ) : ZMod p) = 0) :
    fabZ na nb * chunks4 a * chunks4 b +
        2 ^ 64 * (nbFaZ na nb * chunks4 a + naFbZ na nb * chunks4 b) + 2 ^ 128 * (na * nb - np) =
      (1 - 2 * np) * (chunks4 c + 2 ^ 64 * chunks4 d) := by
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
  simp only [mulCarried, mulEq] at h0 h1 h2 h3 h4 h5 h6 h7
  rcases hm32 with rfl | rfl
  · rcases hna with rfl | rfl <;> rcases hnb with rfl | rfl <;> rcases hnp with rfl | rfl <;>
    · simp only [fabZ, naFbZ, nbFaZ] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
      have e0 := lift_zero hp h0 (by omega) (by omega)
      have e1 := lift_zero hp h1 (by omega) (by omega)
      have e2 := lift_zero hp h2 (by omega) (by omega)
      have e3 := lift_zero hp h3 (by omega) (by omega)
      have e4 := lift_zero hp h4 (by omega) (by omega)
      have e5 := lift_zero hp h5 (by omega) (by omega)
      have e6 := lift_zero hp h6 (by omega) (by omega)
      have e7 := lift_zero hp h7 (by omega) (by omega)
      simp only [chunks4, hP] at *
      linear_combination e0 + 2 ^ 16 * e1 + 2 ^ 32 * e2 + 2 ^ 48 * e3 + 2 ^ 64 * e4 +
        2 ^ 80 * e5 + 2 ^ 96 * e6 + 2 ^ 112 * e7
  · obtain ⟨rfl, rfl, rfl⟩ := hm rfl
    simp only [fabZ, naFbZ, nbFaZ] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    have e0 := lift_zero hp h0 (by omega) (by omega)
    have e1 := lift_zero hp h1 (by omega) (by omega)
    have e2 := lift_zero hp h2 (by omega) (by omega)
    have e3 := lift_zero hp h3 (by omega) (by omega)
    have e4 := lift_zero hp h4 (by omega) (by omega)
    have e5 := lift_zero hp h5 (by omega) (by omega)
    have e6 := lift_zero hp h6 (by omega) (by omega)
    have e7 := lift_zero hp h7 (by omega) (by omega)
    simp only [chunks4, hP] at *
    linear_combination e0 + 2 ^ 16 * e1 + 2 ^ 32 * e2 + 2 ^ 48 * e3 + 2 ^ 64 * e4 +
      2 ^ 80 * e5 + 2 ^ 96 * e6 + 2 ^ 112 * e7


/-! ## What the product is -/


/-- **The signed product.** If `|a| · |b| = (1 - 2 np) · (c + 2⁶⁴ d) + 2¹²⁸ np`, with `c` and `d`
64-bit, `np = 1` only for operands of different signs, and a zero product (`np = 0` with different
signs) in `c = d = 0`, then `c` is the low 64 bits of `a · b`, and `d` the high 64 bits of the
product of `a` and `b` read as signed by `na` and `nb`. -/
theorem signed_product {na nb np A B C D : ℤ} (hna : na = 0 ∨ na = 1) (hnb : nb = 0 ∨ nb = 1)
    (hnp : np = 0 ∨ np = 1) (hC : 0 ≤ C) (hC' : C < 2 ^ 64) (hD : 0 ≤ D) (hD' : D < 2 ^ 64)
    (h : fabZ na nb * A * B + 2 ^ 64 * (nbFaZ na nb * A + naFbZ na nb * B) +
      2 ^ 128 * (na * nb - np) = (1 - 2 * np) * (C + 2 ^ 64 * D))
    (hneg : np = 1 → na ≠ nb) (hzero : np = 0 → na ≠ nb → C = 0 ∧ D = 0) :
    C = A * B % 2 ^ 64 ∧ D = (A - 2 ^ 64 * na) * (B - 2 ^ 64 * nb) / 2 ^ 64 % 2 ^ 64 := by
  rw [show (A - 2 ^ 64 * na) * (B - 2 ^ 64 * nb) =
    A * B - 2 ^ 64 * (nb * A) - 2 ^ 64 * (na * B) + 2 ^ 128 * (na * nb) by ring]
  rw [show fabZ na nb * A * B = fabZ na nb * (A * B) by ring] at h
  generalize A * B = X at h ⊢
  rcases hna with rfl | rfl <;> rcases hnb with rfl | rfl <;> rcases hnp with rfl | rfl <;>
    simp only [fabZ, naFbZ, nbFaZ] at h <;> omega

/-- A 64-bit value whose sign `na` is its top bit is `A - 2⁶⁴ na`, read as signed. -/
theorem toSigned64_of_sign {A na : ℕ} (hA : A < 2 ^ 64) (hna : na ≤ 1) (h : na = 1 ↔ 2 ^ 63 ≤ A) :
    toSigned64 A = (A : ℤ) - 2 ^ 64 * na := by
  unfold toSigned64
  split_ifs <;> omega

/-- The value of four 16-bit chunks. -/
def chunksN (x : ℕ → ℕ) : ℕ := x 0 + 2 ^ 16 * x 1 + 2 ^ 32 * x 2 + 2 ^ 48 * x 3

/-- **What a row computes.** On numbers: given the chunk identity of `mul_identity`, what the table
says about the operation and its flags, and the signs the range table reads off the top chunks,
the result a row puts on the bus, `bus_res0 + 2³² · bus_res1`, is what ZisK's emulator computes. -/
theorem mul_result {op m32 na nb np sext mm rz : ℕ} {a b c d : ℕ → ℕ}
    (hm32 : m32 ≤ 1) (hna : na ≤ 1) (hnb : nb ≤ 1) (hnp : np ≤ 1) (hsext : sext ≤ 1) (hmm : mm ≤ 1)
    (ha : ∀ j < 4, a j < 2 ^ 16) (hb : ∀ j < 4, b j < 2 ^ 16) (hc : ∀ j < 4, c j < 2 ^ 16)
    (hd : ∀ j < 4, d j < 2 ^ 16)
    (h : fabZ na nb * chunksN a * chunksN b +
        2 ^ 64 * (nbFaZ na nb * chunksN a + naFbZ na nb * chunksN b) + 2 ^ 128 * (na * nb - np) =
      (1 - 2 * (np : ℤ)) * (chunksN c + 2 ^ 64 * chunksN d))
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
  have ops : OP_MULU = 0xb0 ∧ OP_MULUH = 0xb1 ∧ OP_MULSUH = 0xb3 ∧ OP_MUL = 0xb4 ∧
      OP_MULH = 0xb5 ∧ OP_MUL_W = 0xb6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ops
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `MULU`: the low 64 bits of the product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 1 := hmmop.2 (.inl rfl)
    subst h0 h1
    rw [hsx rfl]
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU]
    omega
  · -- `MULUH`: the high 64 bits of the unsigned product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 0 := by have := hmmop.not.2 (by decide); omega
    obtain rfl := hua (.inr rfl)
    obtain rfl := hub (.inr (.inl rfl))
    subst h0 h1
    rw [hsx rfl]
    simp at eD
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH]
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
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH,
      OP_MULSUH, high64]
    omega
  · -- `MUL`: the low 64 bits of the product, the same signed or unsigned
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 1 := hmmop.2 (.inr (.inl rfl))
    subst h0 h1
    rw [hsx rfl]
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH,
      OP_MULSUH, OP_MUL]
    omega
  · -- `MULH`: the high 64 bits of the signed product
    have h0 : m32 = 0 := by have := hm32op.not.2 (by decide); omega
    have h1 : mm = 0 := by have := hmmop.not.2 (by decide); omega
    subst h0 h1
    rw [hsx rfl]
    have sA := toSigned64_of_sign hA hna ((hsa (.inr (.inr rfl))).trans topA.symm)
    have sB := toSigned64_of_sign hB hnb ((hsb (.inr rfl)).trans topB.symm)
    rw [← sA, ← sB] at eD
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH,
      OP_MULSUH, OP_MUL, OP_MULH, high64]
    omega
  · -- `MUL_W`: the low 32 bits of the product of 32-bit values, sign-extended
    have h0 : m32 = 1 := hm32op.2 rfl
    have h1 : mm = 1 := hmmop.2 (.inr (.inr rfl))
    obtain ⟨rfl, rfl, rfl⟩ := hw h0
    obtain ⟨e2, e3, f2, f3⟩ := hhi h0
    have hs := hsc rfl
    subst h0 h1
    simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH,
      OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W, sext32]
    split_ifs <;> omega


/-! ## What the table says -/


/-- What a row `(op, flags, range_ab, range_cd)` of the table says about a multiplication. -/
def RowSpec (op flags rab rcd : ℕ) : Prop :=
  flags = flags % 2 + 4 * (flags / 4 % 2) + 8 * (flags / 8 % 2) + 16 * (flags / 16 % 2) +
      64 * (flags / 64 % 2) + 512 * (flags / 512 % 2) + 2048 * (flags / 2048 % 2) +
      4096 * (flags / 4096 % 2) ∧
    (op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH ∨ op = OP_MUL_W) ∧
    (flags % 2 = 1 ↔ op = OP_MUL_W) ∧
    (flags / 512 % 2 = 1 ↔ (op = OP_MULU ∨ op = OP_MUL ∨ op = OP_MUL_W)) ∧
    (flags / 16 % 2 = 1 → flags / 4 % 2 ≠ flags / 8 % 2) ∧
    (flags / 16 % 2 = 0 → flags / 4 % 2 ≠ flags / 8 % 2 → flags / 4096 % 2 = 1) ∧
    (flags % 2 = 1 → flags / 4 % 2 = 0 ∧ flags / 8 % 2 = 0 ∧ flags / 16 % 2 = 0) ∧
    (flags % 2 = 0 → flags / 64 % 2 = 0) ∧
    (op = OP_MULU ∨ op = OP_MULUH → flags / 4 % 2 = 0) ∧
    (op = OP_MULU ∨ op = OP_MULUH ∨ op = OP_MULSUH → flags / 8 % 2 = 0) ∧
    rab + 3 < 20 ∧ rcd + 3 < 20 ∧
    (op = OP_MULSUH ∨ op = OP_MUL ∨ op = OP_MULH → slotRange rab = 1 + flags / 4 % 2) ∧
    (op = OP_MUL ∨ op = OP_MULH → slotRange (rab + 2) = 1 + flags / 8 % 2) ∧
    (op = OP_MUL_W → slotRange (rcd + 1) = 1 + flags / 64 % 2)

/-- Whether a row says what `RowSpec` says can be decided. -/
instance (op flags rab rcd : ℕ) : Decidable (RowSpec op flags rab rcd) := by
  unfold RowSpec; infer_instance

/-- Every row of the table says what `RowSpec` says, checked row by row. -/
theorem rowSpec_of_mem {r : ℕ × ℕ × ℕ × ℕ} (h : r ∈ arithTableRows) :
    RowSpec r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  revert r
  decide



/-! ## The AIR -/

/-! Witness columns: `carry` (0–6), `a` (7–10), `b` (11–14), `c` (15–18), `d` (19–22), then the
flags, `op`, `bus_res1`, `range_ab` and `range_cd`. -/

def carry (j : ℕ) : Expr := .witness j 0
def a (k : ℕ) : Expr := .witness (7 + k) 0
def b (k : ℕ) : Expr := .witness (11 + k) 0
def c (k : ℕ) : Expr := .witness (15 + k) 0
def d (k : ℕ) : Expr := .witness (19 + k) 0
def na : Expr := .witness 23 0
def nb : Expr := .witness 24 0
def np : Expr := .witness 25 0
def sext : Expr := .witness 26 0
def m32 : Expr := .witness 27 0
def fab : Expr := .witness 28 0
def naFb : Expr := .witness 29 0
def nbFa : Expr := .witness 30 0
def mainMul : Expr := .witness 31 0
def signed : Expr := .witness 32 0
def resultIsZero : Expr := .witness 33 0
def op : Expr := .witness 34 0
def busRes1 : Expr := .witness 35 0
def rangeAB : Expr := .witness 36 0
def rangeCD : Expr := .witness 37 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `eq[k]` -/
def eq : ℕ → Expr
  | 0 => fab * a 0 * b 0 - c 0 + 2 * np * c 0
  | 1 => fab * a 1 * b 0 + fab * a 0 * b 1 - c 1 + 2 * np * c 1
  | 2 => fab * a 2 * b 0 + fab * a 1 * b 1 + fab * a 0 * b 2 + a 0 * nbFa * m32 +
      b 0 * naFb * m32 - c 2 + 2 * np * c 2
  | 3 => fab * a 3 * b 0 + fab * a 2 * b 1 + fab * a 1 * b 2 + fab * a 0 * b 3 +
      a 1 * nbFa * m32 + b 1 * naFb * m32 - c 3 + 2 * np * c 3
  | 4 => fab * a 3 * b 1 + fab * a 2 * b 2 + fab * a 1 * b 3 + na * nb * m32 +
      b 0 * naFb * (1 - m32) + a 0 * nbFa * (1 - m32) - np * m32 - d 0 + 2 * np * d 0
  | 5 => fab * a 3 * b 2 + fab * a 2 * b 3 + a 1 * nbFa * (1 - m32) + b 1 * naFb * (1 - m32) -
      d 1 + d 1 * 2 * np
  | 6 => fab * a 3 * b 3 + a 2 * nbFa * (1 - m32) + b 2 * naFb * (1 - m32) - d 2 + 2 * np * d 2
  | 7 => 65536 * na * nb * (1 - m32) + a 3 * nbFa * (1 - m32) + b 3 * naFb * (1 - m32) -
      65536 * np * (1 - m32) - d 3 + 2 * np * d 3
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

/-- `bus_a0`, `bus_a1`: the operand `a` in two 32-bit limbs. -/
def busA (k : ℕ) : Expr := a (2 * k) + a (2 * k + 1) * 65536
/-- `bus_b0`, `bus_b1` -/
def busB (k : ℕ) : Expr := b (2 * k) + b (2 * k + 1) * 65536
/-- `bus_res0`: the low limb of `c` if the result is the low part, of `d` if the high one. -/
def busRes0 : Expr := (1 - mainMul) * (d 0 + d 1 * 65536) + mainMul * (c 0 + c 1 * 65536)
/-- `bus_res1_64` -/
def busRes1_64 : Expr := (1 - mainMul) * (d 2 + d 3 * 65536) + mainMul * (c 2 + c 3 * 65536)

/-- The flags, packed as the table packs them. -/
def flags : Expr :=
  m32 + 4 * na + 8 * nb + 16 * np + 64 * sext + 512 * mainMul + 2048 * signed + 4096 * resultIsZero

/-- `assumes_padding_operation(op: OP_MULU, padding_size:)` -/
def padding : BusTerm := assumesPaddingOperation (.const OP_MULU) (paddingSize := .airval 0)

/-- `proves_operation(op:, a: [bus_a0, bus_a1], b: [bus_b0, bus_b1], c: [bus_res0, bus_res1])` -/
def proveOp : BusTerm := provesOperation op [busA 0, busA 1] [busB 0, busB 1] [busRes0, busRes1]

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
/-- The multiplications of ZisK's Arith. -/
def arithAir : Air where
  name := "Arith"
  N := 2 ^ 18
  witness := (List.range 7).map (s!"carry[{·}]") ++ (List.range 4).map (s!"a[{·}]") ++
    (List.range 4).map (s!"b[{·}]") ++ (List.range 4).map (s!"c[{·}]") ++
    (List.range 4).map (s!"d[{·}]") ++
    ["na", "nb", "np", "sext", "m32", "fab", "na_fb", "nb_fa", "main_mul", "signed",
      "result_is_zero", "op", "bus_res1", "range_ab", "range_cd"]
  airvals := ["padding_size"]
  constraints := [
    boolean resultIsZero, mainMul * (mainMul - 1), boolean signed,
    fab - (1 - 2 * na - 2 * nb + 4 * na * nb), naFb - na * (1 - 2 * nb), nbFa - nb * (1 - 2 * na),
    carried 0, carried 1, carried 2, carried 3, carried 4, carried 5, carried 6, carried 7,
    boolean m32, boolean na, boolean nb, boolean np, boolean sext,
    resultIsZero * (c 0 + c 1 + c 2 + c 3 + (d 0 + d 1 + d 2 + d 3)),
    busRes1 - (sext * 0xFFFFFFFF + (1 - m32) * busRes1_64),
    m32 * busA 1, m32 * busB 1]
  busTerms := [padding, proveOp] ++ carryChecks ++ [lookupTable] ++ chunkChecks

/-! ## Soundness -/

namespace Arith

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

/-- `bus_res0`: the low limb of `c`, or of `d`, as `main_mul` says. -/
theorem val_res0 [Fact (2 ^ 36 < p)] {mm c0 c1 d0 d1 : ZMod p} (hmm : mm = 0 ∨ mm = 1)
    (hc0 : c0.val < 2 ^ 16) (hc1 : c1.val < 2 ^ 16) (hd0 : d0.val < 2 ^ 16)
    (hd1 : d1.val < 2 ^ 16) :
    ((1 - mm) * (d0 + d1 * 65536) + mm * (c0 + c1 * 65536)).val =
      if mm.val = 1 then c0.val + 2 ^ 16 * c1.val else d0.val + 2 ^ 16 * d1.val := by
  rcases hmm with rfl | rfl
  · simp [val_limb16 hd0 hd1]
  · simp [ZMod.val_one, val_limb16 hc0 hc1]

/-- `bus_res1`: all ones or all zeros for a sign-extended 32-bit result, the high limb of `c` or of
`d` otherwise. -/
theorem val_res1 [Fact (2 ^ 36 < p)] {sext m32 mm c2 c3 d2 d3 : ZMod p} (hs : sext = 0 ∨ sext = 1)
    (hm32 : m32 = 0 ∨ m32 = 1) (hmm : mm = 0 ∨ mm = 1) (hsx : m32.val = 0 → sext.val = 0)
    (hc2 : c2.val < 2 ^ 16) (hc3 : c3.val < 2 ^ 16) (hd2 : d2.val < 2 ^ 16)
    (hd3 : d3.val < 2 ^ 16) :
    (sext * 4294967295 + (1 - m32) * ((1 - mm) * (d2 + d3 * 65536) + mm * (c2 + c3 * 65536))).val =
      sext.val * (2 ^ 32 - 1) +
        (1 - m32.val) * (if mm.val = 1 then c2.val + 2 ^ 16 * c3.val else d2.val + 2 ^ 16 * d3.val) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  rcases hm32 with rfl | rfl
  · obtain rfl : sext = 0 := by
      rcases hs with rfl | rfl
      · rfl
      · simp [ZMod.val_one] at hsx
    simpa using val_res0 hmm hc2 hc3 hd2 hd3
  · rcases hs with rfl | rfl
    · simp [ZMod.val_one]
    · simp only [one_mul, sub_self, zero_mul, add_zero, ZMod.val_one]
      rw [show (4294967295 : ZMod p) = ((4294967295 : ℕ) : ZMod p) by norm_num,
        val_natCast_of_lt (by omega)]
      norm_num

/-- Two 16-bit chunks make a 32-bit limb. -/
theorem limb_lt {x y : ℕ} (hx : x < 2 ^ 16) (hy : y < 2 ^ 16) : x + 2 ^ 16 * y < 4294967296 := by
  omega

/-- `bus_res1` is a 32-bit limb. -/
theorem res1_lt {s m x : ℕ} (hs : s ≤ 1) (hm : m ≤ 1) (hsx : m = 0 → s = 0) (hx : x < 2 ^ 32) :
    s * (2 ^ 32 - 1) + (1 - m) * x < 4294967296 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl <;> simp <;> omega

/-- A multiplication writes no public output and returns flag 0. -/
theorem mulOp_facts {o : ℕ} (h : o = OP_MULU ∨ o = OP_MULUH ∨ o = OP_MULSUH ∨ o = OP_MUL ∨
    o = OP_MULH ∨ o = OP_MUL_W) : o ≠ OP_PUBOUT ∧ ∀ x y, opFlag o x y = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [opFlag, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH,
      OP_MUL_W]

/-- The constraint on `eq[k]` is the cast of its integer form, on the values of the columns, once
`fab`, `na_fb` and `nb_fa` are what their constraints make them. -/
theorem carried_eval {inst : Instance (ZMod p)} {i : ℕ} (hi : i < arithAir.N) {κ : ℕ → ℤ}
    (hκ : ∀ j < 7, (κ j : ZMod p) = inst.witness j i)
    (hfab : inst.witness 28 i = 1 - 2 * inst.witness 23 i - 2 * inst.witness 24 i +
      4 * inst.witness 23 i * inst.witness 24 i)
    (hnafb : inst.witness 29 i = inst.witness 23 i * (1 - 2 * inst.witness 24 i))
    (hnbfa : inst.witness 30 i = inst.witness 24 i * (1 - 2 * inst.witness 23 i))
    (j : ℕ) (hj : j < 8) :
    ((mulCarried (inst.witness 23 i).val (inst.witness 24 i).val (inst.witness 25 i).val
      (inst.witness 27 i).val (fun j => ((inst.witness (7 + j) i).val : ℤ))
      (fun j => ((inst.witness (11 + j) i).val : ℤ)) (fun j => ((inst.witness (15 + j) i).val : ℤ))
      (fun j => ((inst.witness (19 + j) i).val : ℤ)) κ
      (fun j l => ((inst.witness (7 + j) i).val : ℤ) * ((inst.witness (11 + l) i).val : ℤ)) j : ℤ) :
        ZMod p) = (carried j).eval (arithAir.env inst) i := by
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  have k0 := hκ 0 (by norm_num); have k1 := hκ 1 (by norm_num); have k2 := hκ 2 (by norm_num)
  have k3 := hκ 3 (by norm_num); have k4 := hκ 4 (by norm_num); have k5 := hκ 5 (by norm_num)
  have k6 := hκ 6 (by norm_num)
  interval_cases j <;>
  · simp only [carried, Arith.eq, fab, naFb, nbFa, na, nb, np, m32, Arith.a, Arith.b, Arith.c,
      Arith.d, carry, Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_one, Expr.eval_ofNat,
      Expr.eval_witness, Air.env_witness, Air.env_N, r, hfab, hnafb, hnbfa, Nat.reduceAdd]
    simp only [mulCarried, mulEq, fabZ, naFbZ, nbFaZ]
    push_cast
    simp only [ZMod.natCast_zmod_val, k0, k1, k2, k3, k4, k5, k6] <;> ring

end Arith

variable [Fact p.Prime]

open Arith in
/-- On every row, the operation Arith proves is the one ZisK's emulator computes. -/
theorem arithAir_row [Fact (2 ^ 36 < p)] {channels : Channels (ZMod p)}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) {inst : Instance (ZMod p)}
    (hc : arithAir.ConstraintsHold inst)
    (hg : arithAir.Guarantees channels [ARITH_TABLE_ID, ARITH_RANGE_TABLE_ID] inst)
    {i : ℕ} (hi : i < arithAir.N) :
    (proveOp.eval (arithAir.env inst) i).Requirements (channels OPERATION_BUS_ID) inst.publics := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have r : rowAt arithAir.N i 0 = i := rowAt_zero hi
  -- the constraints of the row
  have holds (e : Expr) (he : e ∈ arithAir.constraints) : e.eval (arithAir.env inst) i = 0 :=
    hc e he i hi
  have bool (x : Expr) (hx : boolean x ∈ arithAir.constraints) :
      x.eval (arithAir.env inst) i = 0 ∨ x.eval (arithAir.env inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bRz := bool resultIsZero (by simp [arithAir])
  have bSigned := bool signed (by simp [arithAir])
  have bM32 := bool m32 (by simp [arithAir])
  have bNa := bool na (by simp [arithAir])
  have bNb := bool nb (by simp [arithAir])
  have bNp := bool np (by simp [arithAir])
  have bSext := bool sext (by simp [arithAir])
  have bMul : inst.witness 31 i = 0 ∨ inst.witness 31 i = 1 := by
    have e := holds (mainMul * (mainMul - 1)) (by simp [arithAir])
    simp only [Expr.eval_mul, Expr.eval_sub, Expr.eval_one, mainMul, Expr.eval_witness, Air.env_witness,
      Air.env_N, r] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h)
  simp only [resultIsZero, signed, m32, na, nb, np, sext, Expr.eval_witness, Air.env_witness,
    Air.env_N, r] at bRz bSigned bM32 bNa bNb bNp bSext
  have hfab := holds _ (show fab - (1 - 2 * na - 2 * nb + 4 * na * nb) ∈ arithAir.constraints by
    simp [arithAir])
  have hnafb := holds _ (show naFb - na * (1 - 2 * nb) ∈ arithAir.constraints by simp [arithAir])
  have hnbfa := holds _ (show nbFa - nb * (1 - 2 * na) ∈ arithAir.constraints by simp [arithAir])
  have hzero := holds _ (show resultIsZero * (c 0 + c 1 + c 2 + c 3 + (d 0 + d 1 + d 2 + d 3)) ∈
    arithAir.constraints by simp [arithAir])
  have hres1 := holds _ (show busRes1 - (sext * 0xFFFFFFFF + (1 - m32) * busRes1_64) ∈
    arithAir.constraints by simp [arithAir])
  have hhiA := holds _ (show m32 * busA 1 ∈ arithAir.constraints by simp [arithAir])
  have hhiB := holds _ (show m32 * busB 1 ∈ arithAir.constraints by simp [arithAir])
  have hcar (j : ℕ) (hj : j < 8) := holds (carried j) (by interval_cases j <;> simp [arithAir])
  simp [fab, naFb, nbFa, na, nb, sext, m32, resultIsZero, busRes1, busRes1_64, mainMul,
    Arith.c, Arith.d, r, sub_eq_zero] at hfab hnafb hnbfa hzero hres1
  simp [m32, busA, busB, Arith.a, Arith.b, r] at hhiA hhiB
  -- the guarantees of the row: its lookup is a row of the table, and its range checks hold
  have gt := arithTableLookup_guarantees h_table (Air.guarantees_of_rowTerm hg (t := lookupTable)
    (List.mem_filter.2 ⟨by simp [arithAir], by simp [lookupTable]⟩) (by simp [lookupTable]) hi)
  have rg (rid v : Expr) (ht : arithRangeCheck rid v ∈ arithAir.busTerms) :=
    arithRangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg (t := arithRangeCheck rid v)
      (List.mem_filter.2 ⟨ht, by simp⟩) (by simp) hi)
  have r16 (v : Expr) (ht : arithRangeCheck (.const ARITH_RANGE_16_BITS) v ∈ arithAir.busTerms) :
      (v.eval (arithAir.env inst) i).val < 2 ^ 16 :=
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
  have vNp := val_bool bNp; have vSext := val_bool bSext; have vMul := val_bool bMul
  have vSigned := val_bool bSigned; have vRz := val_bool bRz
  have hF : (flags.eval (arithAir.env inst) i).val = (inst.witness 27 i).val +
      4 * (inst.witness 23 i).val + 8 * (inst.witness 24 i).val + 16 * (inst.witness 25 i).val +
      64 * (inst.witness 26 i).val + 512 * (inst.witness 31 i).val + 2048 * (inst.witness 32 i).val +
      4096 * (inst.witness 33 i).val := by
    have e : flags.eval (arithAir.env inst) i = (((inst.witness 27 i).val +
        4 * (inst.witness 23 i).val + 8 * (inst.witness 24 i).val + 16 * (inst.witness 25 i).val +
        64 * (inst.witness 26 i).val + 512 * (inst.witness 31 i).val +
        2048 * (inst.witness 32 i).val + 4096 * (inst.witness 33 i).val : ℕ) : ZMod p) := by
      simp [flags, m32, na, nb, np, sext, mainMul, signed, resultIsZero, r]
    rw [e, val_natCast_of_lt (by omega)]
  -- the row of the table it looks up: what it says about the operation and the flags
  simp only [Arith.op, rangeAB, rangeCD, Expr.eval_witness, Air.env_witness, Air.env_N, r] at gt
  have spec := rowSpec_of_mem gt
  simp only [RowSpec] at spec
  obtain ⟨sF, sOp, sM32, sMul, sNeg, sZero, sW, sSx, sUa, sUb, sAB, sCD, sSa, sSb, sSc⟩ := spec
  generalize (flags.eval (arithAir.env inst) i).val = F at *
  have dM32 : F % 2 = (inst.witness 27 i).val := by omega
  have dNa : F / 4 % 2 = (inst.witness 23 i).val := by omega
  have dNb : F / 8 % 2 = (inst.witness 24 i).val := by omega
  have dNp : F / 16 % 2 = (inst.witness 25 i).val := by omega
  have dSext : F / 64 % 2 = (inst.witness 26 i).val := by omega
  have dMul : F / 512 % 2 = (inst.witness 31 i).val := by omega
  have dRz : F / 4096 % 2 = (inst.witness 33 i).val := by omega
  -- so the table, on the flags
  have tM32 : (inst.witness 27 i).val = 1 ↔ (inst.witness 34 i).val = OP_MUL_W := by
    rw [← dM32]; exact sM32
  have tMul : (inst.witness 31 i).val = 1 ↔ ((inst.witness 34 i).val = OP_MULU ∨
      (inst.witness 34 i).val = OP_MUL ∨ (inst.witness 34 i).val = OP_MUL_W) := by
    rw [← dMul]; exact sMul
  have tNeg : (inst.witness 25 i).val = 1 → (inst.witness 23 i).val ≠ (inst.witness 24 i).val := by
    rw [← dNp, ← dNa, ← dNb]; exact sNeg
  have tZero : (inst.witness 25 i).val = 0 → (inst.witness 23 i).val ≠ (inst.witness 24 i).val →
      (inst.witness 33 i).val = 1 := by
    rw [← dNp, ← dNa, ← dNb, ← dRz]; exact sZero
  have tW : (inst.witness 27 i).val = 1 → (inst.witness 23 i).val = 0 ∧
      (inst.witness 24 i).val = 0 ∧ (inst.witness 25 i).val = 0 := by
    rw [← dM32, ← dNa, ← dNb, ← dNp]; exact sW
  have tSx : (inst.witness 27 i).val = 0 → (inst.witness 26 i).val = 0 := by
    rw [← dM32, ← dSext]; exact sSx
  have tUa : (inst.witness 34 i).val = OP_MULU ∨ (inst.witness 34 i).val = OP_MULUH →
      (inst.witness 23 i).val = 0 := by
    rw [← dNa]; exact sUa
  have tUb : (inst.witness 34 i).val = OP_MULU ∨ (inst.witness 34 i).val = OP_MULUH ∨
      (inst.witness 34 i).val = OP_MULSUH → (inst.witness 24 i).val = 0 := by
    rw [← dNb]; exact sUb
  have tSa : (inst.witness 34 i).val = OP_MULSUH ∨ (inst.witness 34 i).val = OP_MUL ∨
      (inst.witness 34 i).val = OP_MULH →
      slotRange (inst.witness 36 i).val = 1 + (inst.witness 23 i).val := by
    rw [← dNa]; exact sSa
  have tSb : (inst.witness 34 i).val = OP_MUL ∨ (inst.witness 34 i).val = OP_MULH →
      slotRange ((inst.witness 36 i).val + 2) = 1 + (inst.witness 24 i).val := by
    rw [← dNb]; exact sSb
  have tSc : (inst.witness 34 i).val = OP_MUL_W →
      slotRange ((inst.witness 37 i).val + 1) = 1 + (inst.witness 26 i).val := by
    rw [← dSext]; exact sSc
  -- the ranges of the chunks: at the slots of the table, or 16-bit
  have slot (rid v : Expr) (s : ℕ) (hs : s < 20) (ht : arithRangeCheck rid v ∈ arithAir.busTerms)
      (hrid : rid.eval (arithAir.env inst) i = (s : ZMod p)) :
      InArithRange (slotRange s) (v.eval (arithAir.env inst) i).val :=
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
  -- the chunk equations, on integers
  -- the chunk equations, on integers
  have hint := mul_identity hp (na := ((inst.witness 23 i).val : ℤ))
    (nb := ((inst.witness 24 i).val : ℤ)) (np := ((inst.witness 25 i).val : ℤ))
    (m32 := ((inst.witness 27 i).val : ℤ))
    (a := fun j => ((inst.witness (7 + j) i).val : ℤ))
    (b := fun j => ((inst.witness (11 + j) i).val : ℤ))
    (c := fun j => ((inst.witness (15 + j) i).val : ℤ))
    (d := fun j => ((inst.witness (19 + j) i).val : ℤ)) (k := κ)
    (P := fun j l => ((inst.witness (7 + j) i).val : ℤ) * ((inst.witness (11 + l) i).val : ℤ))
    (int_bool vNa) (int_bool vNb) (int_bool vNp) (int_bool vM32)
    (fun h => by
      obtain ⟨h1, h2, h3⟩ := tW (by exact_mod_cast h)
      simp [h1, h2, h3])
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
  rw [e4, e4, e4, e4] at hint
  -- what the product is
  have key := mul_result (op := (inst.witness 34 i).val) (rz := (inst.witness 33 i).val)
    vM32 vNa vNb vNp vSext vMul
    (fun j hj => by interval_cases j; exacts [ia0, ha1, ia2, ha3])
    (fun j hj => by interval_cases j; exacts [ib0, hb1, ib2, hb3])
    (fun j hj => by interval_cases j; exacts [ic0, hc1, ic2, hc3])
    (fun j hj => by interval_cases j; exacts [id0, hd1, id2, hd3])
    hint sOp tM32 tMul tNeg tZero tW tSx tUa tUb
    (fun hop => sign_of_slot vNa (tSa hop) ia3) (fun hop => sign_of_slot vNb (tSb hop) ib3)
    (fun hop => sign_of_slot vSext (tSc hop) ic1)
    (fun h => by
      have h1 : inst.witness 33 i = 1 := by rw [eq_val (inst.witness 33 i), h]; simp
      obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := zero_of_sum8 ic0 hc1 ic2 hc3 id0 hd1 id2 hd3
        (hzero.resolve_left (by rw [h1]; exact one_ne_zero))
      simp [chunksN, z0, z1, z2, z3, z4, z5, z6, z7])
    (fun h => by
      have h1 : inst.witness 27 i = 1 := by rw [eq_val (inst.witness 27 i), h]; simp
      obtain ⟨z0, z1⟩ := zero_of_limb16 ia2 ha3 (hhiA.resolve_left (by rw [h1]; exact one_ne_zero))
      obtain ⟨z2, z3⟩ := zero_of_limb16 ib2 hb3 (hhiB.resolve_left (by rw [h1]; exact one_ne_zero))
      exact ⟨z0, z1, z2, z3⟩)
  -- the result on the bus
  have r0 := val_res0 bMul ic0 hc1 id0 hd1
  have r1 := val_res1 bSext bM32 bMul tSx ic2 hc3 id2 hd3
  rw [← hres1] at r1
  -- the operation it proves
  show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
  rw [h_op]
  intro _ _ _
  simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, proveOp, busA, busB, busRes0,
    Arith.op, Arith.a, Arith.b, Arith.c, Arith.d, mainMul, busRes1, r]
  intro _ _ _ _
  obtain ⟨hpub, hflag⟩ := mulOp_facts sOp
  have cA : chunksN (fun j => (inst.witness (7 + j) i).val) =
      (inst.witness 7 i).val + 2 ^ 16 * (inst.witness 8 i).val +
        2 ^ 32 * ((inst.witness 9 i).val + 2 ^ 16 * (inst.witness 10 i).val) := by
    simp [chunksN]; ring
  have cB : chunksN (fun j => (inst.witness (11 + j) i).val) =
      (inst.witness 11 i).val + 2 ^ 16 * (inst.witness 12 i).val +
        2 ^ 32 * ((inst.witness 13 i).val + 2 ^ 16 * (inst.witness 14 i).val) := by
    simp [chunksN]; ring
  simp only [Nat.reduceAdd] at key
  rw [r0]
  refine ⟨by split_ifs; exacts [limb_lt ic0 hc1, limb_lt id0 hd1], ?_, ?_⟩
  · rw [r1]
    exact res1_lt vSext vM32 tSx (by split_ifs; exacts [limb_lt ic2 hc3, limb_lt id2 hd3])
  · intro _
    refine ⟨?_, by rw [hflag]; simp, opPublic_of_ne hpub⟩
    simp only [limbs]
    rw [r0, r1, val_limb16 ia0 ha1, val_limb16 ia2 ha3, val_limb16 ib0 hb1, val_limb16 ib2 hb3,
      ← cA, ← cB, ← key]

open Arith in
/-- Arith is sound in every system that gives the operation bus, the arithmetic table and the
arithmetic range table their meanings: every multiplication it proves is the one ZisK's emulator
computes. Its lookups are pulls, and its padding is `0 * 0 = 0`. -/
theorem arithAir_soundness [Fact (2 ^ 36 < p)] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) :
    arithAir.Soundness channels [ARITH_TABLE_ID, ARITH_RANGE_TABLE_ID] fun _ => True := by
  have hp := (Fact.out : 2 ^ 36 < p)
  apply Air.soundness_of_rows
  · intro inst hc hg i hi x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    simp only [Air.rowTerms, List.mem_filter, decide_eq_true_eq] at ht
    obtain ⟨ht, hs⟩ := ht
    simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append,
      carryChecks, chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or, or_assoc] at ht
    rcases ht with rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [padding] at hs
    · exact arithAir_row h_op h_table h_range hc hg hi
    all_goals first
      | exact arithRangeCheck_requirements h_range _ _ _ _
      | exact arithTableLookup_requirements h_table _ _ _ _ _ _
  · -- the padding: it pulls `padding_size` copies of `0 * 0 = 0`, which is true
    intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, arithAir, padding, proveOp, carryChecks,
      chunkChecks, lookupTable] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    exact (opSpec_iff (by omega) (by simp [modelledOps])).2
      ⟨by simp [opResult, mulResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT, OP_MULU],
        by simp [opFlag, OP_MULU, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN], opPublic_of_ne (by simp [OP_MULU, OP_PUBOUT])⟩
  · intros
    trivial

open Arith in
/-- Arith relies on the arithmetic table and its range table, and adds requirements to the
operation bus only: its lookups and range checks are pulls. -/
def arithFormal [Fact (2 ^ 36 < p)] (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw)
    (h_range : channels ARITH_RANGE_TABLE_ID = arithRange.toRaw) :
    FormalAir (ZMod p) channels where
  air := arithAir
  guaranteeBuses := [ARITH_TABLE_ID, ARITH_RANGE_TABLE_ID]
  soundness := arithAir_soundness channels h_op h_table h_range
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ inst _ i _
    simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append,
      carryChecks, chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or, or_assoc] at ht
    rcases ht with rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [padding] at hQ
    · simp [proveOp] at hQ
    all_goals first
      | exact arithRangeCheck_requirements h_range _ _ _ _
      | exact arithTableLookup_requirements h_table _ _ _ _ _ _)

end Zisk
