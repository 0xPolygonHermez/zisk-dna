import Mathlib.Tactic.IntervalCases
import PilLean.Utils.ByteRuns
import Zisk.OperationChannel
import Zisk.Airs.Binary.BinaryTable

/-!
# What Binary's bytes compute

Binary checks an operation byte by byte against the binary table, from the low byte up, each byte
passing its carry to the next. Here is what such a run computes, on any number of bytes `m + 1`:
eight for the 64-bit operations, four for their 32-bit variants. The lowest byte sits at position
`2` for the operations that use the first byte, the highest at position `1`, and the others at `0`
(`posAt`); a run of bytes is given by what the table's rows say of each (`RunByte`).

`binary_run` is the result: the result bytes plus the last carry are the operation on the numbers
the operand bytes stand for (`aluResult`), the last carry is its flag, and on the 32-bit variants
the last `c_is_signed` is the sign of the result. Each family of operations has its own lemma,
built on the runs of `PilLean.Utils.ByteRuns`.
-/

namespace Zisk

open PilLean.Utils

/-- The position indicator of byte `k` of a run on bytes `0..m`, for an operation that uses the
first byte (`u = 1`) or not: `1` on the highest byte, `2u` on the lowest, `0` in between. -/
def posAt (u m k : ℕ) : ℕ := if k = m then 1 else if k = 0 then 2 * u else 0

/-- Byte `k` of a run of `op` on bytes `0..m`: the operand bytes are bytes, and for some
`result_is_a` the row allows, the result byte, the carry out, the run's `result_is_a = r` and the
byte's `c_is_signed` are what the table's row gives at the byte's position, on the carry in. -/
def RunByte (op m : ℕ) (a b c carry cs : ℕ → ℕ) (r k : ℕ) : Prop :=
  a k < 256 ∧ b k < 256 ∧
    ∃ r' ≤ maxR op (posAt (usesFirstByte op) m k) (cinAt carry 0 k),
      c k = (rowOut op (posAt (usesFirstByte op) m k) (a k) (b k) (cinAt carry 0 k) r').c ∧
      carry k = (rowOut op (posAt (usesFirstByte op) m k) (a k) (b k) (cinAt carry 0 k) r').cout ∧
      r = (rowOut op (posAt (usesFirstByte op) m k) (a k) (b k) (cinAt carry 0 k) r').resultIsA ∧
      cs k = (rowOut op (posAt (usesFirstByte op) m k) (a k) (b k) (cinAt carry 0 k) r').cIsSigned

/-- Bytes that are all 0 stand for 0. -/
theorem bytesN_zero {c : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, c k = 0) → bytesN c n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [bytesN, bytesN_zero fun k hk => h k (by omega), h n (by omega)]; simp

/-- The less-than chain from carry 0 says whether the first number is less than the second. -/
theorem lt_run0 {a b carry : ℕ → ℕ} {n : ℕ}
    (h : ∀ k < n, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry 0 k)) :
    cinAt carry 0 n = if bytesN a n < bytesN b n then 1 else 0 := by
  rw [lt_run (by norm_num) h]
  congr 1
  exact propext (by omega)

/-- The bytes of a run, and its carry into the highest byte, from the lower bytes. -/
theorem cinAt_top {carry : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m) : cinAt carry 0 m = carry (m - 1) := by
  unfold cinAt; simp only [show m ≠ 0 by omega, ite_false]

/-! ## Comparisons -/

/-- The comparisons that chain `a < b` or `a > b` and decide on the highest byte: `LTU`, `LT`,
`GT`, `EQ`, `LEU`, `LE`. Their result bytes are 0, and the last carry is the comparison of the
numbers. -/
theorem run_cmp {op m : ℕ} (hop : op = OP_LTU ∨ op = OP_LT ∨ op = OP_GT ∨ op = OP_EQ ∨
      op = OP_LEU ∨ op = OP_LE)
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) :
    bytesN c (m + 1) = 0 ∧ cs m = 0 ∧
      carry m = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have hA := bytesN_lt (x := a) (n := m) fun k hk => (h k hk.le).1
  have hB := bytesN_lt (x := b) (n := m) fun k hk => (h k hk.le).2.1
  have ham := (h m le_rfl).1
  have hbm := (h m le_rfl).2.1
  -- the result bytes are 0
  have hC : bytesN c (m + 1) = 0 := bytesN_zero fun k hk => by
    obtain ⟨-, -, r', -, e, -, -, -⟩ := h k (by omega)
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [rowOut, isMinMax, opcodes] using e
  refine ⟨hC, ?_⟩
  obtain ⟨-, -, r', -, -, e, -, ecs⟩ := h m le_rfl
  simp only [posAt, ite_true] at e ecs
  -- the step of byte `k < m`, which is not the highest
  have step (k : ℕ) (hk : k < m) := h k hk.le
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `LTU`: the less-than chain, and the highest byte
    have mid : ∀ k < m, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨ha, hb, by simpa [rowOut, isMinMax, opcodes] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    rw [lt_run0 mid, lt_top hA hB] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · -- `LT`: the less-than chain, and the highest byte signed
    have mid : ∀ k < m, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨ha, hb, by simpa [rowOut, isMinMax, opcodes, posAt, hk.ne, usesFirstByte] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    rw [lt_run0 mid, ltSigned_top ham hbm hA hB] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · -- `GT`: signed less-than with the operands swapped
    have mid : ∀ k < m, b k < 256 ∧ a k < 256 ∧ carry k = ltStep (b k) (a k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨hb, ha, by simpa [rowOut, isMinMax, opcodes, posAt, hk.ne, usesFirstByte] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    rw [lt_run0 mid, ltSigned_top hbm ham hB hA] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · -- `EQ`: the not-equal chain, turned around on the highest byte
    have mid : ∀ k < m, a k < 256 ∧ b k < 256 ∧ carry k = neStep (a k) (b k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨ha, hb, by simpa [rowOut, isMinMax, opcodes, posAt, hk.ne, usesFirstByte] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    rw [ne_run mid, eq_top hA hB] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · -- `LEU`: the greater-than chain, turned around on the highest byte
    have mid : ∀ k < m, b k < 256 ∧ a k < 256 ∧ carry k = ltStep (b k) (a k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨hb, ha, by simpa [rowOut, isMinMax, opcodes, posAt, hk.ne, usesFirstByte] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    rw [lt_run0 mid, le_top hA hB] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · -- `LE`: the same, signed on the highest byte
    have mid : ∀ k < m, b k < 256 ∧ a k < 256 ∧ carry k = ltStep (b k) (a k) (cinAt carry 0 k) :=
      fun k hk => by
        obtain ⟨ha, hb, r', -, -, e, -, -⟩ := step k hk
        exact ⟨hb, ha, by simpa [rowOut, isMinMax, opcodes, posAt, hk.ne, usesFirstByte] using e⟩
    simp [rowOut, isMinMax, opcodes] at e ecs
    have key := leSigned_top ham hbm hA hB
    simp only [ne_eq, ite_not] at key
    rw [lt_run0 mid, key] at e
    refine ⟨ecs, ?_⟩
    rw [e]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl

/-! ## Comparisons of absolute values -/

/-- The bytes `255 - b` and `b` add up to all ones. -/
theorem bytesN_compl {b : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, b k < 256) →
    bytesN (fun k => 255 - b k) n + bytesN b n + 1 = 256 ^ n
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    have ih := bytesN_compl (n := n) fun k hk => h k (by omega)
    have hb := h n (by omega)
    have e : 256 ^ n * (255 - b n) + 256 ^ n * b n = 255 * 256 ^ n := by
      rw [← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    simp only [bytesN, pow_succ]
    omega

/-- The first byte of `LT_ABS_PN` compares `a` with `~b + 1`: as the chain from carry 1 against
`~b`. -/
theorem ltStep_not_succ {a b : ℕ} : ltStep a (255 - b + 1) 0 = ltStep a (255 - b) 1 := by
  unfold ltStep; split_ifs <;> omega

/-- `LT_ABS_NP`, `|a| < b` for a negative `a`: the negation of `a` and the comparison chained over
all the bytes, from the first byte's carry 2. The last carry is 0 or 1, so the negation does not
carry out: `a ≠ 0`. -/
theorem run_np {m : ℕ} (hm : 1 ≤ m) {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ m, RunByte OP_LT_ABS_NP m a b c carry cs r k) (hcout : carry m ≤ 1) :
    bytesN c (m + 1) = 0 ∧ cs m = 0 ∧
      carry m = aluResult (8 * (m + 1)) OP_LT_ABS_NP (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have hC : bytesN c (m + 1) = 0 := bytesN_zero fun k hk => by
    obtain ⟨-, -, r', -, e, -, -, -⟩ := h k (by omega)
    simpa [rowOut, isMinMax, opcodes] using e
  refine ⟨hC, by obtain ⟨-, -, r', -, -, -, -, e⟩ := h m le_rfl; simpa [rowOut, isMinMax, opcodes]
    using e, ?_⟩
  -- every byte is a step of the chain, the first one from carry 2
  have run : ∀ k < m + 1, a k < 256 ∧ b k < 256 ∧
      carry k = npStep (a k) (b k) (cinAt carry 2 k) := by
    intro k hk
    obtain ⟨ha, hb, r', -, -, e, -, -⟩ := h k (by omega)
    refine ⟨ha, hb, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [rowOut, isMinMax, opcodes, posAt, usesFirstByte, show (0 : ℕ) ≠ m by omega] using e
    · have : cinAt carry 0 k = cinAt carry 2 k := by unfold cinAt; simp [show k ≠ 0 by omega]
      rw [← this]
      have hpos : posAt 1 m k ≠ 2 := by unfold posAt; split_ifs <;> omega
      simpa [rowOut, isMinMax, opcodes, usesFirstByte, hpos] using e
  have e := np_run run
  rw [cinAt_succ] at e
  unfold npState at e
  have hA := bytesN_lt (x := a) (n := m + 1) fun k hk => (run k hk).1
  have hA0 : bytesN a (m + 1) ≠ 0 := by
    intro h0; rw [h0] at e; simp at e; omega
  have hmod : (256 ^ (m + 1) - bytesN a (m + 1)) % 256 ^ (m + 1) = 256 ^ (m + 1) - bytesN a (m + 1) :=
    Nat.mod_eq_of_lt (by omega)
  simp only [hA0, ite_false, hmod, Nat.mul_zero, Nat.add_zero] at e
  rw [e]
  simp only [aluResult, opcodes, Nat.reduceEqDiff, ite_true, ite_false, ← pow256]

/-- `LT_ABS_PN`, `a < |b|` for a negative `b`: the less-than chain against `~b`, from carry 1. -/
theorem run_pn {m : ℕ} (hm : 1 ≤ m) {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ m, RunByte OP_LT_ABS_PN m a b c carry cs r k) :
    bytesN c (m + 1) = 0 ∧ cs m = 0 ∧
      carry m = aluResult (8 * (m + 1)) OP_LT_ABS_PN (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have hC : bytesN c (m + 1) = 0 := bytesN_zero fun k hk => by
    obtain ⟨-, -, r', -, e, -, -, -⟩ := h k (by omega)
    simpa [rowOut, isMinMax, opcodes] using e
  refine ⟨hC, by obtain ⟨-, -, r', -, -, -, -, e⟩ := h m le_rfl; simpa [rowOut, isMinMax, opcodes]
    using e, ?_⟩
  -- every byte is a less-than step against `~b`, the first one from carry 1
  have run : ∀ k < m + 1, a k < 256 ∧ 255 - b k < 256 ∧
      carry k = ltStep (a k) (255 - b k) (cinAt carry 1 k) := by
    intro k hk
    obtain ⟨ha, hb, r', -, -, e, -, -⟩ := h k (by omega)
    refine ⟨ha, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [cinAt_zero, ← ltStep_not_succ]
      simpa [rowOut, isMinMax, opcodes, posAt, usesFirstByte, show (0 : ℕ) ≠ m by omega] using e
    · have : cinAt carry 0 k = cinAt carry 1 k := by unfold cinAt; simp [show k ≠ 0 by omega]
      rw [← this]
      have hpos : posAt 1 m k ≠ 2 := by unfold posAt; split_ifs <;> omega
      simpa [rowOut, isMinMax, opcodes, usesFirstByte, hpos] using e
  have e := lt_run (by norm_num) run
  rw [cinAt_succ] at e
  have hcompl := bytesN_compl (b := b) (n := m + 1) fun k hk => (h k (by omega)).2.1
  rw [e]
  simp only [aluResult, opcodes, Nat.reduceEqDiff, ite_true, ite_false, ← pow256]
  congr 1
  exact propext (by omega)

/-! ## Additions and subtractions -/

/-- `ADD` (`s = 0`) and `SHsADD`: the chain of `(a << s) + b` over the lower bytes, and the highest
byte, which drops the carry. On `ADD`, the last `c_is_signed` is the sign of the result. -/
theorem run_add {op s m : ℕ} (hop : (op = OP_ADD ∧ s = 0) ∨ (op = OP_SH1ADD ∧ s = 1) ∨
      (op = OP_SH2ADD ∧ s = 2) ∨ (op = OP_SH3ADD ∧ s = 3))
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) :
    carry m = 0 ∧ bytesN c (m + 1) = (bytesN a (m + 1) * 2 ^ s + bytesN b (m + 1)) % 256 ^ (m + 1) ∧
      cs m = if op = OP_ADD then signBit (c m) else 0 := by
  have hs : s ≤ 3 := by rcases hop with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  -- the bytes are `shAddOut s`
  have hrow : ∀ pos a b cin r', rowOut op pos a b cin r' = shAddOut s (op = OP_ADD) pos a b cin := by
    intro pos a b cin r'
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [rowOut, isMinMax, opcodes]
  have mid : ∀ k < m, a k < 256 ∧
      c k = (a k * 2 ^ s % 256 + b k + cinAt carry 0 k) % 256 ∧
      carry k = (a k * 2 ^ s % 256 + b k + cinAt carry 0 k) / 256 + a k / 2 ^ (8 - s) := by
    intro k hk
    obtain ⟨ha, -, r', -, ec, e, -, -⟩ := h k hk.le
    have hpos : posAt (usesFirstByte op) m k ≠ 1 := by unfold posAt; split_ifs <;> omega
    rw [hrow] at ec e
    simp only [shAddOut, hpos, ite_false] at ec e
    exact ⟨ha, ec, e⟩
  obtain ⟨ham, hbm, r', -, ec, e, -, ecs⟩ := h m le_rfl
  rw [hrow] at ec e ecs
  simp only [shAddOut, posAt, ite_true] at ec e ecs
  have hlow := shadd_run (by omega) mid
  have hcl := bytesN_lt (x := c) (n := m) fun k hk => by rw [(mid k hk).2.1]; exact Nat.mod_lt _ (by norm_num)
  refine ⟨e, shadd_top (by omega) hlow hcl ec, ?_⟩
  rw [ecs, ec]
  by_cases hadd : op = OP_ADD <;> simp [hadd]

/-- `SUB`: the borrow chain over the lower bytes, and the highest byte, which drops the borrow
and gives the sign of the result. -/
theorem run_sub {m : ℕ} {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ m, RunByte OP_SUB m a b c carry cs r k) :
    carry m = 0 ∧
      bytesN c (m + 1) = (bytesN a (m + 1) + 256 ^ (m + 1) - bytesN b (m + 1)) % 256 ^ (m + 1) ∧
      cs m = signBit (c m) := by
  have mid : ∀ k < m, a k < 256 ∧ b k < 256 ∧
      c k = 256 * borrow (a k) (b k) (cinAt carry 0 k) + a k - (cinAt carry 0 k + b k) ∧
      carry k = borrow (a k) (b k) (cinAt carry 0 k) := by
    intro k hk
    obtain ⟨ha, hb, r', -, ec, e, -, -⟩ := h k hk.le
    have hpos : posAt 0 m k ≠ 1 := by unfold posAt; split_ifs <;> omega
    simp [rowOut, isMinMax, opcodes, usesFirstByte, subOut, hpos] at ec e
    exact ⟨ha, hb, ec, e⟩
  obtain ⟨ham, hbm, r', -, ec, e, -, ecs⟩ := h m le_rfl
  simp [rowOut, isMinMax, opcodes, subOut, posAt] at ec e ecs
  obtain ⟨hcin, hlow⟩ := sub_run mid
  have hcl := bytesN_lt (x := c) (n := m) fun k hk => by
    rw [(mid k hk).2.2.1]; unfold borrow
    have : cinAt carry 0 k ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [show k = (k - 1) + 1 by omega, cinAt_succ, (mid (k - 1) (by omega)).2.2.2]
        unfold borrow; split_ifs <;> omega
    have := (mid k hk).1
    have := (mid k hk).2.1
    split_ifs <;> omega
  have hbl := bytesN_lt (x := b) (n := m + 1) fun k hk => (h k (by omega)).2.1
  refine ⟨e, sub_top hcin hlow hcl ham hbm hbl ec, by rw [ecs, ec]⟩

/-! ## Bytewise operations -/

/-- The same bytes stand for the same number. -/
theorem bytesN_congr {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, x k = y k) → bytesN x n = bytesN y n
  | 0, _ => rfl
  | n + 1, h => by rw [bytesN, bytesN, bytesN_congr fun k hk => h k (by omega), h n (by omega)]

/-- The result byte of a bytewise operation. -/
def bitByte (op a b : ℕ) : ℕ :=
  if op = OP_AND then a &&& b
  else if op = OP_OR then a ||| b
  else if op = OP_XOR then a ^^^ b
  else if op = OP_ANDN then a &&& (b ^^^ 255)
  else if op = OP_ORN then a ||| (b ^^^ 255)
  else if op = OP_XNOR then (a ^^^ b) ^^^ 255
  else revByte b

/-- The bytewise operations: `AND`, `OR`, `XOR`, `ANDN`, `ORN`, `XNOR` and `BREV8`. No carry, and
the result bytes are the operation on the numbers. -/
theorem run_bit {op m : ℕ} (hop : op = OP_AND ∨ op = OP_OR ∨ op = OP_XOR ∨ op = OP_ANDN ∨
      op = OP_ORN ∨ op = OP_XNOR ∨ op = OP_BREV8)
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) :
    carry m = 0 ∧ cs m = 0 ∧
      bytesN c (m + 1) = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have ha : ∀ k < m + 1, a k < 256 := fun k hk => (h k (by omega)).1
  have hb : ∀ k < m + 1, b k < 256 := fun k hk => (h k (by omega)).2.1
  have hb' : ∀ k < m + 1, b k ^^^ 255 < 256 := fun k hk =>
    Nat.xor_lt_two_pow (n := 8) (hb k hk) (by norm_num)
  have hW : (2 : ℕ) ^ (8 * (m + 1)) - 1 = 256 ^ (m + 1) - 1 := by rw [pow256]
  -- every row is the bytewise result, with no carry and no sign
  have hrow : ∀ pos a b cin r', rowOut op pos a b cin r' = ⟨bitByte op a b, 0, 0, 0⟩ := by
    intro pos a b cin r'
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rowOut, isMinMax, opcodes, bitByte]
  have byte : ∀ k < m + 1, c k = bitByte op (a k) (b k) := fun k hk => by
    obtain ⟨-, -, r', -, ec, -, -, -⟩ := h k (by omega)
    rw [ec, hrow]
  obtain ⟨-, -, r', -, -, e, -, ecs⟩ := h m le_rfl
  rw [hrow] at e ecs
  refine ⟨e, ecs, ?_⟩
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `AND`
    rw [bitwise_run (· &&& ·) (by simp) and_split256 fun k hk =>
      ⟨ha k hk, hb k hk, by simpa [bitByte, opcodes] using byte k hk⟩]
    simp [aluResult, opcodes]
  · -- `OR`
    rw [bitwise_run (· ||| ·) (by simp) or_split256 fun k hk =>
      ⟨ha k hk, hb k hk, by simpa [bitByte, opcodes] using byte k hk⟩]
    simp [aluResult, opcodes]
  · -- `XOR`
    rw [bitwise_run (· ^^^ ·) (by simp) xor_split256 fun k hk =>
      ⟨ha k hk, hb k hk, by simpa [bitByte, opcodes] using byte k hk⟩]
    simp [aluResult, opcodes]
  · -- `ANDN`: and with the complement of `b`
    rw [bitwise_run (b := fun k => b k ^^^ 255) (· &&& ·) (by simp) and_split256 fun k hk =>
      ⟨ha k hk, hb' k hk, by simpa [bitByte, opcodes] using byte k hk⟩, bytesN_not hb]
    simp [aluResult, opcodes, hW]
  · -- `ORN`: or with the complement of `b`
    rw [bitwise_run (b := fun k => b k ^^^ 255) (· ||| ·) (by simp) or_split256 fun k hk =>
      ⟨ha k hk, hb' k hk, by simpa [bitByte, opcodes] using byte k hk⟩, bytesN_not hb]
    simp [aluResult, opcodes, hW]
  · -- `XNOR`: the complement of the xor
    have hx : ∀ k < m + 1, a k ^^^ b k < 256 := fun k hk =>
      Nat.xor_lt_two_pow (n := 8) (ha k hk) (hb k hk)
    rw [bytesN_congr (y := fun k => (a k ^^^ b k) ^^^ 255) fun k hk => by
        simpa [bitByte, opcodes] using byte k hk,
      bytesN_not hx, bitwise_run (c := fun k => a k ^^^ b k) (· ^^^ ·) (by simp) xor_split256
        fun k hk => ⟨ha k hk, hb k hk, rfl⟩]
    simp [aluResult, opcodes, hW]
  · -- `BREV8`: the bits of every byte of `b` reversed
    rw [bytesN_congr (y := fun k => revByte (b k)) fun k hk => by
        simpa [bitByte, opcodes] using byte k hk, bytesN_eq_sum]
    simp only [aluResult, opcodes, Nat.reduceEqDiff, ite_false, ite_true, brevBytes,
      show 8 * (m + 1) / 8 = m + 1 by omega]
    exact Finset.sum_congr rfl fun k hk => by
      rw [bytesN_digit (fun j hj => hb j hj) k (Finset.mem_range.1 hk)]

/-! ## Minimums and maximums -/

/-- Picking by a comparison's bit is picking by the comparison. -/
theorem ite_one_eq {p : Prop} [Decidable p] {x y : ℕ} :
    (if (if p then 1 else 0) = 1 then x else y) = if p then x else y := by
  by_cases hp : p <;> simp [hp]

/-- `MINU`, `MIN`, `MAXU`, `MAX`: every byte gives `a`'s or `b`'s, the same one, as `result_is_a`
says; the lower bytes chain the comparison, and the highest byte decides it, which sets
`result_is_a`. -/
theorem run_minmax {op m : ℕ} (hop : op = OP_MINU ∨ op = OP_MIN ∨ op = OP_MAXU ∨ op = OP_MAX)
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) :
    carry m = 0 ∧ cs m = signBit (c m) ∧
      bytesN c (m + 1) = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have hA := bytesN_lt (x := a) (n := m) fun k hk => (h k hk.le).1
  have hB := bytesN_lt (x := b) (n := m) fun k hk => (h k hk.le).2.1
  have ham := (h m le_rfl).1
  have hbm := (h m le_rfl).2.1
  have hu : usesFirstByte op = 0 := by
    rcases hop with rfl | rfl | rfl | rfl <;> simp [usesFirstByte, opcodes]
  have hrow : ∀ pos a b cin r', rowOut op pos a b cin r' = minMaxOut op pos a b cin r' := by
    intro pos a b cin r'
    rcases hop with rfl | rfl | rfl | rfl <;> simp [rowOut, isMinMax]
  -- the lower bytes: `result_is_a` picks the byte, and the comparison chains
  have mid : ∀ k < m, c k = (if r = 1 then a k else b k) ∧
      carry k = if op = OP_MINU ∨ op = OP_MIN then ltStep (a k) (b k) (cinAt carry 0 k)
        else ltStep (b k) (a k) (cinAt carry 0 k) := by
    intro k hk
    obtain ⟨-, -, r', -, ec, e, er, -⟩ := h k hk.le
    have hpos : posAt (usesFirstByte op) m k = 0 := by
      rw [hu]; unfold posAt; split_ifs <;> omega
    rw [hrow, hpos] at ec e er
    simp only [minMaxOut, show (0 : ℕ) ≠ 1 by omega, ite_false] at ec e er
    rw [er]
    exact ⟨ec, e⟩
  -- the highest byte decides
  obtain ⟨-, -, r', -, ec, e, er, ecs⟩ := h m le_rfl
  have hpos : posAt (usesFirstByte op) m m = 1 := by simp [posAt]
  rw [hrow, hpos] at ec e er ecs
  simp only [minMaxOut, ite_true] at ec e er ecs
  rw [← er] at ec ecs
  refine ⟨e, by rw [ecs, ec], ?_⟩
  -- every byte is `a`'s or `b`'s, as `r` says
  rw [select_run (r := r) fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (mid k hk).1
    · exact ec]
  -- and `r` is the comparison of the numbers
  rcases hop with rfl | rfl | rfl | rfl
  · have mid' : ∀ k < m, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry 0 k) :=
      fun k hk => ⟨(h k hk.le).1, (h k hk.le).2.1, by simpa using (mid k hk).2⟩
    simp only [ite_true] at er
    rw [lt_run0 mid', lt_top hA hB] at er
    rw [er, ite_one_eq]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · have mid' : ∀ k < m, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry 0 k) :=
      fun k hk => ⟨(h k hk.le).1, (h k hk.le).2.1, by simpa [opcodes] using (mid k hk).2⟩
    simp only [opcodes, Nat.reduceEqDiff, ite_true, ite_false] at er
    rw [lt_run0 mid', ltSigned_top ham hbm hA hB] at er
    rw [er, ite_one_eq]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · have mid' : ∀ k < m, b k < 256 ∧ a k < 256 ∧ carry k = ltStep (b k) (a k) (cinAt carry 0 k) :=
      fun k hk => ⟨(h k hk.le).2.1, (h k hk.le).1, by simpa [opcodes] using (mid k hk).2⟩
    simp only [opcodes, Nat.reduceEqDiff, ite_true, ite_false] at er
    rw [lt_run0 mid', lt_top hB hA] at er
    rw [er, ite_one_eq]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl
  · have mid' : ∀ k < m, b k < 256 ∧ a k < 256 ∧ carry k = ltStep (b k) (a k) (cinAt carry 0 k) :=
      fun k hk => ⟨(h k hk.le).2.1, (h k hk.le).1, by simpa [opcodes] using (mid k hk).2⟩
    simp only [opcodes, Nat.reduceEqDiff, ite_false] at er
    rw [lt_run0 mid', ltSigned_top hbm ham hB hA] at er
    rw [er, ite_one_eq]
    simp only [aluResult, opcodes, bytesN, Nat.reduceEqDiff, ite_true, ite_false]
    rfl

/-! ## Alignment -/

/-- The number of bytes, modulo 8, is its lowest byte's. -/
theorem bytesN_mod8 (x : ℕ → ℕ) : ∀ n : ℕ, bytesN x (n + 1) % 8 = x 0 % 8
  | 0 => by simp [bytesN]
  | n + 1 => by
    rw [bytesN, show 256 ^ (n + 1) * x (n + 1) = 8 * (32 * 256 ^ n * x (n + 1)) by ring,
      Nat.add_mul_mod_self_left, bytesN_mod8 x n]

/-- `UNAL8`: the lowest byte decides, the others pass its state on, and the highest one turns it
into the result. -/
theorem run_unal {m : ℕ} (hm : 1 ≤ m) {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ m, RunByte OP_UNAL8 m a b c carry cs r k) :
    bytesN c (m + 1) = 0 ∧ cs m = 0 ∧
      carry m = aluResult (8 * (m + 1)) OP_UNAL8 (bytesN a (m + 1)) (bytesN b (m + 1)) := by
  have hrow : ∀ pos a b cin r', rowOut OP_UNAL8 pos a b cin r' = unalOut pos a b cin := by
    intro pos a b cin r'; simp [rowOut, isMinMax, opcodes]
  have hpos : ∀ k < m, posAt (usesFirstByte OP_UNAL8) m k = 0 := fun k hk => by
    have : usesFirstByte OP_UNAL8 = 0 := by simp [usesFirstByte, opcodes]
    rw [this]; unfold posAt; split_ifs <;> omega
  have hC : bytesN c (m + 1) = 0 := bytesN_zero fun k hk => by
    obtain ⟨-, -, r', -, e, -, -, -⟩ := h k (by omega)
    rw [hrow] at e; unfold unalOut at e; split_ifs at e <;> simpa using e
  -- the lowest byte sets the state, 1 or 2
  have h0 : carry 0 = if (a 0 ||| b 0) % 8 = 0 then 1 else 2 := by
    obtain ⟨-, -, r', -, -, e, -, -⟩ := h 0 (by omega)
    rw [hrow, hpos 0 (by omega)] at e
    simpa [unalOut] using e
  have hne : carry 0 ≠ 0 := by rw [h0]; split_ifs <;> omega
  -- the middle bytes pass it on
  have hmid : ∀ k < m, carry k = carry 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨-, -, r', -, -, e, -, -⟩ := h (k + 1) (by omega)
      rw [hrow, hpos (k + 1) hk, cinAt_succ, ih (by omega)] at e
      simpa [unalOut, hne] using e
  refine ⟨hC, ?_, ?_⟩
  · obtain ⟨-, -, r', -, -, -, -, e⟩ := h m le_rfl
    rw [hrow] at e; unfold unalOut at e; split_ifs at e <;> simpa using e
  -- the highest byte turns it into the result
  obtain ⟨-, -, r', -, -, e, -, -⟩ := h m le_rfl
  rw [hrow, cinAt_top hm, hmid (m - 1) (by omega)] at e
  simp only [unalOut, hne, ite_false, posAt, ite_true] at e
  rw [e, h0]
  have hor : (bytesN a (m + 1) ||| bytesN b (m + 1)) % 8 = (a 0 ||| b 0) % 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.or_mod_two_pow, Nat.or_mod_two_pow]
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num, bytesN_mod8, bytesN_mod8]
  simp only [aluResult, opcodes, Nat.reduceEqDiff, ite_false, ite_true, hor]
  split_ifs <;> rfl

/-! ## Every binary operation -/

/-- What a run of `op` on bytes `0..m` computes: the result bytes plus the last carry are
`aluResult`, the last carry is the flag, and on an operation with a 32-bit variant, the last
`c_is_signed` is 0 for a comparison and the sign of the result otherwise. -/
def RunResult (op m : ℕ) (a b c carry cs : ℕ → ℕ) : Prop :=
  bytesN c (m + 1) + carry m = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1)) ∧
    carry m = (if op ∈ cmpOps then
      aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1)) else 0) ∧
    (op ∈ wBaseOps → cs m =
      if op ∈ cmpOps then 0 else if bytesN c (m + 1) < 128 * 256 ^ m then 0 else 1)

/-- The sign of a result is that of its highest byte. -/
theorem sgn_top {c : ℕ → ℕ} {m : ℕ} (hc : ∀ k ≤ m, c k < 256) :
    signBit (c m) = if bytesN c (m + 1) < 128 * 256 ^ m then 0 else 1 := by
  rw [signBit_top (bytesN_lt fun k hk => hc k hk.le) (hc m le_rfl)]; rfl

/-- The comparisons that decide on the highest byte compute their result. -/
theorem result_cmp {op m : ℕ} (hop : op = OP_LTU ∨ op = OP_LT ∨ op = OP_GT ∨ op = OP_EQ ∨
      op = OP_LEU ∨ op = OP_LE)
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) :
    RunResult op m a b c carry cs := by
  obtain ⟨eC, ecs, e⟩ := run_cmp hop h
  have hc : op ∈ cmpOps := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cmpOps]
  refine ⟨by rw [eC, e]; simp, by rw [e]; simp [hc], fun _ => by rw [ecs]; simp [hc]⟩

/-- The minimums and maximums compute their result, with the sign of the result. -/
theorem result_minmax {op m : ℕ} (hop : op = OP_MINU ∨ op = OP_MIN ∨ op = OP_MAXU ∨ op = OP_MAX)
    {a b c carry cs : ℕ → ℕ} {r : ℕ} (h : ∀ k ≤ m, RunByte op m a b c carry cs r k)
    (hc : ∀ k ≤ m, c k < 256) : RunResult op m a b c carry cs := by
  obtain ⟨e, ecs, eC⟩ := run_minmax hop h
  have hc' : op ∉ cmpOps := by
    rcases hop with rfl | rfl | rfl | rfl <;> simp [cmpOps, opcodes]
  refine ⟨by rw [eC, e]; rfl, by rw [e]; simp [hc'], fun _ => by rw [ecs, sgn_top hc]; simp [hc']⟩

/-- The operations with no 32-bit variant and a result that is all in the last carry: the
comparisons of absolute values and `UNAL8`. -/
theorem result_flag {op m : ℕ} (hw : op ∉ wBaseOps) (hcmp : op ∈ cmpOps) {a b c carry cs : ℕ → ℕ}
    (h : bytesN c (m + 1) = 0 ∧ cs m = 0 ∧
      carry m = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1))) :
    RunResult op m a b c carry cs := by
  obtain ⟨eC, -, e⟩ := h
  exact ⟨by rw [eC, e]; simp, by rw [e]; simp [hcmp], fun h' => absurd h' hw⟩

/-- The operations with no 32-bit variant, no carry out and a result that is all in the result
bytes: the bytewise ones and `SHsADD`. -/
theorem result_bytes {op m : ℕ} (hw : op ∉ wBaseOps) (hcmp : op ∉ cmpOps) {a b c carry cs : ℕ → ℕ}
    (e : carry m = 0)
    (eC : bytesN c (m + 1) = aluResult (8 * (m + 1)) op (bytesN a (m + 1)) (bytesN b (m + 1))) :
    RunResult op m a b c carry cs :=
  ⟨by rw [eC, e]; rfl, by rw [e]; simp [hcmp], fun h' => absurd h' hw⟩

/-- A run of a binary operation on bytes `0..m`, as the table's rows give it, computes the
operation on the numbers its operand bytes stand for (`RunResult`). -/
theorem binary_run {op m : ℕ} (hop : op ∈ aluOps) (hm : 1 ≤ m) {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ m, RunByte op m a b c carry cs r k) (hc : ∀ k ≤ m, c k < 256)
    (hcout : carry m ≤ 1) : RunResult op m a b c carry cs := by
  simp only [aluOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result_minmax (.inl rfl) h hc
  · exact result_minmax (.inr (.inl rfl)) h hc
  · exact result_minmax (.inr (.inr (.inl rfl))) h hc
  · exact result_minmax (.inr (.inr (.inr rfl))) h hc
  · exact result_cmp (.inl rfl) h
  · exact result_cmp (.inr (.inl rfl)) h
  · exact result_cmp (.inr (.inr (.inl rfl))) h
  · exact result_cmp (.inr (.inr (.inr (.inl rfl)))) h
  · -- `ADD`, with the sign of the result
    obtain ⟨e, eC, ecs⟩ := run_add (s := 0) (.inl ⟨rfl, rfl⟩) h
    refine ⟨by rw [eC, e]; simp [aluResult, opcodes, pow256], by rw [e]; simp [cmpOps, opcodes],
      fun _ => ?_⟩
    rw [ecs, sgn_top hc]; simp [cmpOps, opcodes]
  · -- `SUB`, with the sign of the result
    obtain ⟨e, eC, ecs⟩ := run_sub h
    refine ⟨by rw [eC, e]; simp [aluResult, opcodes, pow256], by rw [e]; simp [cmpOps, opcodes],
      fun _ => ?_⟩
    rw [ecs, sgn_top hc]; simp [cmpOps, opcodes]
  · exact result_cmp (.inr (.inr (.inr (.inr (.inl rfl))))) h
  · exact result_cmp (.inr (.inr (.inr (.inr (.inr rfl))))) h
  · obtain ⟨e, -, eC⟩ := run_bit (.inl rfl) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inl rfl)) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inr (.inl rfl))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · exact result_flag (by simp [wBaseOps, opcodes]) (by simp [cmpOps]) (run_np hm h hcout)
  · exact result_flag (by simp [wBaseOps, opcodes]) (by simp [cmpOps]) (run_pn hm h)
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inr (.inr (.inl rfl)))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inr (.inr (.inr (.inl rfl))))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, -, eC⟩ := run_bit (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e eC
  · obtain ⟨e, eC, -⟩ := run_add (s := 1) (.inr (.inl ⟨rfl, rfl⟩)) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e
      (by rw [eC]; simp [aluResult, opcodes, pow256])
  · obtain ⟨e, eC, -⟩ := run_add (s := 2) (.inr (.inr (.inl ⟨rfl, rfl⟩))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e
      (by rw [eC]; simp [aluResult, opcodes, pow256])
  · obtain ⟨e, eC, -⟩ := run_add (s := 3) (.inr (.inr (.inr ⟨rfl, rfl⟩))) h
    exact result_bytes (by simp [wBaseOps, opcodes]) (by simp [cmpOps, opcodes]) e
      (by rw [eC]; simp [aluResult, opcodes, pow256])
  · exact result_flag (by simp [wBaseOps, opcodes]) (by simp [cmpOps]) (run_unal hm h)

end Zisk
