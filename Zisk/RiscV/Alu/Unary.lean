import Zisk.RiscV.Alu.Basic

/-!
# ZisK's Operations on One Register and RISC-V's

The value a ZisK operation computes on one register and the value RISC-V computes for the
instruction it is the transpilation of are the same: the counts (`clz`, `ctz`, `cpop` and their
32-bit variants), the byte operations (`orc.b`, `rev8`, `brev8`) and the extensions (`sext.b`,
`sext.h`, `zext.h`). ZisK's transpiler puts `0` in operand `a` and `rs1` in operand `b`; `zext.h`
is an `AND` of `rs1` with `0xFFFF`.

On RISC-V's side, the model computes the byte operations with loops, which unroll to
concatenations of bytes (`zbb_orcb_eq`, `zbb_rev8_eq`, `zbkb_brev8_eq`), and the counts with
Lean's `BitVec.clz`, `BitVec.ctz` and a loop that counts the set bits (`count_ones_pure_eq`). On
ZisK's, the counts are lengths of lists of bits, which match Lean's recursions on them
(`clz_toNat`, `ctz_toNat`, `cpop_toNat`), and the byte operations are sums over the bytes, which
match the bytes of the concatenations (`toNat_eq_bytes`).
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail

namespace Zisk.RiscV

/-! ## The Model's Loops -/

/-- A step of a pure loop of the model at an index in its range applies the body and moves on. -/
lemma loop_id_mem {β : Type} (range : IntRange) (g : Int → β → β) (b : β) (i : Int)
    (hs : (i - range.start) % range.step = 0) (h : i ∈ range) :
    IntRange.forIn'.loop (m := Id) range (fun i _ b => pure (.yield (g i b))) b i hs
      = IntRange.forIn'.loop (m := Id) range (fun i _ b => pure (.yield (g i b))) (g i b)
          (i + range.step) (by rw [Int.add_comm, Int.add_sub_assoc]; simp [hs]) := by
  rw [IntRange.forIn'.loop]
  simp [h]

/-- A pure loop of the model at an index out of its range returns what it has. -/
lemma loop_id_not_mem {β : Type} (range : IntRange) (g : Int → β → β) (b : β) (i : Int)
    (hs : (i - range.start) % range.step = 0) (h : ¬ i ∈ range) :
    IntRange.forIn'.loop (m := Id) range (fun i _ b => pure (.yield (g i b))) b i hs = b := by
  rw [IntRange.forIn'.loop]
  simp [h]
  rfl

/-- `orc.b` as a concatenation: each byte all ones if it is not zero, and zero otherwise. -/
def orcbBv (x : BitVec 64) : BitVec 64 :=
  let f : BitVec 8 → BitVec 8 := fun b => if b = 0#8 then 0#8 else BitVec.allOnes 8
  f (x.extractLsb 63 56) ++ f (x.extractLsb 55 48) ++ f (x.extractLsb 47 40) ++
  f (x.extractLsb 39 32) ++ f (x.extractLsb 31 24) ++ f (x.extractLsb 23 16) ++
  f (x.extractLsb 15 8) ++ f (x.extractLsb 7 0)

/-- The model's `orc.b` is the concatenation `orcbBv`. -/
lemma zbb_orcb_eq (x : BitVec 64) : SailRV64.zbb_orcb x = orcbBv x := by
  simp only [SailRV64.zbb_orcb, Id.run, forIn, forIn', IntRange.forIn', bind_pure,
    LeanRV64D.Functions.xlen, beq_iff_eq]
  -- the loop, unrolled: eight bytes
  iterate 8 rw [loop_id_mem (h := by simp [Membership.mem])]
  rw [loop_id_not_mem (h := by simp [Membership.mem])]
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb,
    LeanRV64D.Functions.zeros, orcbBv]
  bv_decide

/-- `rev8` as a concatenation: the bytes in the opposite order. -/
def rev8Bv (x : BitVec 64) : BitVec 64 :=
  x.extractLsb 7 0 ++ x.extractLsb 15 8 ++ x.extractLsb 23 16 ++ x.extractLsb 31 24 ++
  x.extractLsb 39 32 ++ x.extractLsb 47 40 ++ x.extractLsb 55 48 ++ x.extractLsb 63 56

/-- The model's `rev8` is the concatenation `rev8Bv`. -/
lemma zbb_rev8_eq (x : BitVec 64) : SailRV64.zbb_rev8 x = rev8Bv x := by
  simp only [SailRV64.zbb_rev8, LeanRV64D.Functions.rev8, Id.run, forIn, forIn', IntRange.forIn',
    bind_pure, pure_bind, Sail.BitVec.length]
  -- the loop, unrolled: eight bytes
  iterate 8 rw [loop_id_mem (h := by simp [Membership.mem])]
  rw [loop_id_not_mem (h := by simp [Membership.mem])]
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb,
    LeanRV64D.Functions.zeros, rev8Bv]
  bv_decide

/-- A byte with its bits in the opposite order, as a concatenation. -/
def revByteBv (b : BitVec 8) : BitVec 8 :=
  b.extractLsb 0 0 ++ b.extractLsb 1 1 ++ b.extractLsb 2 2 ++ b.extractLsb 3 3 ++
  b.extractLsb 4 4 ++ b.extractLsb 5 5 ++ b.extractLsb 6 6 ++ b.extractLsb 7 7

/-- The model's reversal of the bits of a byte is `revByteBv`. -/
lemma reverse_bits_eq (b : BitVec 8) : LeanRV64D.Functions.reverse_bits b = revByteBv b := by
  simp only [LeanRV64D.Functions.reverse_bits, Id.run, forIn, forIn', IntRange.forIn', bind_pure,
    pure_bind, Sail.BitVec.length]
  -- the loop, unrolled: eight bits
  iterate 8 rw [loop_id_mem (h := by simp [Membership.mem])]
  rw [loop_id_not_mem (h := by simp [Membership.mem])]
  simp [Sail.BitVec.update, Sail.BitVec.access, Sail.BitVec.updateSubrange',
    LeanRV64D.Functions.zeros, revByteBv]
  bv_decide

/-- `brev8` as a concatenation: each byte with its bits in the opposite order. -/
def brev8Bv (x : BitVec 64) : BitVec 64 :=
  revByteBv (x.extractLsb 63 56) ++ revByteBv (x.extractLsb 55 48) ++
  revByteBv (x.extractLsb 47 40) ++ revByteBv (x.extractLsb 39 32) ++
  revByteBv (x.extractLsb 31 24) ++ revByteBv (x.extractLsb 23 16) ++
  revByteBv (x.extractLsb 15 8) ++ revByteBv (x.extractLsb 7 0)

/-- The model's `brev8` is the concatenation `brev8Bv`. -/
lemma zbkb_brev8_eq (x : BitVec 64) : SailRV64.zbkb_brev8 x = brev8Bv x := by
  simp only [SailRV64.zbkb_brev8, LeanRV64D.Functions.brev8, Id.run, forIn, forIn',
    IntRange.forIn', bind_pure, pure_bind, Sail.BitVec.length]
  -- the loop, unrolled: eight bytes
  iterate 8 rw [loop_id_mem (h := by simp [Membership.mem])]
  rw [loop_id_not_mem (h := by simp [Membership.mem])]
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb,
    LeanRV64D.Functions.zeros, reverse_bits_eq, brev8Bv, revByteBv]
  bv_decide

/-! ## The Model's Counts -/

/-- The model's `clz` is Lean's count of leading zeros. -/
lemma zbb_clz_eq (x : BitVec 64) : (SailRV64.zbb_clz x).toNat = x.clz.toNat := by
  simp [SailRV64.zbb_clz, LeanRV64D.Functions.to_bits, Sail.get_slice_int,
    Sail.BitVec.countLeadingZeros, ← BitVec.setWidth_eq_extractLsb']

/-- The model's `clzw` is Lean's count of leading zeros of the low 32 bits. -/
lemma zbb_clzw_eq (x : BitVec 64) :
    (SailRV64.zbb_clzw x).toNat = (x.extractLsb 31 0).clz.toNat := by
  simp [SailRV64.zbb_clzw, LeanRV64D.Functions.to_bits, Sail.get_slice_int,
    Sail.BitVec.countLeadingZeros, ← BitVec.setWidth_eq_extractLsb', Sail.BitVec.extractLsb]
  exact lt_trans (BitVec.isLt _) (by norm_num)

/-- The model's `ctz` is Lean's count of trailing zeros. -/
lemma zbb_ctz_eq (x : BitVec 64) : (SailRV64.zbb_ctz x).toNat = x.ctz.toNat := by
  simp [SailRV64.zbb_ctz, LeanRV64D.Functions.to_bits, Sail.get_slice_int, BitVec.ctz,
    Sail.BitVec.countTrailingZeros, Sail.BitVec.countLeadingZeros,
    ← BitVec.setWidth_eq_extractLsb']

/-- The model's `ctzw` is Lean's count of trailing zeros of the low 32 bits. -/
lemma zbb_ctzw_eq (x : BitVec 64) :
    (SailRV64.zbb_ctzw x).toNat = (x.extractLsb 31 0).ctz.toNat := by
  simp only [SailRV64.zbb_ctzw, LeanRV64D.Functions.to_bits, Sail.get_slice_int, BitVec.ctz,
    Sail.BitVec.countTrailingZeros, Sail.BitVec.countLeadingZeros, Sail.BitVec.extractLsb]
  have := (BitVec.extractLsb 31 0 x).reverse.clz.isLt
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  norm_num
  omega

/-- A bit the model reads is 1 when the bit is set. -/
lemma access_eq_one_iff {w : ℕ} (x : BitVec w) (i : ℕ) :
    Sail.BitVec.access x i = 1#1 ↔ x.getLsbD i = true := by
  simp only [Sail.BitVec.access]
  by_cases hi : i < w
  · simp only [hi, getElem!_pos, BitVec.getLsbD_eq_getElem]
    cases x[i] <;> decide
  · simp [hi, getElem!_neg, BitVec.getLsbD_of_ge x i (by omega)]

/-- The model's loop that counts the set bits of `x`, from bit `k` on with the count of the bits
below `k`, counts them all. -/
lemma count_ones_loop {w : ℕ} (x : BitVec w) (range : IntRange) (hstart : range.start = 0)
    (hstep : range.step = 1) (hstop : range.stop = (w : Int) - 1) (k : ℕ) (hk : k ≤ w)
    (hs : ((k : Int) - range.start) % range.step = 0) :
    IntRange.forIn'.loop (m := Id) range
      (fun i _ r => pure (.yield (if Sail.BitVec.access x i.toNat = 1#1 then r + 1 else r)))
      (x.cpopNatRec k 0) k hs = x.cpopNatRec w 0 := by
  induction h : w - k generalizing k with
  | zero =>
    have : k = w := by omega
    subst this
    rw [loop_id_not_mem]
    simp [Membership.mem, hstart, hstep, hstop]
  | succ n ih =>
    rw [loop_id_mem]
    · have := ih (k + 1) (by omega) (by simp [hstep]) (by omega)
      simp only [Int.toNat_natCast, hstep] at this ⊢
      rw [← this]
      congr 1
      rw [BitVec.cpopNatRec_succ, Nat.zero_add, BitVec.cpopNatRec_eq (x.getLsbD k).toNat]
      by_cases hb : x.getLsbD k <;> simp [access_eq_one_iff, hb]
    · simp [Membership.mem, hstart, hstep, hstop]; omega

/-- The model's count of the set bits is Lean's. -/
lemma count_ones_pure_eq {w : ℕ} (x : BitVec w) :
    SailRV64.count_ones_pure x = x.cpopNatRec w 0 := by
  have := count_ones_loop x { stop := (w : Int) - 1, step_pos := Int.one_ne_zero } rfl rfl rfl 0
    (Nat.zero_le _) (by simp)
  simp only [BitVec.cpopNatRec_zero_self, Int.natCast_zero] at this
  rw [← this]
  simp [SailRV64.count_ones_pure, Id.run, forIn, forIn', IntRange.forIn', Sail.BitVec.length]

/-! ## ZisK's Counts -/

/-- Lean's count of the leading zeros of `x` from bit `n` down, where `p` gives the bits of `x`:
the bits above `n`, and the zeros from bit `n` down to the first set bit. -/
lemma clzAuxRec_toNat {w : ℕ} (x : BitVec w) (p : ℕ → Bool) (hp : ∀ k < w, p k = x.getLsbD k)
    (n : ℕ) (hn : n < w) :
    (x.clzAuxRec n).toNat =
      w - 1 - n + ((List.range (n + 1)).reverse.takeWhile (fun k => !p k)).length := by
  induction n with
  | zero =>
    rw [BitVec.clzAuxRec_zero]
    have e := hp 0 hn
    have h1 : w - 1 < 2 ^ w := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_two_pow_self)
    have h2 : w < 2 ^ w := Nat.lt_two_pow_self
    cases h : x.getLsbD 0 <;> simp [e, h, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    omega
  | succ n ih =>
    rw [BitVec.clzAuxRec_succ, List.range_succ, List.reverse_append]
    have h1 : w - 1 - (n + 1) < 2 ^ w :=
      lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := w))
    have e := hp _ hn
    -- bit `n + 1` set: the count stops there; clear: one more zero
    cases h : x.getLsbD (n + 1)
    · simp [e, h, ih (by omega)]
      omega
    · simp [e, h, Nat.mod_eq_of_lt h1]

/-- Lean's count of the leading zeros of `x` is ZisK's of a number with the same `w` low bits. -/
lemma clz_toNat {w : ℕ} (hw : 0 < w) (x : BitVec w) (b : ℕ)
    (hb : ∀ k < w, b.testBit k = x.getLsbD k) : x.clz.toNat = leadingZeros w b := by
  unfold BitVec.clz leadingZeros
  rw [clzAuxRec_toNat x _ hb _ (by omega), Nat.sub_add_cancel hw]
  simp

/-- The prefix of a list on which a predicate holds depends only on its values on the list. -/
lemma takeWhile_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.takeWhile_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- The numbers below `w` downward are the numbers below `w`, each `k` read as `w - 1 - k`. -/
lemma range_reverse (w : ℕ) :
    (List.range w).reverse = (List.range w).map (fun k => w - 1 - k) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]

/-- Lean's count of the trailing zeros of `x` is ZisK's of a number with the same `w` low
bits. -/
lemma ctz_toNat {w : ℕ} (hw : 0 < w) (x : BitVec w) (b : ℕ)
    (hb : ∀ k < w, b.testBit k = x.getLsbD k) : x.ctz.toNat = trailingZeros w b := by
  unfold BitVec.ctz BitVec.clz trailingZeros
  -- the leading zeros of the reversal, from the top, are the trailing zeros, from the bottom
  rw [clzAuxRec_toNat x.reverse (fun k => b.testBit (w - 1 - k)) ?_ _ (by omega),
    Nat.sub_add_cancel hw, range_reverse, List.takeWhile_map, List.length_map]
  · simp only [Nat.sub_self, Nat.zero_add]
    congr 1
    apply takeWhile_congr'
    intro k hk
    simp only [List.mem_range] at hk
    simp only [Function.comp, Nat.sub_sub_self (show k ≤ w - 1 by omega)]
  · intro k hk
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, hb _ (by omega)]
    simp [hk]

/-- Lean's count of the set bits of `x` below `n`, added to `acc`. -/
lemma cpopNatRec_eq {w : ℕ} (x : BitVec w) (n acc : ℕ) :
    x.cpopNatRec n acc = acc + ((List.range n).filter (fun k => x.getLsbD k)).length := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ, ih, List.range_succ, List.filter_append]
    cases h : x.getLsbD n <;> simp [h]
    omega

/-- Lean's count of the set bits of `x` is ZisK's of a number with the same `w` low bits. -/
lemma cpop_toNat {w : ℕ} (x : BitVec w) (b : ℕ)
    (hb : ∀ k < w, b.testBit k = x.getLsbD k) : x.cpopNatRec w 0 = popCount w b := by
  rw [cpopNatRec_eq, Nat.zero_add]
  unfold popCount
  congr 1
  apply List.filter_congr
  intro k hk
  rw [hb _ (List.mem_range.1 hk)]

/-- Lean's count of the set bits of `x` is at most its width. -/
lemma cpopNatRec_le_width {w : ℕ} (x : BitVec w) : x.cpopNatRec w 0 ≤ w := by
  rw [cpopNatRec_eq, Nat.zero_add]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## Bytes -/

/-- `n` modulo `bᵐ` is the sum of its `m` low digits in base `b`. -/
lemma mod_pow_eq_sum (b n m : ℕ) :
    n % b ^ m = ∑ j ∈ Finset.range m, n / b ^ j % b * b ^ j := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ← ih, Nat.mod_pow_succ]; ring

/-- Byte `j` of a 64-bit value is digit `j` of its value in base 256. -/
lemma toNat_byte (v : BitVec 64) (j : ℕ) :
    (v.extractLsb' (8 * j) 8).toNat = v.toNat / 256 ^ j % 256 := by
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]

/-- A 64-bit value is the sum of its bytes. -/
lemma toNat_eq_bytes (v : BitVec 64) :
    v.toNat = ∑ j ∈ Finset.range 8, (v.extractLsb' (8 * j) 8).toNat * 256 ^ j := by
  have h := mod_pow_eq_sum 256 v.toNat 8
  rw [Nat.mod_eq_of_lt (by have := v.isLt; norm_num at *; omega)] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [toNat_byte]

/-- A sum over the numbers below 8 is the same sum in the opposite order. -/
lemma sum_reflect8 (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range 8, f (7 - j) = ∑ j ∈ Finset.range 8, f j := by
  simp [Finset.sum_range_succ]; ring

/-- Byte `j` of `orc.b` is all ones if byte `j` of its operand is not zero, and zero
otherwise. -/
lemma orcbBv_byte (x : BitVec 64) (j : ℕ) (hj : j < 8) :
    (orcbBv x).extractLsb' (8 * j) 8 =
      if x.extractLsb' (8 * j) 8 = 0#8 then 0#8 else BitVec.allOnes 8 := by
  unfold orcbBv
  interval_cases j <;> bv_decide

/-- Byte `j` of `rev8` is byte `7 - j` of its operand. -/
lemma rev8Bv_byte (x : BitVec 64) (j : ℕ) (hj : j < 8) :
    (rev8Bv x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (7 - j)) 8 := by
  unfold rev8Bv
  interval_cases j <;> bv_decide

/-- Byte `j` of `brev8` is byte `j` of its operand, its bits in the opposite order. -/
lemma brev8Bv_byte (x : BitVec 64) (j : ℕ) (hj : j < 8) :
    (brev8Bv x).extractLsb' (8 * j) 8 = revByteBv (x.extractLsb' (8 * j) 8) := by
  unfold brev8Bv revByteBv
  interval_cases j <;> bv_decide

/-- Bit `i` of a byte with its bits in the opposite order is bit `7 - i` of the byte. -/
lemma revByteBv_bit (c : BitVec 8) (i : ℕ) (hi : i < 8) :
    (revByteBv c).extractLsb' i 1 = c.extractLsb' (7 - i) 1 := by
  unfold revByteBv
  interval_cases i <;> bv_decide

/-- A byte with its bits in the opposite order is ZisK's `revByte` of it. -/
lemma revByteBv_toNat (c : BitVec 8) : (revByteBv c).toNat = revByte c.toNat := by
  have h := mod_pow_eq_sum 2 (revByteBv c).toNat 8
  rw [Nat.mod_eq_of_lt (by have := (revByteBv c).isLt; norm_num at *; omega)] at h
  rw [h, revByte, ← sum_reflect8]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  -- bit `7 - i` of the result is bit `i` of the byte
  have e := congrArg BitVec.toNat (revByteBv_bit c (7 - i) (by omega))
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    show 7 - (7 - i) = i by omega] at e
  simpa using e

/-! ## The Operations -/

/-- ZisK's `clz` is RISC-V's. -/
lemma opResult_clz (x : BitVec 64) :
    opResult OP_CLZ 0 x.toNat = (SailRV64.zbb_clz x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_clz_eq, clz_toNat (by norm_num) x x.toNat (fun k _ => BitVec.testBit_toNat x)]

/-- ZisK's `clzw` is RISC-V's: the leading zeros of the low 32 bits. -/
lemma opResult_clzw (x : BitVec 64) :
    opResult OP_CLZ_W 0 x.toNat = (SailRV64.zbb_clzw x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_clzw_eq, clz_toNat (by norm_num) _ x.toNat (fun k hk => by
    simp [BitVec.testBit_toNat]; omega)]

/-- ZisK's `ctz` is RISC-V's. -/
lemma opResult_ctz (x : BitVec 64) :
    opResult OP_CTZ 0 x.toNat = (SailRV64.zbb_ctz x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_ctz_eq, ctz_toNat (by norm_num) x x.toNat (fun k _ => BitVec.testBit_toNat x)]

/-- ZisK's `ctzw` is RISC-V's: the trailing zeros of the low 32 bits. -/
lemma opResult_ctzw (x : BitVec 64) :
    opResult OP_CTZ_W 0 x.toNat = (SailRV64.zbb_ctzw x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_ctzw_eq, ctz_toNat (by norm_num) _ x.toNat (fun k hk => by
    simp [BitVec.testBit_toNat]; omega)]

/-- ZisK's `cpop` is RISC-V's. -/
lemma opResult_cpop (x : BitVec 64) :
    opResult OP_CPOP 0 x.toNat = (SailRV64.zbb_cpop x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbb_cpop, LeanRV64D.Functions.to_bits, Sail.get_slice_int,
    count_ones_pure_eq]
  rw [← cpop_toNat x x.toNat (fun k _ => BitVec.testBit_toNat x)]
  -- the count is at most 64, so it fits
  have := cpopNatRec_le_width x
  generalize x.cpopNatRec 64 0 = n at this ⊢
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  norm_num
  omega

/-- ZisK's `cpopw` is RISC-V's: the set bits of the low 32 bits. -/
lemma opResult_cpopw (x : BitVec 64) :
    opResult OP_CPOP_W 0 x.toNat = (SailRV64.zbb_cpopw x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp only [SailRV64.zbb_cpopw, LeanRV64D.Functions.to_bits, Sail.get_slice_int,
    count_ones_pure_eq, Sail.BitVec.extractLsb]
  rw [← cpop_toNat (x.extractLsb 31 0) x.toNat (fun k hk => by
    simp [BitVec.testBit_toNat]; omega)]
  -- the count is at most 32, so it fits
  have := cpopNatRec_le_width (x.extractLsb 31 0)
  generalize (x.extractLsb 31 0).cpopNatRec (31 - 0 + 1) 0 = n at this ⊢
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  norm_num at this ⊢
  omega

/-- ZisK's `orc.b` is RISC-V's. -/
lemma opResult_orcB (x : BitVec 64) :
    opResult OP_ORC_B 0 x.toNat = (SailRV64.zbb_orcb x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_orcb_eq, toNat_eq_bytes (orcbBv x), orcBytes]
  -- byte by byte
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [orcbBv_byte x j (Finset.mem_range.1 hj), ← toNat_byte]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h1)) h2
  · simp [h2] at h1
  · simp

/-- ZisK's `rev8` is RISC-V's. -/
lemma opResult_rev8 (x : BitVec 64) :
    opResult OP_REV8 0 x.toNat = (SailRV64.zbb_rev8 x).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  rw [zbb_rev8_eq, toNat_eq_bytes (rev8Bv x), Zisk.rev8, ← sum_reflect8]
  -- byte by byte, in the opposite order
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [rev8Bv_byte x j hj, toNat_byte, show 7 - (7 - j) = j by omega]

/-- ZisK's `brev8` is RISC-V's. -/
lemma opResult_brev8 (x : BitVec 64) :
    opResult OP_BREV8 0 x.toNat = (SailRV64.zbkb_brev8 x).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  rw [zbkb_brev8_eq, toNat_eq_bytes (brev8Bv x), brevBytes]
  -- byte by byte
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [brev8Bv_byte x j (Finset.mem_range.1 hj), revByteBv_toNat, toNat_byte]

/-- ZisK's `sext.b` is RISC-V's. -/
lemma opResult_sextB (x : BitVec 64) :
    opResult OP_SIGNEXTEND_B 0 x.toNat = (SailRV64.zbb_extop x .SEXTB).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp [SailRV64.zbb_extop, sextBits, LeanRV64D.Functions.sign_extend, Sail.BitVec.extractLsb,
    Sail.BitVec.signExtend, BitVec.toNat_signExtend]
  -- negative when bit 7 is set
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have := x.isLt
  split_ifs <;> simp_all <;> omega

/-- ZisK's `sext.h` is RISC-V's. -/
lemma opResult_sextH (x : BitVec 64) :
    opResult OP_SIGNEXTEND_H 0 x.toNat = (SailRV64.zbb_extop x .SEXTH).toNat := by
  rw [(opResult_of_ext (by decide)).1]
  simp (config := {decide := true}) only [extResult, ↓reduceIte]
  simp [SailRV64.zbb_extop, sextBits, LeanRV64D.Functions.sign_extend, Sail.BitVec.extractLsb,
    Sail.BitVec.signExtend, BitVec.toNat_signExtend]
  -- negative when bit 15 is set
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have := x.isLt
  split_ifs <;> simp_all <;> omega

/-- ZisK's `zext.h`, an `AND` with `0xFFFF`, is RISC-V's. -/
lemma opResult_zextH (x : BitVec 64) :
    opResult OP_AND x.toNat 0xFFFF = (SailRV64.zbb_extop x .ZEXTH).toNat := by
  rw [(opResult_of_alu (by decide)).1]
  simp (config := {decide := true}) only [aluResult, ↓reduceIte]
  simp [SailRV64.zbb_extop, zero_extend, Sail.BitVec.extractLsb, Sail.BitVec.zeroExtend]
  rw [show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Zisk.RiscV
