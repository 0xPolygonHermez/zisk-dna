import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Std.RangeTable
import Zisk.OperationBus
import PilLean.Utils.ZMod

/-!
# BinaryAddHi

64-bit additions whose result fits in 32 bits. On the bus, the high limbs of `a` and `c` are 0, and
the high limb of `b` is 0 or, when `b` is sign-extended negative, `0xFFFF_FFFF`, as the selector
`sel_b_hi_is_ff` says. Only the low limb of the sum is materialized, as two 16-bit chunks.

Every row proves one operation, `ADD` or `SH3ADD`, as the selector `sel_sh3add` says: the first
operand is `a`, or `a·8 = a + 7·a` for `SH3ADD`. Write `a'` for it. With `sel_b_hi_is_ff = 0`,
`a' + b = c`: the low limb does not carry. With `sel_b_hi_is_ff = 1`, `a' + b = c + 2³²`: the low
limb carries, and the carry wraps the high limb `0xFFFF_FFFF` of `b` to 0. The AIR does not
range-check `a` and `b`, so what it proves is conditional: if their low limbs are below 2³², `c` is
below 2³² and is `a' + b` modulo 2⁶⁴ (`add32_bff`).

## Differences from ZisK

ZisK's PIL is `binary_add_hi.pil`.

* One operation per row (`lanes_x_row = 1`), each with its `SH3ADD` selector (`sh3add_x_row = 1`).
* ZisK selects one of two addition constraints with `sel_b_hi_is_ff`, one without carry and one
  with. Here they are one constraint, with the carry `sel_b_hi_is_ff·2³²`: the same, since the
  selector is boolean.
* `N = 2²²`, where ZisK's default is `2²¹`.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

namespace BinaryAddHi

/-! Witness columns, in declaration order. -/

/-- Witness column `a`: the low 32-bit limb of the first operand; its high limb is 0. -/
def a : Expr := .witness 0 0
/-- Witness column `b`: the low 32-bit limb of the second operand; its high limb is
`sel_b_hi_is_ff·0xFFFF_FFFF`. -/
def b : Expr := .witness 1 0
/-- Witness column `c_chunks[j]`, `j < 2`: the `j`-th 16-bit chunk of the sum, so that the sum is
`c_chunks[0] + 2¹⁶·c_chunks[1]`. -/
def cChunks (j : ℕ) : Expr := .witness (2 + j) 0
/-- Witness column `sel_b_hi_is_ff`: 1 when the high limb of `b` is `0xFFFF_FFFF` and the low limb
carries, 0 when the high limb of `b` is 0 and it does not. -/
def sel_b_hi_is_ff : Expr := .witness 4 0
/-- Witness column `sel_sh3add`: 1 when the row proves `SH3ADD`, `a·8 + b`, and 0 when it proves
`ADD`, `a + b`. -/
def sel_sh3add : Expr := .witness 5 0

/-- `c = c_chunks[1]·2¹⁶ + c_chunks[0]`: the low 32-bit limb of the sum; its high limb is 0. -/
def c : Expr := .add (.mul (cChunks (1)) (.const (2 ^ 16))) (cChunks (0))

/-- `proves_operation(op: OP_ADD + sel_sh3add * (OP_SH3ADD - OP_ADD), a: [a, 0],
b: [b, sel_b_hi_is_ff * 0xFFFF_FFFF], c: [c, 0])` -/
def proveAdd : BusTerm :=
  provesOperation (.add (.mul sel_sh3add (.sub (.const OP_SH3ADD) (.const OP_ADD))) (.const OP_ADD))
    [a, 0] [b, sel_b_hi_is_ff * (0xFFFF_FFFF)] [c, 0]

/-- `assumes_padding_operation(op: OP_ADD, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_ADD) (paddingSize := .airval 0)

end BinaryAddHi

open BinaryAddHi in
/-- BinaryAddHi, as data: its 6 witness columns, its air value `padding_size`, its constraints
(`sel_b_hi_is_ff` and `sel_sh3add` are boolean, and
`a + sel_sh3add·a·7 + b - c_chunks[1]·2¹⁶ - sel_b_hi_is_ff·2³² - c_chunks[0] === 0`) and its bus
terms, transcribed from ZisK's PIL `binary_add_hi.pil` with the differences of the module
docstring. -/
def binaryAddHiAir : Air where
  name := "BinaryAddHi"
  N := 2 ^ 22
  witness := ["a", "b", "c_chunks[0]", "c_chunks[1]", "sel_b_hi_is_ff", "sel_sh3add"]
  airvals := ["padding_size"]
  constraints := [
    .mul sel_b_hi_is_ff (.sub (.const 1) sel_b_hi_is_ff),
    .mul sel_sh3add (.sub (.const 1) sel_sh3add),
    .sub (.sub (.sub (.add a (.add (.mul (.mul sel_sh3add a) (.const 7)) b))
           (.mul (cChunks 1) (.const (2 ^ 16))))
         (.mul sel_b_hi_is_ff (.const (2^32)))) (cChunks 0),
  ]
  busTerms := [
    rangeCheck (cChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (cChunks 1) 0 (2 ^ 16 - 1),
    proveAdd,
    padding ]

/-- The arithmetic of one row: if, for a boolean `sh`, `a + sh·a·7` and `b`, with `a` and `b`
below 2³², add up in the field to two 16-bit chunks recombined plus a boolean carry `bhf·2³²`, the
recombined chunks are below 2³² and are the 64-bit sum of `a·(1 + 7·sh)` and of `b` with high limb
`bhf·0xFFFF_FFFF`, modulo 2⁶⁴: `a + b` when `sh = 0`, `a·8 + b` when `sh = 1`. -/
lemma add32_bff {a b cl ch bhf sh : ZMod p}
    (hbhf : bhf * (1 - bhf) = 0)
    (hsh : sh * (1 - sh) = 0)
    (e : a + sh * a * 7 + b = bhf * 2^32 + ch * 2 ^ 16 + cl)
    (rcl : cl.val < 2 ^ 16) (rch : ch.val < 2 ^ 16)
    (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (ch * 2 ^ 16 + cl).val < 2 ^ 32 ∧
      limbs (ch * 2 ^ 16 + cl) 0 =
        (limbs a 0 * (1 + 7 * sh.val) + limbs b (bhf * 0xFFFF_FFFF)) % 2 ^ 64 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have bk := val_le_one_of_bool hbhf
  have sk := val_le_one_of_bool hsh
  -- `sh.val * a.val` is `0` or `a.val`, as the selector
  have hm : sh.val * a.val ≤ a.val := by
    calc sh.val * a.val ≤ 1 * a.val := Nat.mul_le_mul_right _ sk
      _ = a.val := one_mul _
  -- every element is the image of its value
  have cast (x : ZMod p) : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  -- the equation holds on the values, since neither side reaches `p`
  have n0 : a.val + sh.val * a.val * 7 + b.val = bhf.val * 2 ^ 32 + ch.val * 2 ^ 16 + cl.val := by
    refine natCast_inj (p := p) (m := a.val + sh.val * a.val * 7 + b.val)
      (n := bhf.val * 2^32 + ch.val * 2 ^ 16 + cl.val) (by omega) (by omega) ?_
    push_cast
    rw [← cast a, ← cast b, ← cast ch, ← cast cl, ← cast bhf, ← cast sh]
    linear_combination e
  -- the high limb of `b` is 0 or 0xFFFF_FFFF, as the selector
  have hhi : (bhf * 0xFFFF_FFFF).val = bhf.val * 0xFFFF_FFFF := by
    rcases mul_eq_zero.1 hbhf with h | h
    · simp [h]
    · rw [sub_eq_zero] at h
      rw [← h, one_mul, ZMod.val_one]
      exact val_natCast_of_lt (n := 0xFFFF_FFFF) (by omega)
  -- the result is its chunks recombined
  have v0 : (ch * 2 ^ 16 + cl).val = ch.val * 2 ^ 16 + cl.val := by
    rw [cast ch, cast cl]
    rw [show ((ch.val : ZMod p) * 2 ^ 16 + cl.val) = ((ch.val * 2 ^ 16 + cl.val : ℕ) : ZMod p) by
      push_cast; ring]
    rw [val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
  simp only [limbs, v0, hhi, ZMod.val_zero]
  constructor
  · omega
  · rw [show (a.val + 2 ^ 32 * 0) * (1 + 7 * sh.val) = a.val + sh.val * a.val * 7 by ring]
    omega

/-- What BinaryAddHi needs of the rank: the 16-bit ranges below the operations. -/
def BinaryAddHiRanks (rank : Rank (ZMod p)) : Prop :=
  ∀ m m', rank (rangeBusId 0 (2 ^ 16 - 1)) m < rank OPERATION_BUS_ID m'

/-- BinaryAddHi is sound in every system that gives the operation bus and the 16-bit range bus
their meanings, for any rank that meets `BinaryAddHiRanks`. -/
theorem binaryAddHiAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rank : BinaryAddHiRanks rank) :
    binaryAddHiAir.Soundness channels rank fun _ _ => True := by
  open BinaryAddHi in
  apply Air.soundness_of_rows
  · intro publics inst hc i hi x hx hg
    simp [Air.rowInteractions, Air.rowTerms, binaryAddHiAir, padding, proveAdd] at hx
    rcases hx with rfl | rfl | rfl
    -- the range checks are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    -- the addition, from the range checks below it
    have r : rowAt (2 ^ 22) i 0 = i := rowAt_zero hi
    have r' : rowAt 4194304 i 0 = i := rowAt_zero hi
    -- the row's constraints: the selectors are boolean, and the addition with its carry
    have hrow : ∀ e ∈ binaryAddHiAir.constraints,
        e.eval (binaryAddHiAir.env publics inst) i = 0 :=
      fun e he => hc e he i hi
    simp only [binaryAddHiAir, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hrow
    obtain ⟨selb, selsh, e_add⟩ := hrow
    simp only [Expr.eval, Air.env, a, b, cChunks, sel_b_hi_is_ff, sel_sh3add, r, Nat.reduceAdd,
      Int.cast_pow, Int.cast_ofNat, Int.cast_one] at selb selsh e_add
    -- the range guarantees of the two chunks
    have range (j : ℕ) (hj : j < 2) : (inst.witness (2 + j) i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (cChunks j) 0 (2 ^ 16 - 1))
        (by interval_cases j <;> simp [Air.rowTerms, binaryAddHiAir]) hi (h_rank _ _))
      simp [Air.env, cChunks, rowAt_zero hi] at g
      omega
    -- its requirement is the arithmetic of `add32_bff`
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval,
      Air.env, a, b, c, cChunks, sel_b_hi_is_ff, sel_sh3add, r']
    intro _ ha hb _
    obtain ⟨hc32, hsum⟩ := add32_bff selb selsh (by linear_combination e_add)
      (range 0 (by omega)) (range 1 (by omega)) ha hb
    norm_num at hc32 hsum
    -- the operation, as the selector: `ADD` or `SH3ADD`
    have hp := (Fact.out : 2 ^ 36 < p)
    refine ⟨hc32, ?_⟩
    rcases mul_eq_zero.1 selsh with hs | hs
    · have hadd : OP_ADD ∈ aluOps := by simp [aluOps]
      simp only [hs, zero_mul, zero_add, ZMod.val_zero] at hsum ⊢
      refine (opSpec_iff (by omega) (by simp [supportedOps, aluOps])).2
        ⟨?_, ?_, opPublic_of_ne (by simp [opcodes])⟩
      · rw [(opResult_of_alu hadd).1, hsum]
        simp [aluResult, opcodes]
      · rw [(opResult_of_alu hadd).2]
        simp [cmpOps, opcodes]
    · have hsh3add : OP_SH3ADD ∈ aluOps := by simp [aluOps]
      rw [sub_eq_zero] at hs
      simp only [← hs, one_mul, sub_add_cancel, ZMod.val_one] at hsum ⊢
      refine (opSpec_iff (by omega) (by simp [supportedOps, aluOps])).2
        ⟨?_, ?_, opPublic_of_ne (by simp [opcodes])⟩
      · rw [(opResult_of_alu hsh3add).1, hsum]
        simp [aluResult, opcodes]
      · rw [(opResult_of_alu hsh3add).2]
        simp [cmpOps, opcodes]
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, binaryAddHiAir, padding, proveAdd] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    intro _
    have hp := (Fact.out : 2 ^ 36 < p)
    have hadd := opResult_of_alu (op := OP_ADD) (a := 0) (b := 0) (by simp [aluOps])
    exact (opSpec_iff (by omega) (by simp [supportedOps, aluOps])).2
      ⟨by rw [hadd.1]; simp [aluResult, opcodes], by rw [hadd.2]; simp [cmpOps, opcodes],
        opPublic_of_ne (by simp [opcodes])⟩
  · intros
    trivial

/-- BinaryAddHi: it needs `BinaryAddHiRanks` of the rank. It never uses the guarantee of its
padding term. -/
def binaryAddHiFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    FormalAir (ZMod p) channels commitment where
  air := binaryAddHiAir
  ranks := BinaryAddHiRanks
  soundness rank h := Air.soundness_of_cached_nil rfl <|
    binaryAddHiAir_soundness channels rank h_op h_range h

end Zisk
