import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Std.RangeTable
import Zisk.OperationBus
import PilLean.Utils.ZMod

/-!
# BinaryAddHi

64-bit additions whose operands and result fit in 32 bits: on the bus, the high limbs of `a`, `b`
and `c` are 0, and only the low limb of the sum is materialized, as two 16-bit chunks.

Every row proves one addition `a + b = c` with no carry out of the low limb, so an addition whose
sum reaches 2³² has no witness here. The AIR does not range-check `a` and `b`, so what it proves
is conditional: if they are below 2³², `c` is their sum, and it is below 2³² as well.

## Differences from ZisK

ZisK's PIL is `binary_add_hi.pil`.

* One operation per row (`lanes_x_row = 1`) and no `SH3ADD` lanes (`sh3add_x_row = 0`): every row
  proves `ADD`. Binary proves `SH3ADD` instead.
* No `sel_b_hi_is_ff`: ZisK also proves additions where `b` is sign-extended negative (high limb
  `0xFFFF_FFFF`) and the low limb carries. Here the high limb of `b` is always 0.
* `N = 2²²`, where ZisK's default is `2²¹`.
* A column `cout`, which no constraint or bus term uses yet.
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
/-- Witness column `b`: the low 32-bit limb of the second operand; its high limb is 0. -/
def b : Expr := .witness 1 0
/-- Witness column `c_chunks[j]`, `j < 2`: the `j`-th 16-bit chunk of the sum, so that the sum is
`c_chunks[0] + 2¹⁶·c_chunks[1]`. -/
def cChunks (j : ℕ) : Expr := .witness (2 + j) 0
/-- Witness column `cout`: not used by any constraint or bus term yet. -/
def cout : Expr := .witness 4 0
/-- `c = c_chunks[1]·2¹⁶ + c_chunks[0]`: the low 32-bit limb of the sum; its high limb is 0. -/
def c : Expr := .add (.mul (cChunks (1)) (.const (2 ^ 16))) (cChunks (0))

/-- `proves_operation(op: OP_ADD, a: [a, 0], b: [b, 0], c: [c, 0])` -/
def proveAdd : BusTerm :=
  provesOperation (.const OP_ADD) [a, 0] [b, 0] [c, 0]

/-- `assumes_padding_operation(op: OP_ADD, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_ADD) (paddingSize := .airval 0)

end BinaryAddHi

open BinaryAddHi in
/-- BinaryAddHi, as data: its 5 witness columns, its air value `padding_size`, its constraint
`a + b - c_chunks[1]·2¹⁶ - c_chunks[0] === 0` and its bus terms, transcribed from ZisK's PIL
`binary_add_hi.pil` with the differences of the module docstring. -/
def binaryAddHiAir : Air where
  name := "BinaryAddHi"
  N := 2 ^ 22
  witness := ["a", "b", "c_chunks[0]", "c_chunks[1]", "cout"]
  airvals := ["padding_size"]
  constraints := [
    .sub (.sub (.add a b) (.mul (cChunks 1) (.const (2 ^ 16)))) (cChunks 0)
  ]
  busTerms := [
    rangeCheck (cChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (cChunks 1) 0 (2 ^ 16 - 1),
    proveAdd,
    padding ]

/-- The arithmetic of one row: if two 32-bit values add up, in the field, to two 16-bit chunks
recombined, the addition does not carry: the recombined chunks are below 2³² and are exactly the
sum. -/
lemma add32 {a b cl ch: ZMod p}
    (e : a + b = ch * 2 ^ 16 + cl)
    (rcl : cl.val < 2 ^ 16) (rch : ch.val < 2 ^ 16)
    (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (ch * 2 ^ 16 + cl).val < 2 ^ 32 ∧
      (ch * 2 ^ 16 + cl).val = a.val + b.val := by
  have hp := (Fact.out : 2 ^ 36 < p)
  -- every element is the image of its value
  have cast (x : ZMod p) : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  -- the equation holds on the values, since neither side reaches `p`
  have n0 : a.val + b.val = ch.val * 2 ^ 16 + cl.val := by
    refine natCast_inj (p := p) (m := a.val + b.val) (n := ch.val * 2 ^ 16 + cl.val)
      (by omega) (by omega) ?_
    push_cast
    rw [← cast a, ← cast b, ← cast ch, ← cast cl]
    linear_combination e
  -- the result is its chunks recombined
  have v0 : (ch * 2 ^ 16 + cl).val = ch.val * 2 ^ 16 + cl.val := by
    rw [cast ch, cast cl]
    rw [show ((ch.val : ZMod p) * 2 ^ 16 + cl.val) = ((ch.val * 2 ^ 16 + cl.val : ℕ) : ZMod p) by
      push_cast; ring]
    rw [val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
  simp only [v0]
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
    -- the row's constraint
    have hrow : ∀ e ∈ binaryAddHiAir.constraints,
        e.eval (binaryAddHiAir.env publics inst) i = 0 :=
      fun e he => hc e he i hi
    simp only [binaryAddHiAir, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hrow
    have e0 := hrow
    simp only [Expr.eval, Air.env, a, b, cChunks, r, Nat.reduceAdd, Int.cast_pow,
      Int.cast_ofNat, sub_eq_zero] at e0
    -- the range guarantees of the two chunks
    have range (j : ℕ) (hj : j < 2) : (inst.witness (2 + j) i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (cChunks j) 0 (2 ^ 16 - 1))
        (by interval_cases j <;> simp [Air.rowTerms, binaryAddHiAir]) hi (h_rank _ _))
      simp [Air.env, cChunks, rowAt_zero hi] at g
      omega
    -- its requirement is the arithmetic of `add32`
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval,
      Air.env, a, b, c, cChunks, r']
    intro _ ha hb
    have := add32 (a := inst.witness 0 i) (b := inst.witness 1 i) (by linear_combination e0)
      (range 0 (by omega)) (range 1 (by omega)) ha hb
    norm_num at this ⊢
    have hp := (Fact.out : 2 ^ 36 < p)
    have hadd : OP_ADD ∈ aluOps := by simp [aluOps]
    refine ⟨this.1, (opSpec_iff (by omega) (by simp [supportedOps, aluOps])).2
      ⟨?_, ?_, opPublic_of_ne (by simp [opcodes])⟩⟩
    · rw [(opResult_of_alu hadd).1]
      simp [aluResult, opcodes, limbs, this.2]
      omega
    · rw [(opResult_of_alu hadd).2]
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
