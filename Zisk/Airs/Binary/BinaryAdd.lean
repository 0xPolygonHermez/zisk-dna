import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Std.RangeTable
import Zisk.OperationChannel
import PilLean.Utils.ZMod

/-!
# BinaryAdd

64-bit additions, in two 32-bit limbs chained by a carry.

Every row proves one addition. The AIR does not range-check `a` and `b`, so what it proves is
conditional: if the operand limbs are below 2³², the result limbs encode the sum modulo 2⁶⁴.

## Differences from ZisK

* `RC = 2`, one operation per row (`lanes_x_row = 1`) and no `SH3ADD` lanes (`sh3add_x_row = 0`):
  every row proves `ADD`. Binary proves `SH3ADD` instead.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

namespace BinaryAdd

/-! Witness columns, in declaration order. -/

/-- Witness column `a[i]`: the `i`-th 32-bit limb of the first operand. -/
def a (i : ℕ) : Expr := .witness i 0
/-- Witness column `b[i]`: the `i`-th 32-bit limb of the second operand. -/
def b (i : ℕ) : Expr := .witness (2 + i) 0
/-- Witness column `c_chunks[j]`: the `j`-th 16-bit chunk of the sum, so that limb `i` of the sum is
`c_chunks[2i] + 2¹⁶·c_chunks[2i+1]`. -/
def cChunks (j : ℕ) : Expr := .witness (4 + j) 0
/-- Witness column `cout[i]`: the carry out of the addition of limb `i`. -/
def cout (i : ℕ) : Expr := .witness (8 + i) 0
/-- `c[i] = c_chunks[2i+1]·2¹⁶ + c_chunks[2i]`: the `i`-th 32-bit limb of the sum. -/
def c (i : ℕ) : Expr := .add (.mul (cChunks (i * 2 + 1)) (.const (2 ^ 16))) (cChunks (i * 2))

/-- `proves_operation(op: OP_ADD, a:, b:, c:)` -/
def proveAdd : BusTerm :=
  provesOperation (.const OP_ADD) [a 0, a 1] [b 0, b 1] [c 0, c 1]

/-- `assumes_padding_operation(op: OP_ADD, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_ADD) (paddingSize := .airval 0)

end BinaryAdd

open BinaryAdd in
/-- BinaryAdd, as data: its 10 witness columns, its air value `padding_size`, its constraints and
its bus terms, transcribed from ZisK's PIL in `pil/binary_add.pil`. -/
def binaryAddAir : Air where
  name := "BinaryAdd"
  N := 2 ^ 21
  witness := ["a[0]", "a[1]", "b[0]", "b[1]", "c_chunks[0]", "c_chunks[1]", "c_chunks[2]",
    "c_chunks[3]", "cout[0]", "cout[1]"]
  airvals := ["padding_size"]
  constraints := [
    .sub (.mul (cout 0) (.sub (.const 1) (cout 0))) (.const 0),
    .sub (.add (a 0) (b 0))
      (.add (.add (.mul (cout 0) (.const (2 ^ 32))) (.mul (cChunks 1) (.const (2 ^ 16))))
        (cChunks 0)),
    .sub (.mul (cout 1) (.sub (.const 1) (cout 1))) (.const 0),
    .sub (.add (.add (a 1) (b 1)) (cout 0))
      (.add (.add (.mul (cout 1) (.const (2 ^ 32))) (.mul (cChunks 3) (.const (2 ^ 16))))
        (cChunks 2)) ]
  busTerms := [
    rangeCheck (cChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (cChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (cChunks 2) 0 (2 ^ 16 - 1),
    rangeCheck (cChunks 3) 0 (2 ^ 16 - 1),
    proveAdd,
    padding ]

/-- The arithmetic of one row: two limb additions with a carry chain, over 16-bit chunks, add
modulo 2⁶⁴. -/
theorem add64 {a0 a1 b0 b1 l0 h0 l1 h1 k0 k1 : ZMod p}
    (hk0 : k0 * (1 - k0) = 0) (hk1 : k1 * (1 - k1) = 0)
    (e0 : a0 + b0 = k0 * 2 ^ 32 + h0 * 2 ^ 16 + l0)
    (e1 : a1 + b1 + k0 = k1 * 2 ^ 32 + h1 * 2 ^ 16 + l1)
    (rl0 : l0.val < 2 ^ 16) (rh0 : h0.val < 2 ^ 16) (rl1 : l1.val < 2 ^ 16)
    (rh1 : h1.val < 2 ^ 16)
    (ha0 : a0.val < 2 ^ 32) (ha1 : a1.val < 2 ^ 32) (hb0 : b0.val < 2 ^ 32)
    (hb1 : b1.val < 2 ^ 32) :
    (h0 * 2 ^ 16 + l0).val < 2 ^ 32 ∧ (h1 * 2 ^ 16 + l1).val < 2 ^ 32 ∧
      limbs (h0 * 2 ^ 16 + l0) (h1 * 2 ^ 16 + l1) = (limbs a0 a1 + limbs b0 b1) % 2 ^ 64 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have bk0 := val_le_one_of_bool hk0
  have bk1 := val_le_one_of_bool hk1
  -- every element is the image of its value
  have cast (x : ZMod p) : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  -- the limb equations hold on the values, since neither side reaches `p`
  have n0 : a0.val + b0.val = k0.val * 2 ^ 32 + h0.val * 2 ^ 16 + l0.val := by
    refine natCast_inj (p := p) (m := a0.val + b0.val) (n := k0.val * 2 ^ 32 + h0.val * 2 ^ 16 + l0.val)
      (by omega) (by omega) ?_
    push_cast
    rw [← cast a0, ← cast b0, ← cast k0, ← cast h0, ← cast l0]
    linear_combination e0
  have n1 : a1.val + b1.val + k0.val = k1.val * 2 ^ 32 + h1.val * 2 ^ 16 + l1.val := by
    refine natCast_inj (p := p) (m := a1.val + b1.val + k0.val)
      (n := k1.val * 2 ^ 32 + h1.val * 2 ^ 16 + l1.val) (by omega) (by omega) ?_
    push_cast
    rw [← cast a1, ← cast b1, ← cast k0, ← cast k1, ← cast h1, ← cast l1]
    linear_combination e1
  -- the result limbs are their chunks recombined
  have v0 : (h0 * 2 ^ 16 + l0).val = h0.val * 2 ^ 16 + l0.val := by
    rw [cast h0, cast l0]
    rw [show ((h0.val : ZMod p) * 2 ^ 16 + l0.val) = ((h0.val * 2 ^ 16 + l0.val : ℕ) : ZMod p) by
      push_cast; ring]
    rw [val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
  have v1 : (h1 * 2 ^ 16 + l1).val = h1.val * 2 ^ 16 + l1.val := by
    rw [cast h1, cast l1]
    rw [show ((h1.val : ZMod p) * 2 ^ 16 + l1.val) = ((h1.val * 2 ^ 16 + l1.val : ℕ) : ZMod p) by
      push_cast; ring]
    rw [val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      ZMod.val_natCast_of_lt (by omega)]
  simp only [limbs, v0, v1]
  omega

/-- BinaryAdd is sound in every system that gives the operation bus and the 16-bit range bus
their meanings. -/
theorem binaryAddAir_soundness (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    binaryAddAir.Soundness channels [rangeBusId 0 (2 ^ 16 - 1)] fun _ _ => True := by
  open BinaryAdd in
  apply Air.soundness_of_rows
  · intro publics inst hc hg i hi x hx
    have r : rowAt (2 ^ 21) i 0 = i := rowAt_zero hi
    have r' : rowAt 2097152 i 0 = i := rowAt_zero hi
    -- the row's constraints
    have hrow : ∀ e ∈ binaryAddAir.constraints, e.eval (binaryAddAir.env publics inst) i = 0 :=
      fun e he => hc e he i hi
    simp only [binaryAddAir, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hrow
    obtain ⟨k0b, e0, k1b, e1⟩ := hrow
    simp only [Expr.eval, Air.env, a, b, cChunks, cout, r, Nat.reduceAdd, Int.cast_pow,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero, sub_zero, sub_eq_zero] at k0b e0 k1b e1
    -- the range guarantees of the four chunks
    have range (j : ℕ) (hj : j < 4) : (inst.witness (4 + j) i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (cChunks j) 0 (2 ^ 16 - 1))
        (by interval_cases j <;> simp [Air.rowTerms, binaryAddAir]) (by simp) hi)
      simp [Air.env, cChunks, rowAt_zero hi] at g
      omega
    simp [Air.rowInteractions, Air.rowTerms, binaryAddAir, padding, proveAdd] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    -- the range checks are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    -- the addition: its requirement is the arithmetic of `add64`
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval,
      Air.env, a, b, c, cChunks, r']
    intro _ ha0 ha1 hb0 hb1
    have := add64 k0b k1b e0 e1 (range 0 (by omega)) (range 1 (by omega)) (range 2 (by omega))
      (range 3 (by omega)) ha0 ha1 hb0 hb1
    norm_num at this ⊢
    have hp := (Fact.out : 2 ^ 36 < p)
    have hadd : OP_ADD ∈ aluOps := by simp [aluOps]
    refine ⟨this.1, this.2.1, (opSpec_iff (by omega) (by simp [modelledOps, aluOps])).2
      ⟨?_, ?_, opPublic_of_ne (by simp [opcodes])⟩⟩
    · rw [this.2.2, (opResult_of_alu hadd).1]; simp [aluResult, opcodes]
    · rw [(opResult_of_alu hadd).2]; simp [cmpOps, opcodes]
  · intro _ inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, binaryAddAir, padding, proveAdd] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    intro _
    have hp := (Fact.out : 2 ^ 36 < p)
    have hadd := opResult_of_alu (op := OP_ADD) (a := 0) (b := 0) (by simp [aluOps])
    exact (opSpec_iff (by omega) (by simp [modelledOps, aluOps])).2
      ⟨by rw [hadd.1]; simp [aluResult, opcodes], by rw [hadd.2]; simp [cmpOps, opcodes],
        opPublic_of_ne (by simp [opcodes])⟩
  · intros
    trivial

/-- BinaryAdd relies on the range bus only: it does not use the guarantee of its padding term.
It adds requirements to the operation bus only: its range checks are pulls. -/
def binaryAddFormal (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    FormalAir (ZMod p) channels where
  air := binaryAddAir
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1)]
  soundness := binaryAddAir_soundness channels h_op h_range
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ _ inst _ i _
    simp only [binaryAddAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    all_goals simp [BinaryAdd.proveAdd, BinaryAdd.padding] at hQ)

end Zisk
