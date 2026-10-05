import Mathlib.Tactic.IntervalCases
import PilLean.Examples.Add64.Channels

/-!
# A consumer of additions

A stand-in for ZisK's Main: each row holds an addition `c = a + b` of 64-bit values in two
32-bit limbs. The operand limbs are built from range-checked 16-bit chunks, so they are 32-bit
by construction, and the addition is assumed on the operation bus. The AIR has no constraints:
what it knows about `c` comes entirely from the bus.

```
airtemplate Consumer(const int N) {
    col witness a_chunks[4], b_chunks[4];
    col witness c[2];
    for (int j = 0; j < 4; j++) {
        range_check(a_chunks[j], 0, 2**16 - 1);
        range_check(b_chunks[j], 0, 2**16 - 1);
    }

    const expr a[2], b[2];
    for (int i = 0; i < 2; i++) {
        a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i];
        b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i];
    }
    assumes_operation(OP_ADD, a, b, c);
}
```
-/

namespace PilLean.Examples.Add64

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

namespace Consumer

/-! Witness columns, in declaration order. -/

def aChunks (j : ℕ) : Expr := .col j
def bChunks (j : ℕ) : Expr := .col (4 + j)
def c (i : ℕ) : Expr := .col (8 + i)

/-- `a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i]` -/
def a (i : ℕ) : Expr := .add (.mul (aChunks (2 * i + 1)) (.const (2 ^ 16))) (aChunks (2 * i))
/-- `b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i]` -/
def b (i : ℕ) : Expr := .add (.mul (bChunks (2 * i + 1)) (.const (2 ^ 16))) (bChunks (2 * i))

/-- `assumes_operation(OP_ADD, a, b, c)` -/
def assumeAdd : BusTerm :=
  assumesOperation (.const OP_ADD) [a 0, a 1] [b 0, b 1] [c 0, c 1]

end Consumer

open Consumer in
def consumerAir (N : ℕ) : Air where
  name := "Consumer"
  N := N
  witness := ["a_chunks[0]", "a_chunks[1]", "a_chunks[2]", "a_chunks[3]", "b_chunks[0]",
    "b_chunks[1]", "b_chunks[2]", "b_chunks[3]", "c[0]", "c[1]"]
  busTerms := [
    rangeCheck (aChunks 0) 0 (2 ^ 16 - 1), rangeCheck (bChunks 0) 0 (2 ^ 16 - 1), rangeCheck (aChunks 1) 0 (2 ^ 16 - 1), rangeCheck (bChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 2) 0 (2 ^ 16 - 1), rangeCheck (bChunks 2) 0 (2 ^ 16 - 1), rangeCheck (aChunks 3) 0 (2 ^ 16 - 1), rangeCheck (bChunks 3) 0 (2 ^ 16 - 1),
    assumeAdd ]

/-- On every row, `c` is `a + b` modulo 2⁶⁴, in 32-bit limbs, where each operand limb is built
from its two chunks. -/
def consumerSpec (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  ∀ i < N,
    (inst.witness 8 i).val < 2 ^ 32 ∧ (inst.witness 9 i).val < 2 ^ 32 ∧
      limbs (inst.witness 8 i) (inst.witness 9 i) =
        (limbs (inst.witness 1 i * 2 ^ 16 + inst.witness 0 i)
            (inst.witness 3 i * 2 ^ 16 + inst.witness 2 i) +
          limbs (inst.witness 5 i * 2 ^ 16 + inst.witness 4 i)
            (inst.witness 7 i * 2 ^ 16 + inst.witness 6 i)) % 2 ^ 64

open Consumer in
theorem consumerAir_soundness (N : ℕ) :
    (consumerAir N).Soundness (channels (p := p)) [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID]
      (consumerSpec N) := by
  apply Air.soundness_of_rows
  · -- every interaction is a pull, with no requirement
    intro inst _ _ i _ x hx
    simp [Air.rowInteractions, Air.rowTerms, consumerAir, assumeAdd] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro _ hne; simp [BusTerm.eval, BusKind.sign] at hne)
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, consumerAir, assumeAdd] at hx
  · intro inst _ hg i hi
    have hi' : i < (consumerAir N).N := hi
    have r : rowAt N i 0 = i := rowAt_zero hi
    -- the chunks are 16-bit
    have range (col : ℕ) (hcol : col < 8) : (inst.witness col i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees (channels_range _ _) (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (.col col) 0 (2 ^ 16 - 1))
        (by interval_cases col <;> simp [Air.rowTerms, consumerAir, aChunks, bChunks])
        (by simp) hi')
      simp [Expr.eval, Air.env, consumerAir, r] at g
      omega
    -- so every operand limb, built from two chunks, is 32-bit
    have operand (lo hi : ℕ) (hlo : lo < 8) (hhi : hi < 8) :
        (inst.witness hi i * 2 ^ 16 + inst.witness lo i).val < 2 ^ 32 := by
      have := range lo hlo
      have := range hi hhi
      rw [val_chunks (range lo hlo) (range hi hhi)]
      omega
    have o0 := operand 0 1 (by omega) (by omega)
    have o1 := operand 2 3 (by omega) (by omega)
    have o2 := operand 4 5 (by omega) (by omega)
    have o3 := operand 6 7 (by omega) (by omega)
    -- and the operation's guarantee gives the sum
    have g := Air.guarantees_of_rowTerm hg (t := assumeAdd)
      (by simp [Air.rowTerms, consumerAir, assumeAdd]) (by simp [assumeAdd]) hi'
    change Interaction.Guarantees (channels OPERATION_BUS_ID) _ at g
    rw [channels_operation] at g
    simp [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, operation,
      assumeAdd, a, b, c, aChunks, bChunks, Interaction.msgVector, Interaction.SameSize,
      Expr.eval, Air.env, consumerAir, r] at g
    norm_num at o0 o1 o2 o3 ⊢
    exact g o0 o1 o2 o3

/-- The consumer relies on both buses and adds requirements to neither. -/
def consumerFormal (N : ℕ) : FormalAir (ZMod p) channels where
  air := consumerAir N
  Spec := consumerSpec N
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID]
  soundness := consumerAir_soundness N
  requirementBuses := []
  requirementBuses_complete := by
    intro inst _ x hx _
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, _, hx⟩ | hx
    · simp [Air.rowInteractions, Air.rowTerms, consumerAir,
        Consumer.assumeAdd] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro _ hne; simp [BusTerm.eval, BusKind.sign] at hne)
    · simp [Air.instanceInteractions, Air.instanceTerms, consumerAir,
        Consumer.assumeAdd] at hx

end PilLean.Examples.Add64
