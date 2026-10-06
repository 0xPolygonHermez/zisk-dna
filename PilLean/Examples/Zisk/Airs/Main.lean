import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Zisk.OperationChannel
import PilLean.Examples.Utils.ZMod

/-!
# Main

A simplified ZisK Main: each row asks for one operation `c = op(a, b)` on 64-bit values.
The operand limbs are built from range-checked 16-bit chunks, so they are 32-bit by
construction, and the operation is assumed on the operation bus.

```
airtemplate Main(const int N) {
    col witness op;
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

    col fixed LN = [0, 0..., 1]
    for (int i = 0; i < 2; i++) {
        (a[i]' - b[i]) * (1 - LN) === 0;
        (b[i]' - c[i]) * (1 - LN) === 0;
    }

    assumes_operation(op, a, b, c);
}
```
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

namespace Main

/-! Witness columns, in declaration order: `op` (0), `a_chunks` (1–4), `b_chunks` (5–8),
`c` (9, 10). Fixed columns: `LN` (0). -/

def op : Expr := .witness 0 0
def aChunks (j : ℕ) : Expr := .witness (1 + j) 0
def bChunks (j : ℕ) : Expr := .witness (5 + j) 0
def c (i : ℕ) : Expr := .witness (9 + i) 0

/-- `a_chunks[j]'`: the next row. -/
def aChunks' (j : ℕ) : Expr := .witness (1 + j) 1
/-- `b_chunks[j]'`: the next row. -/
def bChunks' (j : ℕ) : Expr := .witness (5 + j) 1

/-- `col fixed LN = [0, 0..., 1]`: 1 on the last row only. -/
def LN : Expr := .fixed 0 0

/-- `a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i]` -/
def a (i : ℕ) : Expr := .add (.mul (aChunks (2 * i + 1)) (.const (2 ^ 16))) (aChunks (2 * i))
/-- `b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i]` -/
def b (i : ℕ) : Expr := .add (.mul (bChunks (2 * i + 1)) (.const (2 ^ 16))) (bChunks (2 * i))
/-- `a[i]' = a_chunks[2*i + 1]' * 2**16 + a_chunks[2*i]` -/
def a' (i : ℕ) : Expr := .add (.mul (aChunks' (2 * i + 1)) (.const (2 ^ 16))) (aChunks' (2 * i))
/-- `b[i]' = b_chunks[2*i + 1]' * 2**16 + b_chunks[2*i]` -/
def b' (i : ℕ) : Expr := .add (.mul (bChunks' (2 * i + 1)) (.const (2 ^ 16))) (bChunks' (2 * i))

/-- `(a[i]' - b[i]) * (1 - LN) === 0` -/
def chainA (i : ℕ) : Expr := .sub (.mul (.sub (a' i) (b i)) (.sub (.const 1) LN)) (.const 0)
/-- `(b[i]' - c[i]) * (1 - LN) === 0` -/
def chainB (i : ℕ) : Expr := .sub (.mul (.sub (b' i) (c i)) (.sub (.const 1) LN)) (.const 0)

/-- `assumes_operation(op, a, b, c)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1]

/-! Values on a row of an instance. -/

variable {F : Type} [CommRing F]

/-- The operation on row `i`. -/
def opVal (inst : Instance F) (i : ℕ) : F := inst.witness 0 i
/-- Operand limb `a[k]` on row `i`, its two chunks recombined. -/
def aVal (inst : Instance F) (i k : ℕ) : F :=
  inst.witness (2 + 2 * k) i * 2 ^ 16 + inst.witness (1 + 2 * k) i
/-- Operand limb `b[k]` on row `i`, its two chunks recombined. -/
def bVal (inst : Instance F) (i k : ℕ) : F :=
  inst.witness (6 + 2 * k) i * 2 ^ 16 + inst.witness (5 + 2 * k) i
/-- Result limb `c[k]` on row `i`. -/
def cVal (inst : Instance F) (i k : ℕ) : F := inst.witness (9 + k) i

end Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

open Main in
def mainAir (N : ℕ) : Air where
  name := "Main"
  N := N
  witness := ["op", "a_chunks[0]", "a_chunks[1]", "a_chunks[2]", "a_chunks[3]", "b_chunks[0]",
    "b_chunks[1]", "b_chunks[2]", "b_chunks[3]", "c[0]", "c[1]"]
  fixed := [{ name := "LN", value := fun r => if r + 1 = N then 1 else 0 }]
  constraints := [chainA 0, chainB 0, chainA 1, chainB 1]
  busTerms := [
    rangeCheck (aChunks 0) 0 (2 ^ 16 - 1), rangeCheck (bChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 1) 0 (2 ^ 16 - 1), rangeCheck (bChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 2) 0 (2 ^ 16 - 1), rangeCheck (bChunks 2) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 3) 0 (2 ^ 16 - 1), rangeCheck (bChunks 3) 0 (2 ^ 16 - 1),
    assumeOp ]

open Main in

def mainSpec (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  (∀ i < N,
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      OpSpec (opVal inst i) (limbs (aVal inst i 0) (aVal inst i 1))
        (limbs (bVal inst i 0) (bVal inst i 1)) (limbs (cVal inst i 0) (cVal inst i 1)) 0) ∧
  (∀ i, i + 1 < N → ∀ k < 2, aVal inst (i + 1) k = bVal inst i k ∧ bVal inst (i + 1) k = cVal inst i k)

/-- Main is sound in every system that gives the operation bus and the 16-bit range
bus their meanings. -/
theorem mainAir_soundness (N : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    (mainAir N).Soundness channels [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID]
      (mainSpec N) := by
  open Main in
  apply Air.soundness_of_rows
  · -- every interaction is a pull, with no requirement
    intro inst _ _ i _ x hx
    simp [Air.rowInteractions, Air.rowTerms, mainAir, assumeOp] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    show Interaction.Requirements (channels OPERATION_BUS_ID) _
    rw [h_op]
    intro _ hne
    simp [BusTerm.eval, BusKind.sign] at hne
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, mainAir, assumeOp] at hx
  · intro inst hc hg
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · -- each row: the operation's guarantee
      have hi' : i < (mainAir N).N := hi
      have r : rowAt N i 0 = i := rowAt_zero hi
      -- the chunks are 16-bit
      have range (col : ℕ) (h1 : 1 ≤ col) (h9 : col < 9) :
          (inst.witness col i).val < 2 ^ 16 := by
        have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
          (t := rangeCheck (.col col) 0 (2 ^ 16 - 1))
          (by interval_cases col <;> simp [Air.rowTerms, mainAir, aChunks, bChunks])
          (by simp) hi')
        simp [Expr.eval, Air.env, mainAir, r] at g
        omega
      -- so every operand limb, built from two chunks, is 32-bit
      have operand (lo hi : ℕ) (hlo : 1 ≤ lo ∧ lo < 9) (hhi : 1 ≤ hi ∧ hi < 9) :
          (inst.witness hi i * 2 ^ 16 + inst.witness lo i).val < 2 ^ 32 := by
        have := range lo hlo.1 hlo.2
        have := range hi hhi.1 hhi.2
        rw [val_chunks (range lo hlo.1 hlo.2) (range hi hhi.1 hhi.2)]
        omega
      have o0 := operand 1 2 (by omega) (by omega)
      have o1 := operand 3 4 (by omega) (by omega)
      have o2 := operand 5 6 (by omega) (by omega)
      have o3 := operand 7 8 (by omega) (by omega)
      -- and the operation's guarantee is the spec
      have g := Air.guarantees_of_rowTerm hg (t := assumeOp)
        (by simp [Air.rowTerms, mainAir, assumeOp]) (by simp [assumeOp]) hi'
      change Interaction.Guarantees (channels OPERATION_BUS_ID) _ at g
      rw [h_op] at g
      simp [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, operation,
        assumeOp, op, a, b, c, aChunks, bChunks, Interaction.msgVector, Interaction.SameSize,
        Expr.eval, Air.env, mainAir, r] at g
      simp only [opVal, aVal, bVal, cVal]
      norm_num at o0 o1 o2 o3 ⊢
      exact g o0 o1 o2 o3
    · -- consecutive rows: the constraints, off the last row
      have hi0 : i < N := by omega
      have r0 : rowAt N i 0 = i := rowAt_zero hi0
      have r1 : rowAt N i 1 = i + 1 := rowAt_of_lt hi
      have hrow : ∀ e ∈ (mainAir N).constraints, e.eval ((mainAir N).env inst) i = 0 :=
        fun e he => hc e he i hi0
      simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hrow
      obtain ⟨ea0, eb0, ea1, eb1⟩ := hrow
      have hlast : ¬ i + 1 = N := by omega
      simp [chainA, chainB, Expr.eval, Air.env, a', b', b, c, aChunks', bChunks', bChunks, LN,
        r0, r1, hlast, sub_eq_zero] at ea0 eb0 ea1 eb1
      intro k hk
      interval_cases k <;> simp [aVal, bVal, cVal] <;> constructor <;>
        first | linear_combination ea0 | linear_combination eb0 | linear_combination ea1 |
          linear_combination eb1

/-- Main relies on both buses and adds requirements to neither. -/
def mainFormal (N : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := mainSpec N
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID]
  soundness := mainAir_soundness N channels h_op h_range
  requirementBuses := []
  requirementBuses_complete := by
    intro inst _ x hx _
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, _, hx⟩ | hx
    · simp [Air.rowInteractions, Air.rowTerms, mainAir, Main.assumeOp] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (exact rangeCheck_requirements h_range _ _ _)
      show Interaction.Requirements (channels OPERATION_BUS_ID) _
      rw [h_op]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign] at hne
    · simp [Air.instanceInteractions, Air.instanceTerms, mainAir, Main.assumeOp] at hx

end PilLean.Examples.Zisk
