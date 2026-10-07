import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Zisk.OperationChannel
import PilLean.Examples.Zisk.Airs.Rom
import PilLean.Examples.Utils.ZMod

/-!
# Main

A simplified ZisK Main: row `i` runs one step of a program, an operation `c = op(a, b)` on
64-bit values. The operation comes from the ROM, looked up by the program counter `pc`, which
starts at 0 and increments by one per row. The operand limbs are built from range-checked
16-bit chunks, so they are 32-bit by construction, and the operation is assumed on the
operation bus. Each row passes its `b` and `c` on as the next row's `a` and `b`. The public
inputs are the first row's operands and the last row's result.

```
public a_in[2];
public b_in[2];
public c_out[2];

airtemplate Main(const int N) {
    col witness op;
    col witness a_chunks[4], b_chunks[4];
    col witness c[2];
    col witness pc;
    for (int j = 0; j < 4; j++) {
        range_check(a_chunks[j], 0, 2**16 - 1);
        range_check(b_chunks[j], 0, 2**16 - 1);
    }

    const expr a[2], b[2];
    for (int i = 0; i < 2; i++) {
        a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i];
        b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i];
    }

    col fixed L1 = [1, 0...];
    const expr LN = L1';

    // Input/Output constraints
    for (int i = 0; i < 2; i++) {
        L1 * (a[i] - a_in[i]) === 0;
        L1 * (b[i] - b_in[i]) === 0;
        LN * (c[i] - c_out[i]) === 0;
    }

    // Chaining constraints
    for (int i = 0; i < 2; i++) {
        (a[i]' - b[i]) * (1 - LN) === 0;
        (b[i]' - c[i]) * (1 - LN) === 0;
    }

    // Main should follow the program
    L1 * pc === 0;
    (pc' - pc - 1) * (1 - LN) === 0;
    lookup_assumes(ROM_BUS_ID, [pc, op]);

    // The operation is correct
    assumes_operation(op, a, b, c);
}
```
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

namespace Main

/-! AIR elements:
  Witness columns: `op` (0), `a_chunks` (1–4), `b_chunks` (5–8), `c` (9, 10), `pc` (11).
  Fixed columns: `L1` (0).
-/

def op : Expr := .witness 0 0
def aChunks (j : ℕ) : Expr := .witness (1 + j) 0
def bChunks (j : ℕ) : Expr := .witness (5 + j) 0
def c (i : ℕ) : Expr := .witness (9 + i) 0
def pc : Expr := .witness 11 0

/-- `a_chunks[j]'`: the next row. -/
def aChunks' (j : ℕ) : Expr := .witness (1 + j) 1
/-- `b_chunks[j]'`: the next row. -/
def bChunks' (j : ℕ) : Expr := .witness (5 + j) 1
/-- `pc'`: the next row. -/
def pc' : Expr := .witness 11 1

/-- `col fixed L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `const expr LN = L1'`: `L1` on the next row, which is 1 on the last row only. -/
def LN : Expr := .fixed 0 1

/-- `a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i]` -/
def a (i : ℕ) : Expr := .add (.mul (aChunks (2 * i + 1)) (.const (2 ^ 16))) (aChunks (2 * i))
/-- `b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i]` -/
def b (i : ℕ) : Expr := .add (.mul (bChunks (2 * i + 1)) (.const (2 ^ 16))) (bChunks (2 * i))
/-- `a[i]'` -/
def a' (i : ℕ) : Expr := .add (.mul (aChunks' (2 * i + 1)) (.const (2 ^ 16))) (aChunks' (2 * i))
/-- `b[i]'` -/
def b' (i : ℕ) : Expr := .add (.mul (bChunks' (2 * i + 1)) (.const (2 ^ 16))) (bChunks' (2 * i))

/-- `(a[i]' - b[i]) * (1 - LN) === 0` -/
def chainA (i : ℕ) : Expr := .sub (.mul (.sub (a' i) (b i)) (.sub (.const 1) LN)) (.const 0)
/-- `(b[i]' - c[i]) * (1 - LN) === 0` -/
def chainB (i : ℕ) : Expr := .sub (.mul (.sub (b' i) (c i)) (.sub (.const 1) LN)) (.const 0)
/-- `L1 * pc === 0` -/
def pcStart : Expr := .sub (.mul L1 pc) (.const 0)
/-- `(pc' - pc - 1) * (1 - LN) === 0` -/
def pcStep : Expr := .sub (.mul (.sub (.sub pc' pc) (.const 1)) (.sub (.const 1) LN)) (.const 0)
/-- `L1 * (a[i] - a_in[i]) === 0` -/
def inputA (i : ℕ) : Expr := .sub (.mul L1 (.sub (a i) (.pub i))) (.const 0)
/-- `L1 * (b[i] - b_in[i]) === 0` -/
def inputB (i : ℕ) : Expr := .sub (.mul L1 (.sub (b i) (.pub (2 + i)))) (.const 0)
/-- `LN * (c[i] - c_out[i]) === 0` -/
def outputC (i : ℕ) : Expr := .sub (.mul LN (.sub (c i) (.pub (4 + i)))) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, op])` -/
def readRom : BusTerm := romLookup pc op

/-- `assumes_operation(op, a, b, c)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1]

/-! Values on a row of an instance. -/

variable {F : Type} [CommRing F]

/-- The operation on row `i`. -/
def opVal (inst : Instance F) (i : ℕ) : F := inst.witness 0 i
/-- The program counter on row `i`. -/
def pcVal (inst : Instance F) (i : ℕ) : F := inst.witness 11 i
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
    "b_chunks[1]", "b_chunks[2]", "b_chunks[3]", "c[0]", "c[1]", "pc"]
  fixed := [{ name := "L1", value := fun r => if r = 0 then 1 else 0 }]
  constraints := [inputA 0, inputB 0, outputC 0, inputA 1, inputB 1, outputC 1,
    chainA 0, chainB 0, chainA 1, chainB 1, pcStart, pcStep]
  busTerms := [
    rangeCheck (aChunks 0) 0 (2 ^ 16 - 1), rangeCheck (bChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 1) 0 (2 ^ 16 - 1), rangeCheck (bChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 2) 0 (2 ^ 16 - 1), rangeCheck (bChunks 2) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 3) 0 (2 ^ 16 - 1), rangeCheck (bChunks 3) 0 (2 ^ 16 - 1),
    readRom, assumeOp ]

open Main in
/-- What an instance of Main establishes, when the ROM bus means the ROM of `program`, which has
`size` steps. -/
structure MainSpec (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (inst : Instance (ZMod p)) : Prop where
  /-- Every row gets what `OpSpec` says about its operation. -/
  rows : ∀ i < N,
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      OpSpec (opVal inst i) (limbs (aVal inst i 0) (aVal inst i 1))
        (limbs (bVal inst i 0) (bVal inst i 1)) (limbs (cVal inst i 0) (cVal inst i 1))
  /-- Every row but the last passes its `b` on as the next row's `a`, and its `c` as the next
  row's `b`. -/
  chain : ∀ i, i + 1 < N → ∀ k < 2,
    aVal inst (i + 1) k = bVal inst i k ∧ bVal inst (i + 1) k = cVal inst i k
  /-- The program counter starts at 0. -/
  pcStart : 0 < N → pcVal inst 0 = 0
  /-- The program counter increments by one per row. -/
  pcStep : ∀ i, i + 1 < N → pcVal inst (i + 1) = pcVal inst i + 1
  /-- Every row runs a step of the program, the one its program counter points to. -/
  ops : ∀ i < N, (pcVal inst i).val < size ∧ opVal inst i = (program (pcVal inst i).val : ZMod p)
  /-- The first row's operands are the public inputs `a_in`, `b_in`. -/
  inputs : 0 < N → ∀ k < 2, aVal inst 0 k = inst.publics k ∧ bVal inst 0 k = inst.publics (2 + k)
  /-- The last row's result is the public input `c_out`. -/
  output : 0 < N → ∀ k < 2, cVal inst (N - 1) k = inst.publics (4 + k)

/-- Main is sound in every system that gives the operation bus, the 16-bit range bus and the ROM
bus their meanings. -/
theorem mainAir_soundness (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw) :
    (mainAir N).Soundness channels [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      (MainSpec N program size) := by
  open Main in
  apply Air.soundness_of_rows
  · -- every interaction is a pull, with no requirement
    intro inst _ _ i _ x hx
    simp [Air.rowInteractions, Air.rowTerms, mainAir, readRom, assumeOp] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    any_goals (exact romLookup_requirements h_rom _ _ _ _)
    show Interaction.Requirements (channels OPERATION_BUS_ID) _
    rw [h_op]
    intro _ hne
    simp [BusTerm.eval, BusKind.sign] at hne
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, mainAir, readRom, assumeOp] at hx
  · intro inst hc hg
    -- each constraint, on a row
    have holds (e : Expr) (he : e ∈ (mainAir N).constraints) {i : ℕ} (hi : i < N) :
        e.eval ((mainAir N).env inst) i = 0 := hc e he i hi
    constructor
    · -- each row: the operation's guarantee
      intro i hi
      have hi' : i < (mainAir N).N := hi
      have r : rowAt N i 0 = i := rowAt_zero hi
      -- the chunks are 16-bit
      have range (col : ℕ) (h1 : 1 ≤ col) (h9 : col < 9) :
          (inst.witness col i).val < 2 ^ 16 := by
        have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
          (t := rangeCheck (.witness col 0) 0 (2 ^ 16 - 1))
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
    · -- consecutive rows: the chain constraints, off the last row
      intro i hi
      have hi0 : i < N := by omega
      have r0 : rowAt N i 0 = i := rowAt_zero hi0
      have r1 : rowAt N i 1 = i + 1 := rowAt_of_lt hi
      have ea0 := holds (chainA 0) (by simp [mainAir]) hi0
      have eb0 := holds (chainB 0) (by simp [mainAir]) hi0
      have ea1 := holds (chainA 1) (by simp [mainAir]) hi0
      have eb1 := holds (chainB 1) (by simp [mainAir]) hi0
      simp [chainA, chainB, Expr.eval, Air.env, mainAir, a', b', b, c, aChunks', bChunks',
        bChunks, LN, r0, r1, sub_eq_zero] at ea0 eb0 ea1 eb1
      intro k hk
      interval_cases k <;> simp [aVal, bVal, cVal] <;> constructor <;>
        first | linear_combination ea0 | linear_combination eb0 | linear_combination ea1 |
          linear_combination eb1
    · -- the program counter starts at 0
      intro hN
      have r : rowAt N 0 0 = 0 := rowAt_zero hN
      have e := holds pcStart (by simp [mainAir]) hN
      simpa [pcStart, Expr.eval, Air.env, mainAir, pc, L1, r, pcVal] using e
    · -- and increments
      intro i hi
      have hi0 : i < N := by omega
      have r0 : rowAt N i 0 = i := rowAt_zero hi0
      have r1 : rowAt N i 1 = i + 1 := rowAt_of_lt hi
      have e := holds pcStep (by simp [mainAir]) hi0
      simp [pcStep, Expr.eval, Air.env, mainAir, pc, pc', LN, r0, r1] at e
      simp only [pcVal]
      linear_combination e
    · -- every row: the ROM's guarantee
      intro i hi
      have hi' : i < (mainAir N).N := hi
      have g := romLookup_guarantees h_rom (Air.guarantees_of_rowTerm hg (t := readRom)
        (by simp [Air.rowTerms, mainAir, readRom]) (by simp [readRom]) hi')
      simpa [readRom, Expr.eval, Air.env, mainAir, pc, op, rowAt_zero hi, opVal, pcVal] using g
    · -- the first row: the inputs
      intro hN k hk
      have r : rowAt N 0 0 = 0 := rowAt_zero hN
      have ea0 := holds (inputA 0) (by simp [mainAir]) hN
      have eb0 := holds (inputB 0) (by simp [mainAir]) hN
      have ea1 := holds (inputA 1) (by simp [mainAir]) hN
      have eb1 := holds (inputB 1) (by simp [mainAir]) hN
      simp [inputA, inputB, Expr.eval, Air.env, mainAir, a, b, aChunks, bChunks, L1, r,
        sub_eq_zero] at ea0 eb0 ea1 eb1
      interval_cases k <;> simp [aVal, bVal] <;> constructor <;>
        first | linear_combination ea0 | linear_combination eb0 | linear_combination ea1 |
          linear_combination eb1
    · -- the last row: the output
      intro hN k hk
      have hl : N - 1 < N := by omega
      have r : rowAt N (N - 1) 0 = N - 1 := rowAt_zero hl
      have r1 : rowAt N (N - 1) 1 = 0 := rowAt_last_one hN
      have ec0 := holds (outputC 0) (by simp [mainAir]) hl
      have ec1 := holds (outputC 1) (by simp [mainAir]) hl
      simp [outputC, Expr.eval, Air.env, mainAir, c, LN, r, r1, sub_eq_zero] at ec0 ec1
      interval_cases k <;> simp [cVal] <;> first | linear_combination ec0 | linear_combination ec1

/-- Main relies on the three buses and adds requirements to none. -/
def mainFormal (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N program size
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID]
  soundness := mainAir_soundness N program size channels h_op h_range h_rom
  requirementBuses := []
  requirementBuses_complete := by
    intro inst _ x hx _
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, _, hx⟩ | hx
    · simp [Air.rowInteractions, Air.rowTerms, mainAir, Main.readRom, Main.assumeOp] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (exact rangeCheck_requirements h_range _ _ _)
      any_goals (exact romLookup_requirements h_rom _ _ _ _)
      show Interaction.Requirements (channels OPERATION_BUS_ID) _
      rw [h_op]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign] at hne
    · simp [Air.instanceInteractions, Air.instanceTerms, mainAir, Main.readRom,
        Main.assumeOp] at hx

open Main in
/-- A row of Main whose operation is a modelled op code `o` computes `opResult o`. -/
theorem MainSpec.step {N : ℕ} {program : ℕ → ℕ} {size : ℕ} {inst : Instance (ZMod p)}
    (spec : MainSpec N program size inst) {i : ℕ} (hi : i < N) {o : ℕ}
    (hop : opVal inst i = (o : ZMod p)) (hvalid : o = OP_ADD ∨ o = OP_XOR ∨ o = OP_AND) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      opResult o (limbs (aVal inst i 0) (aVal inst i 1)) (limbs (bVal inst i 0) (bVal inst i 1)) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hp' : OP_XOR < p := by simp [OP_XOR]; omega
  have h := (spec.rows i hi).2.2
  rw [hop] at h
  rcases hvalid with rfl | rfl | rfl
  · rw [opSpec_add] at h
    simpa [opResult] using h
  · rw [opSpec_xor hp'] at h
    simpa [opResult, OP_ADD, OP_XOR] using h
  · rw [opSpec_and hp'] at h
    simpa [opResult, OP_ADD, OP_XOR, OP_AND] using h

end PilLean.Examples.Zisk
