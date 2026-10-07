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
increments by one per row; while the operation is checked by the corresponding operator.

```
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

    // Chaining constraints
    for (int i = 0; i < 2; i++) {
        (a[i]' - b[i]) * (1 - LN) === 0;
        (b[i]' - c[i]) * (1 - LN) === 0;
    }
    (pc' - pc - 1) * (1 - LN) === 0;

    // Main should follow the program
    lookup_assumes(ROM_BUS_ID, [pc, op]);

    // The operation is correct
    assumes_operation(op, a, b, c);

    // The state the segment starts from, and the one it ends in
    lookup_assumes(MAIN_STATE_BUS_ID, [pc, a, b], sel: L1);
    lookup_proves(MAIN_STATE_BUS_ID, [pc + 1, b, c], mul: LN);
}
```
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

/-! ## Main's state bus

A run of a program is split into segments, one per Main instance. The state passed from one
segment to the next is the step `pc` it starts at and the operands `a`, `b` of that step:

```
[pc, a[0], a[1], b[0], b[1]]
```

Every Main instance pulls the state it starts from and pushes the state it ends in; the system
pushes the initial state and pulls the final one with global terms, built from the public
inputs. A message on the bus means that the state is reachable: running the program from the
public inputs `a_in = (publics 0, publics 1)` and `b_in = (publics 2, publics 3)` gives the
operands `a`, `b` at step `pc`.
-/

section
variable {p : ℕ}

/-- Running `program` from inputs `a`, `b`: the operands of step `i`. Step `i` computes
`c = (program i)(a, b)` and passes `(b, c)` on as the operands of step `i + 1`. -/
def operands (program : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | i + 1 => ((operands program a b i).2,
      opResult (program i) (operands program a b i).1 (operands program a b i).2)

/-- The result of step `i` of `program` run from inputs `a`, `b`. -/
def run (program : ℕ → ℕ) (a b i : ℕ) : ℕ := (operands program a b (i + 1)).2

/-- The state `[pc, a0, a1, b0, b1]` is reachable: running `program` from the inputs `A`, `B`
gives the operands `(a0, a1)`, `(b0, b1)` at step `pc`. -/
def Reachable (program : ℕ → ℕ) (A B : ℕ) (pc a0 a1 b0 b1 : ZMod p) : Prop :=
  (limbs a0 a1, limbs b0 b1) = operands program A B pc.val

/-- Messages `[pc, a0, a1, b0, b1]`: reachable states of the run of `program` from the public
inputs `a_in = (publics 0, publics 1)` and `b_in = (publics 2, publics 3)`. -/
def mainStateChannel (program : ℕ → ℕ) : Channel (ZMod p) where
  name := "main state"
  arity := 5
  Guarantees publics v := Reachable program (limbs (publics 0) (publics 1))
    (limbs (publics 2) (publics 3)) v[0] v[1] v[2] v[3] v[4]

/-- The rank of a state: its step `pc`. -/
def mainStateRank (msg : Array (ZMod p)) : ℕ := (msg[0]?.getD 0).val

/-! ### Pulling and pushing states -/

/-- What a pull of a state lets its AIR assume, on a row where its selector is 1: the state is
reachable. -/
theorem pullMainState_guarantees {program : ℕ → ℕ} {channels : Channels (ZMod p)}
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw)
    {pc a0 a1 b0 b1 sel : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((lookupAssumes MAIN_STATE_BUS_ID [pc, a0, a1, b0, b1] sel).eval env i
      ).Guarantees (channels MAIN_STATE_BUS_ID) publics)
    (hsel : sel.eval env i = 1) :
    Reachable program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3))
      (pc.eval env i) (a0.eval env i) (a1.eval env i) (b0.eval env i) (b1.eval env i) := by
  rw [h_state] at g
  simpa [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, mainStateChannel,
    Interaction.msgVector, Interaction.SameSize, hsel] using g

/-- A pull whose selector is 0 or 1 adds no requirement. -/
theorem pullMainState_requirements {program : ℕ → ℕ} {channels : Channels (ZMod p)}
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw)
    {pc a0 a1 b0 b1 sel : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (hsel : sel.eval env i = 0 ∨ sel.eval env i = 1) :
    ((lookupAssumes MAIN_STATE_BUS_ID [pc, a0, a1, b0, b1] sel).eval env i
      ).Requirements (channels MAIN_STATE_BUS_ID) publics := by
  rw [h_state]
  intro _ hne h0
  simp only [BusTerm.eval, BusKind.sign, lookupAssumes] at hne h0
  rcases hsel with h | h <;> simp_all

/-- What a push of a state must establish, on a row where its multiplicity is not 0: the
state is reachable. -/
theorem pushMainState_requirements {program : ℕ → ℕ} {channels : Channels (ZMod p)}
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw)
    {pc a0 a1 b0 b1 mul : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (h : mul.eval env i ≠ 0 →
      Reachable program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3))
        (pc.eval env i) (a0.eval env i) (a1.eval env i) (b0.eval env i) (b1.eval env i)) :
    ((lookupProves MAIN_STATE_BUS_ID [pc, a0, a1, b0, b1] mul).eval env i
      ).Requirements (channels MAIN_STATE_BUS_ID) publics := by
  rw [h_state]
  intro _ _ h0
  simp only [BusTerm.eval, BusKind.sign, lookupProves] at h0
  simp only [mainStateChannel, Interaction.msgVector, BusTerm.eval]
  exact h (by simpa using h0)

end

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
/-- `(pc' - pc - 1) * (1 - LN) === 0` -/
def pcStep : Expr := .sub (.mul (.sub (.sub pc' pc) (.const 1)) (.sub (.const 1) LN)) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, op])` -/
def readRom : BusTerm := romLookup pc op

/-- `assumes_operation(op, a, b, c)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1]

/-- `lookup_assumes(MAIN_STATE_BUS_ID, [pc, a, b], sel: L1)` -/
def pullStart : BusTerm :=
  lookupAssumes MAIN_STATE_BUS_ID [pc, a 0, a 1, b 0, b 1] L1

/-- `lookup_proves(MAIN_STATE_BUS_ID, [pc + 1, b, c], mul: LN)` -/
def pushEnd : BusTerm :=
  lookupProves MAIN_STATE_BUS_ID [.add pc (.const 1), b 0, b 1, c 0, c 1] LN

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
  constraints := [chainA 0, chainB 0, chainA 1, chainB 1, pcStep]
  busTerms := [
    rangeCheck (aChunks 0) 0 (2 ^ 16 - 1), rangeCheck (bChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 1) 0 (2 ^ 16 - 1), rangeCheck (bChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 2) 0 (2 ^ 16 - 1), rangeCheck (bChunks 2) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 3) 0 (2 ^ 16 - 1), rangeCheck (bChunks 3) 0 (2 ^ 16 - 1),
    readRom, assumeOp, pullStart, pushEnd ]

/-! ## Reading the AIR's expressions on a row -/

namespace Main

variable {N : ℕ} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
theorem eval_pc (hi : i < N) : pc.eval ((mainAir N).env inst) i = pcVal inst i := by
  simp [pc, pcVal, Air.env, mainAir, rowAt_zero hi]

omit [Fact (2 ^ 36 < p)] in
theorem eval_a (hi : i < N) (k : ℕ) : (a k).eval ((mainAir N).env inst) i = aVal inst i k := by
  simp only [a, aChunks, aVal, Expr.eval, Air.env, mainAir, rowAt_zero hi]
  rw [show 1 + (2 * k + 1) = 2 + 2 * k by omega]
  norm_num

omit [Fact (2 ^ 36 < p)] in
theorem eval_b (hi : i < N) (k : ℕ) : (b k).eval ((mainAir N).env inst) i = bVal inst i k := by
  simp only [b, bChunks, bVal, Expr.eval, Air.env, mainAir, rowAt_zero hi]
  rw [show 5 + (2 * k + 1) = 6 + 2 * k by omega]
  norm_num

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
theorem eval_c (hi : i < N) (k : ℕ) : (c k).eval ((mainAir N).env inst) i = cVal inst i k := by
  simp [c, cVal, Air.env, mainAir, rowAt_zero hi]

omit [Fact (2 ^ 36 < p)] in
/-- `L1` is 1 on the first row and 0 on the others. -/
theorem eval_L1 (hi : i < N) :
    L1.eval ((mainAir N).env inst) i = if i = 0 then 1 else 0 := by
  simp [L1, Air.env, mainAir, rowAt_zero hi]

omit [Fact (2 ^ 36 < p)] in
/-- `LN` is 1 on the last row and 0 on the others. -/
theorem eval_LN (hi : i < N) :
    LN.eval ((mainAir N).env inst) i = if i = N - 1 then 1 else 0 := by
  by_cases h : i + 1 < N
  · have r : rowAt N i 1 = i + 1 := rowAt_of_lt h
    simp [LN, Air.env, mainAir, r, show i ≠ N - 1 by omega]
  · have hi' : i = N - 1 := by omega
    subst hi'
    have r : rowAt N (N - 1) 1 = 0 := rowAt_last_one (by omega)
    simp [LN, Air.env, mainAir, r]

end Main

/-! ## What an instance establishes -/

open Main in
/-- What an instance of Main establishes about its rows, when the ROM bus means the ROM of
`program`, which has `size` steps. -/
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
  /-- The program counter increments by one per row. -/
  pcStep : ∀ i, i + 1 < N → pcVal inst (i + 1) = pcVal inst i + 1
  /-- Every row runs a step of the program, the one its program counter points to. -/
  ops : ∀ i < N, (pcVal inst i).val < size ∧ opVal inst i = (program (pcVal inst i).val : ZMod p)

/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
16-bit range bus and the ROM bus. -/
theorem mainSpec_of (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw)
    (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
    (hg : (mainAir N).Guarantees channels [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      inst) :
    MainSpec N program size inst := by
  open Main in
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
    change Interaction.Guarantees (channels OPERATION_BUS_ID) _ _ at g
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
  · -- the program counter increments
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

/-! ## Following the program -/

section
open Main
variable {N : ℕ} {program : ℕ → ℕ} {size : ℕ} {inst : Instance (ZMod p)}

/-- A row of Main whose operation is a modelled op code `o` computes `opResult o`. -/
theorem MainSpec.step (spec : MainSpec N program size inst) {i : ℕ} (hi : i < N) {o : ℕ}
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

/-- One more than a step of the program, as a field element: no wrap-around. -/
theorem val_add_one_of_lt {x : ZMod p} (hx : x.val < 2 ^ 32) : (x + 1).val = x.val + 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

/-- The program counter does not wrap around: row `i` is `i` steps after row 0. -/
theorem MainSpec.pc_val (spec : MainSpec N program size inst) (hsize : size ≤ 2 ^ 32) :
    ∀ i < N, (pcVal inst i).val = (pcVal inst 0).val + i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [spec.pcStep i hi, val_add_one_of_lt (by have := (spec.ops i (by omega)).1; omega),
      ih (by omega)]
    omega

/-- From a reachable state on the first row, every row's operands are those of the run. -/
theorem MainSpec.reachable (spec : MainSpec N program size inst) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    {A B : ℕ}
    (hstart : (limbs (aVal inst 0 0) (aVal inst 0 1), limbs (bVal inst 0 0) (bVal inst 0 1)) =
      operands program A B (pcVal inst 0).val) :
    ∀ i < N, (limbs (aVal inst i 0) (aVal inst i 1), limbs (bVal inst i 0) (bVal inst i 1)) =
      operands program A B ((pcVal inst 0).val + i) := by
  intro i
  induction i with
  | zero => intro _; simpa using hstart
  | succ i ih =>
    intro hi
    obtain ⟨ha0, hb0⟩ := spec.chain i hi 0 (by omega)
    obtain ⟨ha1, hb1⟩ := spec.chain i hi 1 (by omega)
    have hops := spec.ops i (by omega)
    have hstep := spec.step (by omega) hops.2 (hprog _ hops.1)
    rw [spec.pc_val hsize i (by omega)] at hstep
    rw [ha0, ha1, hb0, hb1, ← Nat.add_assoc, operands, ← ih (by omega), hstep]

/-- From a reachable state on the first row, the state after the last row is reachable. -/
theorem MainSpec.reachable_end (spec : MainSpec N program size inst) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (hN : 0 < N) {A B : ℕ}
    (hstart : (limbs (aVal inst 0 0) (aVal inst 0 1), limbs (bVal inst 0 0) (bVal inst 0 1)) =
      operands program A B (pcVal inst 0).val) :
    (limbs (bVal inst (N - 1) 0) (bVal inst (N - 1) 1),
      limbs (cVal inst (N - 1) 0) (cVal inst (N - 1) 1)) =
      operands program A B (pcVal inst (N - 1) + 1).val := by
  have hops := spec.ops (N - 1) (by omega)
  have hstep := spec.step (by omega) hops.2 (hprog _ hops.1)
  rw [val_add_one_of_lt (by omega), operands, hstep, spec.pc_val hsize (N - 1) (by omega),
    ← spec.reachable hsize hprog hstart (N - 1) (by omega)]

end

/-! ## Soundness -/

namespace Main

variable {N : ℕ} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The rank of the state Main pulls on row `i`: its program counter. -/
theorem mainStateRank_pullStart (hi : i < N) :
    mainStateRank (pullStart.eval ((mainAir N).env inst) i).msg = (pcVal inst i).val := by
  simp [mainStateRank, pullStart, BusTerm.eval, eval_pc hi]

omit [Fact (2 ^ 36 < p)] in
/-- The rank of the state Main pushes on row `i`: one more than its program counter. -/
theorem mainStateRank_pushEnd (hi : i < N) :
    mainStateRank (pushEnd.eval ((mainAir N).env inst) i).msg = (pcVal inst i + 1).val := by
  simp [mainStateRank, pushEnd, BusTerm.eval, Expr.eval, eval_pc hi]

end Main

omit [Fact (2 ^ 36 < p)] in
open Main in
/-- Every interaction of Main on the state bus is its start pull or its end push, on some row. -/
theorem mainAir_mem_state {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (mainAir N).interactions inst) (h_bus : x.busId = MAIN_STATE_BUS_ID) :
    ∃ i < N, x = pullStart.eval ((mainAir N).env inst) i ∨
      x = pushEnd.eval ((mainAir N).env inst) i := by
  simp only [Air.interactions, Air.rowInteractions, Air.instanceInteractions, Air.rowTerms,
    Air.instanceTerms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter] at hx
  rcases hx with ⟨i, hi, t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, hscope⟩, rfl⟩
  · refine ⟨i, hi, ?_⟩
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | (exfalso
         simp [BusTerm.eval, readRom, assumeOp] at h_bus
         first
           | exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
           | simp [MAIN_STATE_BUS_ID, ROM_BUS_ID, OPERATION_BUS_ID] at h_bus)
  · simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [readRom, assumeOp, pullStart, pushEnd]

open Main in
/-- Main is sound in every system that gives the operation bus, the 16-bit range bus, the ROM
bus and the state bus their meanings, for a program of at most 2³² steps that only uses the
operations modelled so far. -/
theorem mainAir_soundness (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw)
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw)
    (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND) :
    (mainAir N).Soundness channels
      [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
      (MainSpec N program size) := by
  have spec_of (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
      (hg : (mainAir N).Guarantees channels
        [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID] inst) :
      MainSpec N program size inst :=
    mainSpec_of N program size channels h_op h_range h_rom inst hc (hg.mono (by simp))
  apply Air.soundness_of_rows
  · intro inst hc hg i hi x hx
    have hi : i < N := hi
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the range checks, the ROM lookup and the operation are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    · exact romLookup_requirements h_rom _ _ _ _
    · show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
      rw [h_op]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign, assumeOp] at hne
    · -- the start pull has selector 0 or 1
      exact pullMainState_requirements h_state (by rw [eval_L1 hi]; split <;> simp)
    · -- the end push, on the last row: the state after the segment is reachable
      apply pushMainState_requirements h_state
      intro hLN
      rw [eval_LN hi] at hLN
      have hl : i = N - 1 := by by_contra h; simp [h] at hLN
      subst hl
      have hN : 0 < N := by omega
      have spec := spec_of inst hc hg
      -- the state the segment started from is reachable
      have g := pullMainState_guarantees h_state (Air.guarantees_of_rowTerm hg (t := pullStart)
        (by simp [Air.rowTerms, mainAir, pullStart]) (by simp [pullStart]) (i := 0) hN)
        (by rw [eval_L1 hN]; simp)
      simp only [Reachable, eval_pc hN, eval_a hN, eval_b hN] at g
      simp only [Reachable, Expr.eval, eval_pc hi, eval_b hi, eval_c hi]
      simpa using spec.reachable_end hsize hprog hN g
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, mainAir, readRom, assumeOp, pullStart,
      pushEnd] at hx
  · exact spec_of

open Main in
/-- Main relies on the range, operation, ROM and state buses, and adds requirements to the
state bus only, which is its state bus: within an instance, the state it pushes is at a later
step than the one it pulls. -/
def mainFormal (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw)
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw)
    (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N program size
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
  soundness := mainAir_soundness N program size channels h_op h_range h_rom h_state hsize hprog
  requirementBuses := [MAIN_STATE_BUS_ID]
  requirementBuses_complete := by
    intro inst _ x hx h_bus
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, _, hx⟩ | hx
    · simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
      obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
      simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (exact rangeCheck_requirements h_range _ _ _)
      · exact romLookup_requirements h_rom _ _ _ _
      · show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
        rw [h_op]
        intro _ hne
        simp [BusTerm.eval, BusKind.sign, assumeOp] at hne
      all_goals simp [BusTerm.eval, pullStart, pushEnd] at h_bus
    · simp [Air.instanceInteractions, Air.instanceTerms, mainAir, readRom, assumeOp, pullStart,
        pushEnd] at hx
  stateBuses := [MAIN_STATE_BUS_ID]
  stateBuses_relied := by simp
  rank _ msg := mainStateRank msg
  rank_lt := by
    intro inst hc hg x hx y hy hx_bus hy_bus hx_pull hy_zero hy_pull
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_bus hy_bus
    have hp := (Fact.out : 2 ^ 36 < p)
    have h_range_ne : rangeBusId 0 (2 ^ 16 - 1) ≠ MAIN_STATE_BUS_ID :=
      rangeBusId_ne_of_lt (by decide) _ _
    have spec := mainSpec_of N program size channels h_op h_range h_rom inst hc (hg.mono (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      rcases hb with rfl | rfl | rfl
      · exact ⟨.inl rfl, h_range_ne⟩
      · exact ⟨.inr (.inl rfl), by simp [OPERATION_BUS_ID, MAIN_STATE_BUS_ID]⟩
      · exact ⟨.inr (.inr (.inl rfl)), by simp [ROM_BUS_ID, MAIN_STATE_BUS_ID]⟩))
    have one_ne : (1 : ZMod p) ≠ -1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    -- the pull is the start pull, on the first row
    obtain ⟨i, hi, rfl | rfl⟩ := mainAir_mem_state hx hx_bus
    swap
    · exfalso
      simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, eval_LN hi] at hx_pull
      split at hx_pull <;> simp_all
    simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, eval_L1 hi] at hx_pull
    have hi0 : i = 0 := by by_contra h; simp [h] at hx_pull
    subst hi0
    -- the push is the end push, on the last row
    obtain ⟨j, hj, rfl | rfl⟩ := mainAir_mem_state hy hy_bus
    · exfalso
      simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, eval_L1 hj]
        at hy_zero hy_pull
      split at hy_zero <;> simp_all
    simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, eval_LN hj] at hy_zero
    have hjN : j = N - 1 := by by_contra h; simp [h] at hy_zero
    subst hjN
    -- and the program counter is one step further for each row in between
    rw [mainStateRank_pullStart hi, mainStateRank_pushEnd hj,
      val_add_one_of_lt (by have := (spec.ops (N - 1) hj).1; omega), spec.pc_val hsize (N - 1) hj]
    omega

end PilLean.Examples.Zisk
