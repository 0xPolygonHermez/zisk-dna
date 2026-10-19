import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Fixed
import Zisk.OperationChannel
import Zisk.Airs.Rom
import PilLean.Utils.ZMod

/-!
# Main

A simplified ZisK Main: row `i` runs one instruction of a program, an operation `c = op(a, b)`
on 64-bit values, and moves to the next instruction.

```
airtemplate Main(const int N) {
    col fixed SEGMENT_STEP = [0..(N-1)];
    const expr SEGMENT_L1 = get_L1();
    const expr SEGMENT_LAST = SEGMENT_L1';

    airval main_segment;
    const expr STEP = main_segment * N + SEGMENT_STEP;
    range_check(main_segment, 0, 2**16 - 1);

    col witness op;
    col witness a_chunks[4], b_chunks[4];
    col witness c[2];
    col witness pc;
    col witness flag, set_pc, jmp_offset1, jmp_offset2;
    for (int j = 0; j < 4; j++) {
        range_check(a_chunks[j], 0, 2**16 - 1);
        range_check(b_chunks[j], 0, 2**16 - 1);
    }

    const expr a[2], b[2];
    for (int i = 0; i < 2; i++) {
        a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i];
        b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i];
    }

    // Operands chaining rule
    for (int i = 0; i < 2; i++) {
        (a[i]' - b[i]) * (1 - SEGMENT_LAST) === 0;
        (b[i]' - c[i]) * (1 - SEGMENT_LAST) === 0;
    }

    // Control flow
    flag * (1 - flag) === 0;
    set_pc * (1 - set_pc) === 0;

    // Mutually exclusive: either a branch is taken, or a computed jump is performed, or neither.
    flag * set_pc === 0;

    // A computed jump cannot happen if a branch is taken.
    set_pc * c[1] === 0;

    const expr next_pc = set_pc * (c[0] + jmp_offset1) + (1 - set_pc) * (pc + jmp_offset2)
                         + flag * (jmp_offset1 - jmp_offset2);
    (pc' - next_pc) * (1 - SEGMENT_LAST) === 0;

    // Main follows the program, and the operation is correct
    lookup_assumes(ROM_BUS_ID, [pc, op, jmp_offset1, jmp_offset2, set_pc]);
    assumes_operation(op, a, b, c, flag);

    // The state the segment starts from, and the one it ends in
    lookup_assumes(MAIN_STATE_BUS_ID, [STEP, pc, a, b], sel: SEGMENT_L1);
    lookup_proves(MAIN_STATE_BUS_ID, [STEP + 1, next_pc, b, c], mul: SEGMENT_LAST);
}
```
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-! ## The machine

What Main runs: a state is the program counter and the operands of the next instruction. A step
runs the instruction at `pc` and moves to the next one, as Main's constraints do. The program
counter is a field element, as in ZisK.
-/

section
variable {p : ℕ}

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

/-- A state of the machine: the program counter, and the operands of the instruction it points
to. -/
@[ext] structure State (p : ℕ) where
  pc : ZMod p
  a : ℕ
  b : ℕ

/-- The next program counter`. -/
def nextPc (ins : Instr) (pc : ZMod p) (c flag : ℕ) : ZMod p :=
  ins.setPcVal * (((c % 2 ^ 32 : ℕ) : ZMod p) + (ins.jmp1 : ZMod p)) +
    (1 - ins.setPcVal) * (pc + (ins.jmp2 : ZMod p)) +
    (flag : ZMod p) * ((ins.jmp1 : ZMod p) - (ins.jmp2 : ZMod p))

/-- One step: run the instruction at `pc` on the operands `a`, `b`, and pass `(b, c)` on to the
next instruction. -/
def State.step (prog : Program) (s : State p) : State p :=
  let ins := prog.at s.pc
  let c := opResult ins.op s.a s.b
  ⟨nextPc ins s.pc c (opFlag ins.op s.a s.b), s.b, c⟩

/-- The state `[step, pc, a0, a1, b0, b1]` is reachable: running `prog` from `BOOT_ADDR` with
operands `A`, `B` for `step` steps gives `pc` and the operands `(a0, a1)`, `(b0, b1)`. -/
def Reachable (prog : Program) (A B : ℕ) (step pc a0 a1 b0 b1 : ZMod p) : Prop :=
  (State.step prog)^[step.val] ⟨(BOOT_ADDR : ZMod p), A, B⟩ = ⟨pc, limbs a0 a1, limbs b0 b1⟩

/-- Messages `[step, pc, a0, a1, b0, b1]`: reachable states of the run of `prog` from the public
inputs `a_in = (publics 0, publics 1)` and `b_in = (publics 2, publics 3)`. -/
def mainStateChannel (prog : Program) : Channel (ZMod p) where
  name := "main state"
  arity := 6
  Predicate publics v := Reachable prog (limbs (publics 0) (publics 1))
    (limbs (publics 2) (publics 3)) v[0] v[1] v[2] v[3] v[4] v[5]

/-- The rank of a state: its step. -/
def mainStateRank (msg : Array (ZMod p)) : ℕ := (msg[0]?.getD 0).val

end

namespace Main

/-! AIR elements:
  Witness columns: `op` (0), `a_chunks` (1–4), `b_chunks` (5–8), `c` (9, 10), `pc` (11), `flag`
  (12), `set_pc` (13), `jmp_offset1` (14), `jmp_offset2` (15).
  Fixed columns: `SEGMENT_L1` (0), `SEGMENT_STEP` (1). Air values: `main_segment` (0).
-/

def op : Expr := .witness 0 0
def aChunks (j : ℕ) : Expr := .witness (1 + j) 0
def bChunks (j : ℕ) : Expr := .witness (5 + j) 0
def c (i : ℕ) : Expr := .witness (9 + i) 0
def pc : Expr := .witness 11 0
def flag : Expr := .witness 12 0
def setPc : Expr := .witness 13 0
def jmp1 : Expr := .witness 14 0
def jmp2 : Expr := .witness 15 0

/-- `a_chunks[j]'`: the next row. -/
def aChunks' (j : ℕ) : Expr := .witness (1 + j) 1
/-- `b_chunks[j]'`: the next row. -/
def bChunks' (j : ℕ) : Expr := .witness (5 + j) 1
/-- `pc'`: the next row. -/
def pc' : Expr := .witness 11 1

/-- `SEGMENT_L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `SEGMENT_LAST = SEGMENT_L1'`: 1 on the last row only. -/
def LN : Expr := .fixed 0 1
/-- `SEGMENT_STEP = [0..(N-1)]`: the row. -/
def segStep : Expr := .fixed 1 0
/-- `main_segment` -/
def segment : Expr := .airval 0

/-- `STEP = main_segment * N + SEGMENT_STEP`: the step of the whole run. -/
def step (N : ℕ) : Expr := .add (.mul segment (.const N)) segStep

/-- `a[i] = a_chunks[2*i + 1] * 2**16 + a_chunks[2*i]` -/
def a (i : ℕ) : Expr := .add (.mul (aChunks (2 * i + 1)) (.const (2 ^ 16))) (aChunks (2 * i))
/-- `b[i] = b_chunks[2*i + 1] * 2**16 + b_chunks[2*i]` -/
def b (i : ℕ) : Expr := .add (.mul (bChunks (2 * i + 1)) (.const (2 ^ 16))) (bChunks (2 * i))
/-- `a[i]'` -/
def a' (i : ℕ) : Expr := .add (.mul (aChunks' (2 * i + 1)) (.const (2 ^ 16))) (aChunks' (2 * i))
/-- `b[i]'` -/
def b' (i : ℕ) : Expr := .add (.mul (bChunks' (2 * i + 1)) (.const (2 ^ 16))) (bChunks' (2 * i))

/-- `next_pc = set_pc * (c[0] + jmp_offset1) + (1 - set_pc) * (pc + jmp_offset2) +
flag * (jmp_offset1 - jmp_offset2)` -/
def nextPc : Expr :=
  .add (.add (.mul setPc (.add (c 0) jmp1)) (.mul (.sub (.const 1) setPc) (.add pc jmp2)))
    (.mul flag (.sub jmp1 jmp2))

/-- `(a[i]' - b[i]) * (1 - SEGMENT_LAST) === 0` -/
def chainA (i : ℕ) : Expr := .sub (.mul (.sub (a' i) (b i)) (.sub (.const 1) LN)) (.const 0)
/-- `(b[i]' - c[i]) * (1 - SEGMENT_LAST) === 0` -/
def chainB (i : ℕ) : Expr := .sub (.mul (.sub (b' i) (c i)) (.sub (.const 1) LN)) (.const 0)
/-- `(pc' - next_pc) * (1 - SEGMENT_LAST) === 0` -/
def pcNext : Expr := .sub (.mul (.sub pc' nextPc) (.sub (.const 1) LN)) (.const 0)
/-- `flag * (1 - flag) === 0` -/
def flagBool : Expr := .sub (.mul flag (.sub (.const 1) flag)) (.const 0)
/-- `set_pc * (1 - set_pc) === 0` -/
def setPcBool : Expr := .sub (.mul setPc (.sub (.const 1) setPc)) (.const 0)
/-- `flag * set_pc === 0` -/
def flagSetPc : Expr := .sub (.mul flag setPc) (.const 0)
/-- `set_pc * c[1] === 0` -/
def setPcC1 : Expr := .sub (.mul setPc (c 1)) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, op, jmp_offset1, jmp_offset2, set_pc])` -/
def readRom : BusTerm := romLookup pc op jmp1 jmp2 setPc

/-- `assumes_operation(op, a, b, c, flag)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1] flag

/-- `lookup_assumes(MAIN_STATE_BUS_ID, [STEP, pc, a, b], sel: SEGMENT_L1)` -/
def pullStart (N : ℕ) : BusTerm :=
  lookupAssumes MAIN_STATE_BUS_ID [step N, pc, a 0, a 1, b 0, b 1] L1

/-- `lookup_proves(MAIN_STATE_BUS_ID, [STEP + 1, next_pc, b, c], mul: SEGMENT_LAST)` -/
def pushEnd (N : ℕ) : BusTerm :=
  lookupProves MAIN_STATE_BUS_ID [.add (step N) (.const 1), nextPc, b 0, b 1, c 0, c 1] LN

/-! Values on a row of an instance. -/

variable {F : Type} [CommRing F]

/-- The operation on row `i`. -/
def opVal (inst : Instance F) (i : ℕ) : F := inst.witness 0 i
/-- The program counter on row `i`. -/
def pcVal (inst : Instance F) (i : ℕ) : F := inst.witness 11 i
/-- The flag on row `i`. -/
def flagVal (inst : Instance F) (i : ℕ) : F := inst.witness 12 i
/-- `set_pc` on row `i`. -/
def setPcVal (inst : Instance F) (i : ℕ) : F := inst.witness 13 i
/-- `jmp_offset1` on row `i`. -/
def jmp1Val (inst : Instance F) (i : ℕ) : F := inst.witness 14 i
/-- `jmp_offset2` on row `i`. -/
def jmp2Val (inst : Instance F) (i : ℕ) : F := inst.witness 15 i
/-- Operand limb `a[k]` on row `i`, its two chunks recombined. -/
def aVal (inst : Instance F) (i k : ℕ) : F :=
  inst.witness (2 + 2 * k) i * 2 ^ 16 + inst.witness (1 + 2 * k) i
/-- Operand limb `b[k]` on row `i`, its two chunks recombined. -/
def bVal (inst : Instance F) (i k : ℕ) : F :=
  inst.witness (6 + 2 * k) i * 2 ^ 16 + inst.witness (5 + 2 * k) i
/-- Result limb `c[k]` on row `i`. -/
def cVal (inst : Instance F) (i k : ℕ) : F := inst.witness (9 + k) i
/-- `next_pc` on row `i`. -/
def nextPcVal (inst : Instance F) (i : ℕ) : F :=
  setPcVal inst i * (cVal inst i 0 + jmp1Val inst i) +
    (1 - setPcVal inst i) * (pcVal inst i + jmp2Val inst i) +
    flagVal inst i * (jmp1Val inst i - jmp2Val inst i)
/-- `STEP` on row `i`. -/
def stepVal (N : ℕ) (inst : Instance F) (i : ℕ) : F := inst.airval 0 * N + i

end Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

open Main in
def mainAir (N : ℕ) : Air where
  name := "Main"
  N := N
  witness := ["op", "a_chunks[0]", "a_chunks[1]", "a_chunks[2]", "a_chunks[3]", "b_chunks[0]",
    "b_chunks[1]", "b_chunks[2]", "b_chunks[3]", "c[0]", "c[1]", "pc", "flag", "set_pc",
    "jmp_offset1", "jmp_offset2"]
  fixed := [firstRow, { name := "SEGMENT_STEP", value := fun r => r }]
  airvals := ["main_segment"]
  constraints := [chainA 0, chainB 0, chainA 1, chainB 1, pcNext, flagBool, setPcBool, flagSetPc,
    setPcC1]
  busTerms := [
    rangeCheck (aChunks 0) 0 (2 ^ 16 - 1), rangeCheck (bChunks 0) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 1) 0 (2 ^ 16 - 1), rangeCheck (bChunks 1) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 2) 0 (2 ^ 16 - 1), rangeCheck (bChunks 2) 0 (2 ^ 16 - 1),
    rangeCheck (aChunks 3) 0 (2 ^ 16 - 1), rangeCheck (bChunks 3) 0 (2 ^ 16 - 1),
    rangeCheck segment 0 (2 ^ 16 - 1),
    readRom, assumeOp, pullStart N, pushEnd N ]

/-! ## What an instance establishes -/

open Main in
/-- What an instance of Main establishes about its rows, when the ROM bus means the ROM of
`prog`. -/
structure MainSpec (N : ℕ) (prog : Program) (inst : Instance (ZMod p)) : Prop where
  /-- Every row gets what `OpSpec` and `OpFlag` say about its operation. -/
  rows : ∀ i < N,
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      OpSpec (opVal inst i) (limbs (aVal inst i 0) (aVal inst i 1))
        (limbs (bVal inst i 0) (bVal inst i 1)) (limbs (cVal inst i 0) (cVal inst i 1)) ∧
      OpFlag (opVal inst i) (flagVal inst i)
  /-- Every row but the last passes its `b` on as the next row's `a`, and its `c` as the next
  row's `b`. -/
  chain : ∀ i, i + 1 < N → ∀ k < 2,
    aVal inst (i + 1) k = bVal inst i k ∧ bVal inst (i + 1) k = cVal inst i k
  /-- Every row but the last moves to the next `pc`. -/
  pcNext : ∀ i, i + 1 < N → pcVal inst (i + 1) = nextPcVal inst i
  /-- Every row runs an instruction of the program, the one at its program counter. -/
  rom : ∀ i < N, ∃ r < prog.size, pcVal inst i = (prog.addr r : ZMod p) ∧
    opVal inst i = ((prog.instr r).op : ZMod p) ∧
    jmp1Val inst i = ((prog.instr r).jmp1 : ZMod p) ∧
    jmp2Val inst i = ((prog.instr r).jmp2 : ZMod p) ∧ setPcVal inst i = (prog.instr r).setPcVal
  /-- A computed jump reads only the low limb of `c`. -/
  setPcC1 : ∀ i < N, setPcVal inst i * cVal inst i 1 = 0
  /-- The segment is a 16-bit number. -/
  segment : 0 < N → (inst.airval 0).val < 2 ^ 16

/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
16-bit range bus and the ROM bus. -/
theorem mainSpec_of (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
    (hg : (mainAir N).Guarantees channels [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      inst) :
    MainSpec N prog inst := by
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
      assumeOp, op, a, b, c, flag, aChunks, bChunks, Interaction.msgVector, Interaction.SameSize,
      Expr.eval, Air.env, mainAir, r] at g
    simp only [opVal, aVal, bVal, cVal, flagVal]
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
    simp [chainA, chainB, Expr.eval, Air.env, mainAir, firstRow, a', b', b, c, aChunks', bChunks',
      bChunks, LN, r0, r1, sub_eq_zero] at ea0 eb0 ea1 eb1
    intro k hk
    interval_cases k <;> simp [aVal, bVal, cVal] <;> constructor <;>
      first | linear_combination ea0 | linear_combination eb0 | linear_combination ea1 |
        linear_combination eb1
  · -- consecutive rows: the program counter moves to the next instruction
    intro i hi
    have hi0 : i < N := by omega
    have r0 : rowAt N i 0 = i := rowAt_zero hi0
    have r1 : rowAt N i 1 = i + 1 := rowAt_of_lt hi
    have e := holds pcNext (by simp [mainAir]) hi0
    simp [Main.pcNext, Main.nextPc, Expr.eval, Air.env, mainAir, firstRow, pc, pc', c, flag,
      setPc, jmp1, jmp2, LN, r0, r1, sub_eq_zero] at e
    simp only [pcVal, nextPcVal, setPcVal, cVal, jmp1Val, jmp2Val, flagVal]
    linear_combination e
  · -- every row: the ROM's guarantee
    intro i hi
    have hi' : i < (mainAir N).N := hi
    have g := romLookup_guarantees h_rom (Air.guarantees_of_rowTerm hg (t := readRom)
      (by simp [Air.rowTerms, mainAir, readRom]) (by simp [readRom]) hi')
    simpa [readRom, Expr.eval, Air.env, mainAir, pc, op, jmp1, jmp2, setPc, rowAt_zero hi, opVal,
      pcVal, jmp1Val, jmp2Val, setPcVal] using g
  · -- every row: a computed jump reads only the low limb
    intro i hi
    have e := holds Main.setPcC1 (by simp [mainAir]) hi
    simpa [Main.setPcC1, Expr.eval, Air.env, mainAir, setPc, c, rowAt_zero hi, setPcVal,
      cVal] using e
  · -- the segment is range-checked
    intro hN
    have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
      (t := rangeCheck segment 0 (2 ^ 16 - 1)) (by simp [Air.rowTerms, mainAir]) (by simp)
      (i := 0) hN)
    simp [segment, Air.env] at g
    omega

/-! ## Following the program -/

section
open Main
variable {N : ℕ} {prog : Program} {inst : Instance (ZMod p)}

/-- A row of Main whose operation is a modelled op code `o` computes `opResult o`. -/
theorem MainSpec.op_result (spec : MainSpec N prog inst) {i : ℕ} (hi : i < N) {o : ℕ}
    (hop : opVal inst i = (o : ZMod p)) (hvalid : o = OP_ADD ∨ o = OP_XOR ∨ o = OP_AND) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      opResult o (limbs (aVal inst i 0) (aVal inst i 1)) (limbs (bVal inst i 0) (bVal inst i 1)) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hp' : OP_XOR < p := by simp [OP_XOR]; omega
  have h := (spec.rows i hi).2.2.1
  rw [hop] at h
  rcases hvalid with rfl | rfl | rfl
  · rw [opSpec_add] at h
    simpa [opResult] using h
  · rw [opSpec_xor hp'] at h
    simpa [opResult, OP_ADD, OP_XOR] using h
  · rw [opSpec_and hp'] at h
    simpa [opResult, OP_ADD, OP_XOR, OP_AND] using h

/-- One row of Main is one step of the machine: from the row's program counter and operands, a
step reaches `next_pc` with operands `b`, `c`. -/
theorem MainSpec.step_state (spec : MainSpec N prog inst)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    {i : ℕ} (hi : i < N) :
    State.step prog ⟨pcVal inst i, limbs (aVal inst i 0) (aVal inst i 1),
        limbs (bVal inst i 0) (bVal inst i 1)⟩ =
      ⟨nextPcVal inst i, limbs (bVal inst i 0) (bVal inst i 1),
        limbs (cVal inst i 0) (cVal inst i 1)⟩ := by
  -- the instruction at the row's program counter is the ROM row the row looked up
  obtain ⟨r, hr, hpc, hop, hj1, hj2, hsp⟩ := spec.rom i hi
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq haddr hr hpc.symm
  -- its result is the row's `c`, and its flag the row's flag, 0
  have hc := spec.op_result hi hop (hprog r hr)
  have hf : flagVal inst i = 0 := opFlag_eq_zero (hprog r hr) (hop ▸ (spec.rows i hi).2.2.2)
  -- the low limb of `c` is `c[0]`
  have hc0 : (((limbs (cVal inst i 0) (cVal inst i 1)) % 2 ^ 32 : ℕ) : ZMod p) = cVal inst i 0 := by
    have := (spec.rows i hi).1
    rw [limbs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this, ZMod.natCast_zmod_val]
  simp only [State.step, hat]
  ext
  · simp only [nextPc, nextPcVal, ← hc, hc0, opFlag, hj1, hj2, hsp, hf, Nat.cast_zero, zero_mul,
      add_zero]
  · rfl
  · exact hc.symm

/-- `STEP` does not wrap around: with a 16-bit segment and at most `2¹⁹` rows, row `i` is at step
`main_segment · N + i`. -/
theorem stepVal_val (hseg : (inst.airval 0).val < 2 ^ 16) (hN : N ≤ 2 ^ 19) {i : ℕ} (hi : i ≤ N) :
    (stepVal N inst i).val = (inst.airval 0).val * N + i := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hprod : (inst.airval 0).val * N ≤ 2 ^ 16 * 2 ^ 19 := Nat.mul_le_mul hseg.le hN
  have e : stepVal N inst i = (((inst.airval 0).val * N + i : ℕ) : ZMod p) := by
    simp [stepVal]
  rw [e, val_natCast_of_lt (by omega)]

/-- From a reachable state on the first row, every row's state is reachable at its step. -/
theorem MainSpec.reachable (spec : MainSpec N prog inst)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19) {A B : ℕ}
    (hstart : Reachable prog A B (stepVal N inst 0) (pcVal inst 0) (aVal inst 0 0) (aVal inst 0 1)
      (bVal inst 0 0) (bVal inst 0 1)) :
    ∀ i < N, Reachable prog A B (stepVal N inst i) (pcVal inst i) (aVal inst i 0) (aVal inst i 1)
      (bVal inst i 0) (bVal inst i 1) := by
  intro i
  induction i with
  | zero => intro _; exact hstart
  | succ i ih =>
    intro hi
    have hseg := spec.segment (by omega)
    obtain ⟨ha0, hb0⟩ := spec.chain i hi 0 (by omega)
    obtain ⟨ha1, hb1⟩ := spec.chain i hi 1 (by omega)
    unfold Reachable at ih ⊢
    rw [stepVal_val hseg hN (by omega), ← Nat.add_assoc, Function.iterate_succ_apply',
      ← stepVal_val hseg hN (by omega), ih (by omega), spec.step_state haddr hprog (by omega),
      spec.pcNext i hi, ha0, ha1, hb0, hb1]

/-- From a reachable state on the first row, the state after the last row is reachable at the
next step. -/
theorem MainSpec.reachable_end (spec : MainSpec N prog inst)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN0 : 0 < N) (hN : N ≤ 2 ^ 19) {A B : ℕ}
    (hstart : Reachable prog A B (stepVal N inst 0) (pcVal inst 0) (aVal inst 0 0) (aVal inst 0 1)
      (bVal inst 0 0) (bVal inst 0 1)) :
    Reachable prog A B (stepVal N inst (N - 1) + 1) (nextPcVal inst (N - 1))
      (bVal inst (N - 1) 0) (bVal inst (N - 1) 1) (cVal inst (N - 1) 0) (cVal inst (N - 1) 1) := by
  have hseg := spec.segment hN0
  have e : stepVal N inst (N - 1) + 1 = stepVal N inst N := by
    simp only [stepVal]
    rw [show (N : ZMod p) = ((N - 1 : ℕ) : ZMod p) + 1 by rw [← Nat.cast_add_one, Nat.sub_add_cancel hN0]]
    ring
  have hlast := spec.reachable haddr hprog hN hstart (N - 1) (by omega)
  unfold Reachable at hlast ⊢
  rw [e, stepVal_val hseg hN le_rfl, show (inst.airval 0).val * N + N =
      (inst.airval 0).val * N + (N - 1) + 1 by omega, Function.iterate_succ_apply',
    ← stepVal_val hseg hN (by omega), hlast, spec.step_state haddr hprog (by omega)]

end

/-! ## Soundness -/

namespace Main

variable {N : ℕ} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
theorem hL1 : (mainAir N).fixed[0]? = some firstRow := rfl

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `STEP` reads on row `i`. -/
theorem eval_step (hi : i < N) : (step N).eval ((mainAir N).env inst) i = stepVal N inst i := by
  simp [step, segment, segStep, stepVal, Air.env, mainAir, rowAt_zero hi]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `next_pc` reads on row `i`. -/
theorem eval_nextPc (hi : i < N) : nextPc.eval ((mainAir N).env inst) i = nextPcVal inst i := by
  simp [nextPc, nextPcVal, c, pc, flag, setPc, jmp1, jmp2, cVal, pcVal, flagVal, setPcVal,
    jmp1Val, jmp2Val, Air.eval_witness_cur _ _ (show i < (mainAir N).N from hi)]

omit [Fact (2 ^ 36 < p)] in
/-- The pull of the starting state has selector `L1`: 0 or 1. -/
theorem pullStart_sel (hi : i < N) :
    (pullStart N).mult.eval ((mainAir N).env inst) i = 0 ∨
      (pullStart N).mult.eval ((mainAir N).env inst) i = 1 := by
  rw [pullStart, lookupAssumes, L1, eval_firstRow hL1 (show i < (mainAir N).N from hi)]
  split <;> simp

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The rank of the state Main pulls on row `i`: its step. -/
theorem mainStateRank_pullStart (hi : i < N) :
    mainStateRank ((pullStart N).eval ((mainAir N).env inst) i).msg = (stepVal N inst i).val := by
  simp [mainStateRank, pullStart, BusTerm.eval, eval_step hi]

omit [Fact (2 ^ 36 < p)] in
/-- The rank of the state Main pushes on row `i`: one more than its step. -/
theorem mainStateRank_pushEnd (hi : i < N) :
    mainStateRank ((pushEnd N).eval ((mainAir N).env inst) i).msg =
      (stepVal N inst i + 1).val := by
  simp [mainStateRank, pushEnd, BusTerm.eval, eval_step hi]

end Main

omit [Fact (2 ^ 36 < p)] in
open Main in
/-- Every interaction of Main on the state bus is its start pull or its end push, on some row. -/
theorem mainAir_mem_state {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (mainAir N).interactions inst) (h_bus : x.busId = MAIN_STATE_BUS_ID) :
    ∃ i < N, x = (pullStart N).eval ((mainAir N).env inst) i ∨
      x = (pushEnd N).eval ((mainAir N).env inst) i := by
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨i, hi, ?_⟩
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | (exfalso
         simp [BusTerm.eval, readRom, assumeOp] at h_bus
         first
           | exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
           | simp [MAIN_STATE_BUS_ID, ROM_BUS_ID, OPERATION_BUS_ID] at h_bus)
  · simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all [readRom, assumeOp, pullStart, pushEnd]

open Main in
/-- Main is sound in every system that gives the operation bus, the 16-bit range bus, the ROM
bus and the state bus their meanings, for a program of modelled operations at distinct addresses,
and segments of at most `2¹⁹` rows. -/
theorem mainAir_soundness (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel prog).toRaw)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19) :
    (mainAir N).Soundness channels
      [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
      (MainSpec N prog) := by
  have spec_of (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
      (hg : (mainAir N).Guarantees channels
        [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID] inst) :
      MainSpec N prog inst :=
    mainSpec_of N prog channels h_op h_range h_rom inst hc (hg.mono (by simp))
  apply Air.soundness_of_rows
  · intro inst hc hg i hi x hx
    have hi : i < N := hi
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the range checks, the ROM lookup and the operation are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (by simp [assumeOp])
    · -- the start pull has selector 0 or 1
      exact BusTerm.assumes_requirements h_state rfl (pullStart_sel hi)
    · -- the end push, on the last row: the state after the segment is reachable
      apply BusTerm.proves_requirements h_state rfl rfl
      intro hLN
      rw [pushEnd, lookupProves, LN, eval_firstRow_next hL1 (show i < (mainAir N).N from hi)]
        at hLN
      have hl : i = N - 1 := by by_contra h; simp [mainAir, h] at hLN
      subst hl
      have hN0 : 0 < N := by omega
      have spec := spec_of inst hc hg
      -- the state the segment started from is reachable
      have g := BusTerm.assumes_guarantees h_state rfl
        (by rw [pullStart, lookupAssumes, L1, eval_firstRow hL1 (show 0 < (mainAir N).N from hN0)]
            simp) rfl
        (Air.guarantees_of_rowTerm hg (t := pullStart N)
          (by simp [Air.rowTerms, mainAir, pullStart]) (by simp [pullStart]) (i := 0) hN0)
      simp [mainStateChannel, pullStart, eval_step hN0, pc, a, b, aChunks, bChunks,
        Air.eval_witness_cur _ _ (show 0 < (mainAir N).N from hN0)] at g
      have hend := spec.reachable_end haddr hprog hN0 hN (A := limbs (inst.publics 0) (inst.publics 1))
        (B := limbs (inst.publics 2) (inst.publics 3)) (by
          simp only [Reachable, pcVal, aVal, bVal]
          norm_num at g ⊢
          exact g)
      simp [mainStateChannel, pushEnd, eval_step hi, eval_nextPc hi, b, c, bChunks,
        Air.eval_witness_cur _ _ (show N - 1 < (mainAir N).N from hi), Reachable]
      simp only [Reachable, bVal, cVal] at hend
      norm_num at hend ⊢
      simpa [mul_comm] using hend
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, mainAir, readRom, assumeOp, pullStart,
      pushEnd] at hx
  · exact spec_of

open Main in
/-- Main relies on the range, operation, ROM and state buses, and adds requirements to the
state bus only, which is its state bus: within an instance, the state it pushes is at a later
step than the one it pulls. -/
def mainFormal (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel prog).toRaw)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N prog
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
  soundness := mainAir_soundness N prog channels h_op h_range h_rom h_state haddr hprog hN
  requirementBuses := [MAIN_STATE_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ inst _ i _
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (by simp [assumeOp])
    all_goals simp [pullStart, pushEnd] at hQ)
  stateBuses := [MAIN_STATE_BUS_ID]
  stateBuses_relied := by simp
  rank _ msg := mainStateRank msg
  rank_lt := by
    intro inst hc hg x hx y hy hx_bus hy_bus hx_pull hy_zero hy_pull
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_bus hy_bus
    have hp := (Fact.out : 2 ^ 36 < p)
    have h_range_ne : rangeBusId 0 (2 ^ 16 - 1) ≠ MAIN_STATE_BUS_ID :=
      rangeBusId_ne_of_lt (by decide) _ _
    have spec := mainSpec_of N prog channels h_op h_range h_rom inst hc (hg.mono (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      rcases hb with rfl | rfl | rfl
      · exact ⟨.inl rfl, h_range_ne⟩
      · exact ⟨.inr (.inl rfl), by simp [OPERATION_BUS_ID, MAIN_STATE_BUS_ID]⟩
      · exact ⟨.inr (.inr (.inl rfl)), by simp [ROM_BUS_ID, MAIN_STATE_BUS_ID]⟩))
    have one_ne := one_ne_neg_one (p := p) (by omega)
    -- the pull is the start pull, on the first row
    obtain ⟨i, hi, rfl | rfl⟩ := mainAir_mem_state hx hx_bus
    swap
    · exfalso
      simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, LN,
        eval_firstRow_next hL1 (show i < (mainAir N).N from hi)] at hx_pull
      split at hx_pull <;> simp_all
    simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, L1,
      eval_firstRow hL1 (show i < (mainAir N).N from hi)] at hx_pull
    have hi0 : i = 0 := by by_contra h; simp [h] at hx_pull
    subst hi0
    -- the push is the end push, on the last row
    obtain ⟨j, hj, rfl | rfl⟩ := mainAir_mem_state hy hy_bus
    · exfalso
      simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, L1,
        eval_firstRow hL1 (show j < (mainAir N).N from hj)] at hy_zero hy_pull
      split at hy_zero <;> simp_all
    simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, LN,
      eval_firstRow_next hL1 (show j < (mainAir N).N from hj)] at hy_zero
    have hjN : j = N - 1 := by by_contra h; simp [mainAir, h] at hy_zero
    subst hjN
    -- and the step is one further for each row in between
    have hseg := spec.segment hi
    have e : stepVal N inst (N - 1) + 1 = stepVal N inst N := by
      simp only [stepVal]
      rw [show (N : ZMod p) = ((N - 1 : ℕ) : ZMod p) + 1 by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hi]]
      ring
    rw [mainStateRank_pullStart hi, mainStateRank_pushEnd hj, e, stepVal_val hseg hN le_rfl,
      stepVal_val hseg hN (by omega)]
    omega

end Zisk
