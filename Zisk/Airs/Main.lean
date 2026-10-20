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

A simplified ZisK Main: row `i` runs one instruction of a program, and moves to the next one. Its
operands `a` and `b` are immediates of the instruction, or the result `c` of the previous row. Its
operation is either external, proved on the operation bus, or one Main runs itself.

```
airtemplate Main(const int N) {
    col fixed SEGMENT_STEP = [0..(N-1)];
    const expr SEGMENT_L1 = get_L1();
    const expr SEGMENT_LAST = SEGMENT_L1';

    airval main_segment;
    airval segment_previous_c[2];
    const expr STEP = main_segment * N + SEGMENT_STEP;
    range_check(main_segment, 0, 2**16 - 1);

    col witness a[2], b[2], c[2];
    col witness flag, pc;
    col witness a_src_imm, a_imm[2];
    col witness b_src_imm, b_imm[2];
    col witness is_external_op, op;
    col witness set_pc, jmp_offset1, jmp_offset2;

    const expr a_src_c = 1 - a_src_imm;
    const expr b_src_c = 1 - b_src_imm;

    for (int index = 0; index < 2; ++index) {
        const expr previous_c = SEGMENT_L1 * (segment_previous_c[index] - 'c[index]) + 'c[index];

        // If source is c, value must be same as previous_c
        a_src_c * (a[index] - previous_c) === 0;
        b_src_c * (b[index] - previous_c) === 0;

        // If source is immediate, value must be the immediate value
        a_src_imm * (a[index] - a_imm[index]) === 0;
        b_src_imm * (b[index] - b_imm[index]) === 0;

        // If is not an external op and op = 0, set c = 0
        (1 - is_external_op) * (1 - op) * c[index] === 0;

        // If is not an external op and op = 1, set c = b
        (1 - is_external_op) * op * (b[index] - c[index]) === 0;
    }

    // If is not an external op and op = 0, set flag = 1
    (1 - is_external_op) * (1 - op) * (1 - flag) === 0;

    // If is not an external op and op = 1, set flag = 0
    (1 - is_external_op) * op * flag === 0;

    // Mutually exclusive: either a branch is taken, or a computed jump is performed, or neither
    flag * set_pc === 0;

    // A computed jump reads only the low limb of `c`
    set_pc * c[1] === 0;

    // Three possible ways the program counter can be updated:
    //    - A computed jump is performed (`set_pc = 1`, `flag = 0`) ==> pc = c[0] + jmp_offset1
    //    - A sequential jump is performed (`set_pc = 0`, `flag = 0`) ==> pc = pc + jmp_offset2
    //    - A branch is taken (`flag = 1`, `set_pc = 0`) ==> pc = jmp_offset1 - jmp_offset2
    const expr expected_current_pc = 'set_pc * ('c[0] + 'jmp_offset1) +
        (1 - 'set_pc) * ('pc + 'jmp_offset2) + 'flag * ('jmp_offset1 - 'jmp_offset2);
    (1 - SEGMENT_L1) * (pc - expected_current_pc) === 0;
    const expr next_pc = expected_current_pc';

    flag * (1 - flag) === 0;
    a_src_imm * (1 - a_src_imm) === 0;
    b_src_imm * (1 - b_src_imm) === 0;
    is_external_op * (1 - is_external_op) === 0;
    set_pc * (1 - set_pc) === 0;

    // Main follows the program
    const expr rom_flags = 1 + 2 * a_src_imm + 2**2 * b_src_imm + 2**3 * is_external_op + 2**4 * set_pc;
    lookup_assumes(ROM_BUS_ID, [pc, ...a_imm, ...b_imm, op, jmp_offset1, jmp_offset2, rom_flags]);

    // If the instruction is an external operation, delegate it to the corresponding operation handler
    assumes_operation(op, a, b, c, flag, sel: is_external_op);

    // The state the segment starts from, and the one it ends in
    lookup_assumes(MAIN_STATE_BUS_ID, [STEP, pc, ...segment_previous_c], sel: SEGMENT_L1);
    lookup_proves(MAIN_STATE_BUS_ID, [STEP + 1, next_pc, ...c], mul: SEGMENT_LAST);
}
```

The operands are not range-checked: an immediate is a 64-bit value of the program, a
result of the operation bus is 32-bit limbs if its operands are, and so is a result Main computes
itself. So every row's limbs are 32-bit, by induction from the state the segment starts from.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-! ## The machine

What Main runs: a state is the program counter and the result `c` of the last instruction. A
step runs the instruction at `pc`, on operands that are its immediates or `c`, and moves to the
next one.
-/

section
variable {p : ℕ}

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

/-- The state of the machine. -/
@[ext] structure State (p : ℕ) where
  pc : ZMod p
  c : ℕ

/-- The source of operand `a`. -/
def Instr.srcA (ins : Instr) (c : ℕ) : ℕ := if ins.aSrcImm then ins.aImm else c

/-- The source of operand `b`. -/
def Instr.srcB (ins : Instr) (c : ℕ) : ℕ := if ins.bSrcImm then ins.bImm else c

/-- The result of the instruction. -/
def Instr.result (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opResult ins.op a b else if ins.op = OP_FLAG then 0 else b

/-- The flag of the instruction. -/
def Instr.flag (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opFlag ins.op a b else if ins.op = OP_FLAG then 1 else 0

/-- The next program counter. -/
def nextPc (ins : Instr) (pc : ZMod p) (c flag : ℕ) : ZMod p :=
  (ins.setPc.toNat : ZMod p) * (((c % 2 ^ 32 : ℕ) : ZMod p) + (ins.jmp1 : ZMod p)) +
    (1 - (ins.setPc.toNat : ZMod p)) * (pc + (ins.jmp2 : ZMod p)) +
    (flag : ZMod p) * ((ins.jmp1 : ZMod p) - (ins.jmp2 : ZMod p))

/-- One step: run the instruction at `pc` on its operands, and move to the next instruction with
its result. -/
def State.step (prog : Program) (s : State p) : State p :=
  let ins := prog.at s.pc
  let a := ins.srcA s.c
  let b := ins.srcB s.c
  let c := ins.result a b
  ⟨nextPc ins s.pc c (ins.flag a b), c⟩

/-- The state `[step, pc, c0, c1]` is reachable: running `prog` from `BOOT_ADDR` with `c = 0` for
`step` steps gives `pc` and the result `(c0, c1)`. -/
def Reachable (prog : Program) (step pc c0 c1 : ZMod p) : Prop :=
  (State.step prog)^[step.val] ⟨(BOOT_ADDR : ZMod p), 0⟩ = ⟨pc, limbs c0 c1⟩

/-- Messages `[step, pc, c0, c1]`: reachable states of the run of `prog`, with a result in 32-bit
limbs. -/
def mainStateChannel (prog : Program) : Channel (ZMod p) where
  name := "main state"
  arity := 4
  Predicate _ v := v[2].val < 2 ^ 32 ∧ v[3].val < 2 ^ 32 ∧ Reachable prog v[0] v[1] v[2] v[3]

/-- The rank of a state: its step. -/
def mainStateRank (msg : Array (ZMod p)) : ℕ := (msg[0]?.getD 0).val

end

namespace Main

/-! AIR elements -/
def a (k : ℕ) : Expr := .witness k 0
def b (k : ℕ) : Expr := .witness (2 + k) 0
def c (k : ℕ) : Expr := .witness (4 + k) 0
def flag : Expr := .witness 6 0
def pc : Expr := .witness 7 0
def aSrcImm : Expr := .witness 8 0
def aImm (k : ℕ) : Expr := .witness (9 + k) 0
def bSrcImm : Expr := .witness 11 0
def bImm (k : ℕ) : Expr := .witness (12 + k) 0
def isExternalOp : Expr := .witness 14 0
def op : Expr := .witness 15 0
def setPc : Expr := .witness 16 0
def jmp1 : Expr := .witness 17 0
def jmp2 : Expr := .witness 18 0

/-- `'c[k]`: the previous row. -/
def cPrev (k : ℕ) : Expr := .witness (4 + k) (-1)
/-- `'flag` -/
def flagPrev : Expr := .witness 6 (-1)
/-- `'pc` -/
def pcPrev : Expr := .witness 7 (-1)
/-- `'set_pc` -/
def setPcPrev : Expr := .witness 16 (-1)
/-- `'jmp_offset1` -/
def jmp1Prev : Expr := .witness 17 (-1)
/-- `'jmp_offset2` -/
def jmp2Prev : Expr := .witness 18 (-1)

/-- `SEGMENT_L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `SEGMENT_LAST = SEGMENT_L1'`: 1 on the last row only. -/
def LN : Expr := .fixed 0 1
/-- `SEGMENT_STEP = [0..(N-1)]`: the row. -/
def segStep : Expr := .fixed 1 0
/-- `main_segment` -/
def segment : Expr := .airval 0
/-- `segment_previous_c[k]` -/
def segmentPreviousC (k : ℕ) : Expr := .airval (1 + k)

/-- `STEP = main_segment * N + SEGMENT_STEP`: the step of the whole run. -/
def step (N : ℕ) : Expr := .add (.mul segment (.const N)) segStep

/-- `a_src_c = 1 - a_src_imm` -/
def aSrcC : Expr := .sub (.const 1) aSrcImm
/-- `b_src_c = 1 - b_src_imm` -/
def bSrcC : Expr := .sub (.const 1) bSrcImm

/-- `previous_c = SEGMENT_L1 * (segment_previous_c[k] - 'c[k]) + 'c[k]`: the result of the previous
row, or of the previous segment on the first row. -/
def previousC (k : ℕ) : Expr := .add (.mul L1 (.sub (segmentPreviousC k) (cPrev k))) (cPrev k)

/-- `next_pc = set_pc * (c[0] + jmp_offset1) + (1 - set_pc) * (pc + jmp_offset2) +
flag * (jmp_offset1 - jmp_offset2)` -/
def nextPc : Expr :=
  .add (.add (.mul setPc (.add (c 0) jmp1)) (.mul (.sub (.const 1) setPc) (.add pc jmp2)))
    (.mul flag (.sub jmp1 jmp2))

/-- `expected_current_pc`: `next_pc` on the previous row. -/
def expectedPc : Expr :=
  .add (.add (.mul setPcPrev (.add (cPrev 0) jmp1Prev))
      (.mul (.sub (.const 1) setPcPrev) (.add pcPrev jmp2Prev)))
    (.mul flagPrev (.sub jmp1Prev jmp2Prev))

/-- `rom_flags = 1 + 2 * a_src_imm + 2**2 * b_src_imm + 2**3 * is_external_op + 2**4 * set_pc` -/
def romFlags : Expr :=
  .add (.add (.add (.add (.const 1) (.mul (.const 2) aSrcImm)) (.mul (.const 4) bSrcImm))
    (.mul (.const 8) isExternalOp)) (.mul (.const 16) setPc)

/-- `a_src_c * (a[k] - previous_c) === 0` -/
def srcA (k : ℕ) : Expr := .sub (.mul aSrcC (.sub (a k) (previousC k))) (.const 0)
/-- `b_src_c * (b[k] - previous_c) === 0` -/
def srcB (k : ℕ) : Expr := .sub (.mul bSrcC (.sub (b k) (previousC k))) (.const 0)
/-- `a_src_imm * (a[k] - a_imm[k]) === 0` -/
def immA (k : ℕ) : Expr := .sub (.mul aSrcImm (.sub (a k) (aImm k))) (.const 0)
/-- `b_src_imm * (b[k] - b_imm[k]) === 0` -/
def immB (k : ℕ) : Expr := .sub (.mul bSrcImm (.sub (b k) (bImm k))) (.const 0)
/-- `(1 - is_external_op) * (1 - op) * c[k] === 0` -/
def flagC (k : ℕ) : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) (.sub (.const 1) op)) (c k)) (.const 0)
/-- `(1 - is_external_op) * op * (b[k] - c[k]) === 0` -/
def copybC (k : ℕ) : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) op) (.sub (b k) (c k))) (.const 0)
/-- `(1 - is_external_op) * (1 - op) * (1 - flag) === 0` -/
def flagFlag : Expr :=
  .sub (.mul (.mul (.sub (.const 1) isExternalOp) (.sub (.const 1) op)) (.sub (.const 1) flag))
    (.const 0)
/-- `(1 - is_external_op) * op * flag === 0` -/
def copybFlag : Expr := .sub (.mul (.mul (.sub (.const 1) isExternalOp) op) flag) (.const 0)
/-- `flag * set_pc === 0` -/
def flagSetPc : Expr := .sub (.mul flag setPc) (.const 0)
/-- `set_pc * c[1] === 0` -/
def setPcC1 : Expr := .sub (.mul setPc (c 1)) (.const 0)
/-- `(1 - SEGMENT_L1) * (pc - expected_current_pc) === 0` -/
def pcExpected : Expr := .sub (.mul (.sub (.const 1) L1) (.sub pc expectedPc)) (.const 0)
/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, ...a_imm, ...b_imm, op, jmp_offset1, jmp_offset2,
rom_flags])` -/
def readRom : BusTerm := romLookup pc (aImm 0) (aImm 1) (bImm 0) (bImm 1) op jmp1 jmp2 romFlags

/-- `assumes_operation(op, a, b, c, flag, sel: is_external_op)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1] flag isExternalOp

/-- `lookup_assumes(MAIN_STATE_BUS_ID, [STEP, pc, ...segment_previous_c], sel: SEGMENT_L1)` -/
def pullStart (N : ℕ) : BusTerm :=
  lookupAssumes MAIN_STATE_BUS_ID [step N, pc, segmentPreviousC 0, segmentPreviousC 1] L1

/-- `lookup_proves(MAIN_STATE_BUS_ID, [STEP + 1, next_pc, ...c], mul: SEGMENT_LAST)` -/
def pushEnd (N : ℕ) : BusTerm :=
  lookupProves MAIN_STATE_BUS_ID [.add (step N) (.const 1), nextPc, c 0, c 1] LN

/-! Values on a row of an instance. -/

variable {F : Type} [CommRing F]

/-- The program counter on row `i`. -/
def pcVal (inst : Instance F) (i : ℕ) : F := inst.witness 7 i
/-- The flag on row `i`. -/
def flagVal (inst : Instance F) (i : ℕ) : F := inst.witness 6 i
/-- `set_pc` on row `i`. -/
def setPcVal (inst : Instance F) (i : ℕ) : F := inst.witness 16 i
/-- `jmp_offset1` on row `i`. -/
def jmp1Val (inst : Instance F) (i : ℕ) : F := inst.witness 17 i
/-- `jmp_offset2` on row `i`. -/
def jmp2Val (inst : Instance F) (i : ℕ) : F := inst.witness 18 i
/-- Result limb `c[k]` on row `i`. -/
def cVal (inst : Instance F) (i k : ℕ) : F := inst.witness (4 + k) i
/-- `previous_c[k]` on row `i`: the result of the previous row, or `segment_previous_c[k]` on the
first row. -/
def prevCVal (inst : Instance F) (i k : ℕ) : F :=
  if i = 0 then inst.airval (1 + k) else cVal inst (i - 1) k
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
  witness := ["a[0]", "a[1]", "b[0]", "b[1]", "c[0]", "c[1]", "flag", "pc", "a_src_imm",
    "a_imm[0]", "a_imm[1]", "b_src_imm", "b_imm[0]", "b_imm[1]", "is_external_op", "op",
    "set_pc", "jmp_offset1", "jmp_offset2"]
  fixed := [firstRow, { name := "SEGMENT_STEP", value := fun r => r }]
  airvals := ["main_segment", "segment_previous_c[0]", "segment_previous_c[1]"]
  constraints := [
    srcA 0, srcB 0, immA 0, immB 0, flagC 0, copybC 0,
    srcA 1, srcB 1, immA 1, immB 1, flagC 1, copybC 1,
    flagFlag, copybFlag, flagSetPc, setPcC1, pcExpected,
    boolean flag, boolean aSrcImm, boolean bSrcImm, boolean isExternalOp, boolean setPc]
  busTerms := [rangeCheck segment 0 (2 ^ 16 - 1), assumeOp, readRom, pullStart N, pushEnd N]

/-! ## Reading a row -/

namespace Main

variable {N : ℕ} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
theorem hL1 : (mainAir N).fixed[0]? = some firstRow := rfl

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `previous_c` reads on row `i`. -/
theorem eval_previousC {k : ℕ} (hi : i < N) :
    (previousC k).eval ((mainAir N).env inst) i = prevCVal inst i k := by
  cases i with
  | zero =>
    simp [previousC, L1, segmentPreviousC, prevCVal,
      eval_firstRow hL1 (show 0 < (mainAir N).N from hi)]
  | succ j =>
    simp [previousC, L1, cPrev, prevCVal, cVal,
      eval_firstRow hL1 (show j + 1 < (mainAir N).N from hi),
      Air.eval_witness_prev _ _ (show j + 1 < (mainAir N).N from hi)]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `expected_current_pc` reads on row `i + 1`: `next_pc` on row `i`. -/
theorem eval_expectedPc (hi : i + 1 < N) :
    expectedPc.eval ((mainAir N).env inst) (i + 1) = nextPcVal inst i := by
  simp [expectedPc, setPcPrev, cPrev, jmp1Prev, jmp2Prev, pcPrev, flagPrev, nextPcVal, setPcVal,
    cVal, jmp1Val, jmp2Val, pcVal, flagVal,
    Air.eval_witness_prev _ _ (show i + 1 < (mainAir N).N from hi)]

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
/-- A boolean column is 0 or 1. -/
theorem eval_bool {x : Expr} (hc : (mainAir N).ConstraintsHold inst)
    (hx : boolean x ∈ (mainAir N).constraints) (hi : i < N) :
    x.eval ((mainAir N).env inst) i = 0 ∨ x.eval ((mainAir N).env inst) i = 1 := by
  have e := hc _ hx i hi
  simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
    sub_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

omit [Fact (2 ^ 36 < p)] in
/-- The operation is pulled with selector `is_external_op`: 0 or 1. -/
theorem assumeOp_sel (hc : (mainAir N).ConstraintsHold inst) (hi : i < N) :
    assumeOp.mult.eval ((mainAir N).env inst) i = 0 ∨
      assumeOp.mult.eval ((mainAir N).env inst) i = 1 :=
  eval_bool hc (x := isExternalOp) (by simp [mainAir]) hi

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

/-! ## One row is one step -/

omit [Fact (2 ^ 36 < p)] in
/-- An operand is read from where the instruction says: its 64-bit immediate, or the previous
result. Either way it is 32-bit limbs, if the previous result is. -/
theorem operand_src {src : Bool} {imm : ℕ} (hp : 2 ^ 32 < p) (himm : imm < 2 ^ 64)
    {s x0 x1 i0 i1 c0 c1 : ZMod p} (hs : s = (src.toNat : ZMod p))
    (hi0 : i0 = ((imm % 2 ^ 32 : ℕ) : ZMod p)) (hi1 : i1 = ((imm / 2 ^ 32 : ℕ) : ZMod p))
    (hsrc0 : (1 - s) * (x0 - c0) = 0) (hsrc1 : (1 - s) * (x1 - c1) = 0)
    (himm0 : s * (x0 - i0) = 0) (himm1 : s * (x1 - i1) = 0)
    (hc0 : c0.val < 2 ^ 32) (hc1 : c1.val < 2 ^ 32) :
    x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = if src then imm else limbs c0 c1 := by
  cases src
  · simp only [Bool.toNat_false, Nat.cast_zero] at hs
    subst hs
    simp only [sub_zero, one_mul, sub_eq_zero] at hsrc0 hsrc1
    subst hsrc0 hsrc1
    exact ⟨hc0, hc1, by simp⟩
  · simp only [Bool.toNat_true, Nat.cast_one] at hs
    subst hs
    simp only [one_mul, sub_eq_zero] at himm0 himm1
    subst himm0 himm1 hi0 hi1
    obtain ⟨h, b0, b1⟩ := limbs_split hp himm
    exact ⟨b0, b1, by simpa using h⟩

open Main in
/-- Row `i` of an instance is one step of the machine: from its program counter and the previous
result, in 32-bit limbs, a step reaches `next_pc` and the row's result, also in 32-bit limbs. It
needs the row's constraints and its guarantees on the operation bus and the ROM bus. -/
theorem mainAir_step (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
    (hg : (mainAir N).Guarantees channels [OPERATION_BUS_ID, ROM_BUS_ID] inst)
    {i : ℕ} (hi : i < N) (h0 : (prevCVal inst i 0).val < 2 ^ 32)
    (h1 : (prevCVal inst i 1).val < 2 ^ 32) :
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      State.step prog ⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1)⟩ =
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1)⟩ := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  have holds (e : Expr) (he : e ∈ (mainAir N).constraints) :
      e.eval ((mainAir N).env inst) i = 0 := hc e he i hi'
  -- the row runs the instruction of the ROM row `r`
  obtain ⟨r, hr, hpc, ha0, ha1, hb0, hb1, hop, hj1, hj2, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      (by simp [readRom]) hi')
  simp only [Main.pc, aImm, bImm, Main.op, jmp1, jmp2, Air.eval_witness_cur _ _ hi']
    at hpc ha0 ha1 hb0 hb1 hop hj1 hj2
  have hv := hprog.instr r hr
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addr hr hpc.symm
  -- its flags, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env inst) i * (1 - x.eval ((mainAir N).env inst) i) = 0 := by
    have e := holds _ hx
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  have b1 := bool aSrcImm (by simp [mainAir])
  have b2 := bool bSrcImm (by simp [mainAir])
  have b3 := bool isExternalOp (by simp [mainAir])
  have b4 := bool setPc (by simp [mainAir])
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨dA, dB, dE, dS⟩ := (prog.instr r).flags_decode (by omega) b1 b2 b3 b4 hfl
  simp only [aSrcImm, bSrcImm, isExternalOp, setPc, Air.eval_witness_cur _ _ hi'] at dA dB dE dS
  -- the operands
  have row (e : Expr) (he : e ∈ (mainAir N).constraints) := holds e he
  have sa0 := row (srcA 0) (by simp [mainAir])
  have sa1 := row (srcA 1) (by simp [mainAir])
  have sb0 := row (srcB 0) (by simp [mainAir])
  have sb1 := row (srcB 1) (by simp [mainAir])
  have ia0 := row (immA 0) (by simp [mainAir])
  have ia1 := row (immA 1) (by simp [mainAir])
  have ib0 := row (immB 0) (by simp [mainAir])
  have ib1 := row (immB 1) (by simp [mainAir])
  simp only [srcA, srcB, immA, immB, aSrcC, bSrcC, Main.a, Main.b, aImm, bImm, aSrcImm, bSrcImm,
    Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero,
    Air.eval_witness_cur _ _ hi', eval_previousC hi] at sa0 sa1 sb0 sb1 ia0 ia1 ib0 ib1
  obtain ⟨xa0, xa1, hA⟩ := operand_src (by omega) hv.aImm dA ha0 ha1 sa0 sa1 ia0 ia1 h0 h1
  obtain ⟨xb0, xb1, hB⟩ := operand_src (by omega) hv.bImm dB hb0 hb1 sb0 sb1 ib0 ib1 h0 h1
  -- the result and the flag
  have hres : (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      (prog.instr r).result (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) =
        limbs (cVal inst i 0) (cVal inst i 1) ∧
      (((prog.instr r).flag (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) : ℕ) : ZMod p) =
        flagVal inst i := by
    cases hext : (prog.instr r).external
    · -- an internal operation: `FLAG` or `COPYB`
      rw [hext, Bool.toNat_false, Nat.cast_zero] at dE
      have fc0 := row (flagC 0) (by simp [mainAir])
      have fc1 := row (flagC 1) (by simp [mainAir])
      have cc0 := row (copybC 0) (by simp [mainAir])
      have cc1 := row (copybC 1) (by simp [mainAir])
      have ff := row flagFlag (by simp [mainAir])
      have cf := row copybFlag (by simp [mainAir])
      simp only [flagC, copybC, flagFlag, copybFlag, isExternalOp, Main.op, Main.b, Main.c, flag,
        Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero,
        Air.eval_witness_cur _ _ hi', dE, hop] at fc0 fc1 cc0 cc1 ff cf
      simp only [Instr.result, Instr.flag, hext, Bool.false_eq_true, ite_false, cVal, flagVal]
      rcases hv.internal hext with ho | ho <;> rw [ho] at fc0 fc1 cc0 cc1 ff cf ⊢
      · -- `FLAG`: `c = 0`, `flag = 1`
        simp only [OP_FLAG, Nat.cast_zero, sub_zero, one_mul, ite_true] at fc0 fc1 ff ⊢
        rw [sub_eq_zero] at ff
        simp [fc0, fc1, limbs, ← ff]
      · -- `COPYB`: `c = b`, `flag = 0`
        simp only [OP_COPYB, OP_FLAG, Nat.cast_one, one_mul, sub_eq_zero] at cc0 cc1 cf ⊢
        simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.cast_zero]
        rw [← cc0, ← cc1]
        exact ⟨xb0, xb1, rfl, cf.symm⟩
    · -- an external operation: the operation bus's guarantee
      rw [hext, Bool.toNat_true, Nat.cast_one] at dE
      have g := BusTerm.assumes_guarantees (t := assumeOp) h_op rfl
        (by simpa [assumeOp, isExternalOp, Air.eval_witness_cur _ _ hi'] using dE) rfl
        (Air.guarantees_of_rowTerm hg (t := assumeOp) (by simp [Air.rowTerms, mainAir, assumeOp])
          (by simp [assumeOp]) hi')
      simp [operation, assumeOp, Main.op, Main.a, Main.b, Main.c, flag,
        Air.eval_witness_cur _ _ hi'] at g
      obtain ⟨gc0, gc1, gspec, gflag⟩ := g xa0 xa1 xb0 xb1
      have ho := hv.external hext
      rw [hop] at gspec gflag
      refine ⟨gc0, gc1, ?_, ?_⟩
      · simp only [Instr.result, hext, ite_true]
        exact ((opSpec_iff (by simp [OP_XOR]; omega) ho).1 gspec).symm
      · simp only [Instr.flag, hext, ite_true, opFlag, Nat.cast_zero]
        exact (opFlag_eq_zero ho gflag).symm
  obtain ⟨c0, c1, hC, hF⟩ := hres
  refine ⟨c0, c1, ?_⟩
  -- the low limb of `c` is `c[0]`
  have hlow : ((limbs (cVal inst i 0) (cVal inst i 1) % 2 ^ 32 : ℕ) : ZMod p) = cVal inst i 0 := by
    rw [limbs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c0, ZMod.natCast_zmod_val]
  simp only [State.step, hat, Instr.srcA, Instr.srcB, ← hA, ← hB, hC]
  ext
  · simp only [nextPc, nextPcVal, hlow, ← hF, setPcVal, jmp1Val, jmp2Val, ← dS, ← hj1, ← hj2]
  · rfl

/-! ## What an instance establishes -/

open Main in
/-- What an instance of Main establishes about its rows, when the ROM bus means the ROM of
`prog`. -/
structure MainSpec (N : ℕ) (prog : Program) (inst : Instance (ZMod p)) : Prop where
  /-- Every row is one step of the machine: from its program counter and the previous result, in
  32-bit limbs, a step reaches `next_pc` and the row's result, in 32-bit limbs. -/
  step : ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 → (prevCVal inst i 1).val < 2 ^ 32 →
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      State.step prog ⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1)⟩ =
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1)⟩
  /-- Every row but the last moves to the next `pc`. -/
  pcNext : ∀ i, i + 1 < N → pcVal inst (i + 1) = nextPcVal inst i
  /-- The segment is a 16-bit number. -/
  segment : 0 < N → (inst.airval 0).val < 2 ^ 16

open Main in
/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
16-bit range bus and the ROM bus. -/
theorem mainSpec_of (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
    (hg : (mainAir N).Guarantees channels [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      inst) :
    MainSpec N prog inst := by
  constructor
  · intro i hi h0 h1
    exact mainAir_step N prog channels h_op h_rom hprog inst hc (hg.mono (by simp)) hi h0 h1
  · -- consecutive rows: the program counter moves to the next instruction
    intro i hi
    have hi' : i + 1 < (mainAir N).N := hi
    have e := hc pcExpected (by simp [mainAir]) (i + 1) hi'
    simp only [pcExpected, L1, Main.pc, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero, eval_firstRow hL1 hi', Air.eval_witness_cur _ _ hi',
      eval_expectedPc hi, Nat.add_one_ne_zero, ite_false, one_mul, sub_eq_zero] at e
    exact e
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
theorem MainSpec.reachable (spec : MainSpec N prog inst) (hN : N ≤ 2 ^ 19)
    (hstart : (inst.airval 1).val < 2 ^ 32 ∧ (inst.airval 2).val < 2 ^ 32 ∧
      Reachable prog (stepVal N inst 0) (pcVal inst 0) (inst.airval 1) (inst.airval 2)) :
    ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 ∧ (prevCVal inst i 1).val < 2 ^ 32 ∧
      Reachable prog (stepVal N inst i) (pcVal inst i) (prevCVal inst i 0) (prevCVal inst i 1) := by
  intro i
  induction i with
  | zero => intro _; simpa [prevCVal] using hstart
  | succ i ih =>
    intro hi
    have hseg := spec.segment (by omega)
    obtain ⟨b0, b1, hreach⟩ := ih (by omega)
    obtain ⟨c0, c1, hstep⟩ := spec.step i (by omega) b0 b1
    have e (k : ℕ) : prevCVal inst (i + 1) k = cVal inst i k := by simp [prevCVal]
    rw [e, e]
    refine ⟨c0, c1, ?_⟩
    unfold Reachable at hreach ⊢
    rw [stepVal_val hseg hN (by omega), ← Nat.add_assoc, Function.iterate_succ_apply',
      ← stepVal_val hseg hN (by omega), hreach, hstep, spec.pcNext i hi]

/-- From a reachable state on the first row, the state after the last row is reachable at the
next step. -/
theorem MainSpec.reachable_end (spec : MainSpec N prog inst) (hN0 : 0 < N) (hN : N ≤ 2 ^ 19)
    (hstart : (inst.airval 1).val < 2 ^ 32 ∧ (inst.airval 2).val < 2 ^ 32 ∧
      Reachable prog (stepVal N inst 0) (pcVal inst 0) (inst.airval 1) (inst.airval 2)) :
    (cVal inst (N - 1) 0).val < 2 ^ 32 ∧ (cVal inst (N - 1) 1).val < 2 ^ 32 ∧
      Reachable prog (stepVal N inst (N - 1) + 1) (nextPcVal inst (N - 1)) (cVal inst (N - 1) 0)
        (cVal inst (N - 1) 1) := by
  have hseg := spec.segment hN0
  obtain ⟨b0, b1, hreach⟩ := spec.reachable hN hstart (N - 1) (by omega)
  obtain ⟨c0, c1, hstep⟩ := spec.step (N - 1) (by omega) b0 b1
  refine ⟨c0, c1, ?_⟩
  have e : stepVal N inst (N - 1) + 1 = stepVal N inst N := by
    simp only [stepVal]
    rw [show (N : ZMod p) = ((N - 1 : ℕ) : ZMod p) + 1 by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hN0]]
    ring
  unfold Reachable at hreach ⊢
  rw [e, stepVal_val hseg hN le_rfl, show (inst.airval 0).val * N + N =
      (inst.airval 0).val * N + (N - 1) + 1 by omega, Function.iterate_succ_apply',
    ← stepVal_val hseg hN (by omega), hreach, hstep]

end

/-! ## Soundness -/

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
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact .inl rfl
      | exact .inr rfl
      | (exfalso
         simp [BusTerm.eval, readRom, assumeOp] at h_bus
         first
           | exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
           | simp [MAIN_STATE_BUS_ID, ROM_BUS_ID, OPERATION_BUS_ID] at h_bus)
  · simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [readRom, assumeOp, pullStart, pushEnd]

open Main in
/-- Main is sound in every system that gives the operation bus, the 16-bit range bus, the ROM
bus and the state bus their meanings, for a valid program and segments of at most `2¹⁹` rows. -/
theorem mainAir_soundness (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_state : channels MAIN_STATE_BUS_ID = (mainStateChannel prog).toRaw)
    (hprog : prog.Valid p) (hN : N ≤ 2 ^ 19) :
    (mainAir N).Soundness channels
      [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
      (MainSpec N prog) := by
  have spec_of (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
      (hg : (mainAir N).Guarantees channels
        [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID] inst) :
      MainSpec N prog inst :=
    mainSpec_of N prog channels h_op h_range h_rom hprog inst hc (hg.mono (by simp))
  apply Air.soundness_of_rows
  · intro inst hc hg i hi x hx
    have hi : i < N := hi
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    -- the range check, the operation and the ROM lookup are pulls, with no requirement
    · exact rangeCheck_requirements h_range _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (assumeOp_sel hc hi)
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _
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
      simp [mainStateChannel, pullStart, eval_step hN0, Main.pc, segmentPreviousC,
        Air.eval_witness_cur _ _ (show 0 < (mainAir N).N from hN0)] at g
      have hend := spec.reachable_end hN0 hN (by simpa [pcVal] using g)
      simp [mainStateChannel, pushEnd, eval_step hi, eval_nextPc hi, Main.c,
        Air.eval_witness_cur _ _ (show N - 1 < (mainAir N).N from hi)]
      simpa [cVal] using hend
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
    (hprog : prog.Valid p) (hN : N ≤ 2 ^ 19) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N prog
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_STATE_BUS_ID]
  soundness := mainAir_soundness N prog channels h_op h_range h_rom h_state hprog hN
  requirementBuses := [MAIN_STATE_BUS_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ inst hc i hr
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact rangeCheck_requirements h_range _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (assumeOp_sel hc (hr rfl))
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _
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
    have spec := mainSpec_of N prog channels h_op h_range h_rom hprog inst hc (hg.mono (by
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
