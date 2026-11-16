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
    const expr SEGMENT_L1 = get_L1();
    const expr SEGMENT_LAST = SEGMENT_L1';

    airval is_last_segment;        // whether this is the last segment
    airval segment_number;         // the number of this segment
    airval segment_initial_pc;     // the `pc` this segment starts at
    airval segment_previous_c[2];  // the last `c` of the previous segment
    airval segment_next_pc;        // the `pc` the next segment starts at
    airval segment_last_c[2];      // the last `c` of this segment

    is_last_segment * (1 - is_last_segment) === 0;

    // The segment number induces the order, so it must be ranged-checked to avoid wrap-around issues.
    // It also keeps the run within MAX_STEPS = 2**MAIN_STEP_BITS steps
    range_check(segment_number, 0, (2**MAIN_STEP_BITS) / N - 1);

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

    // The segment starts at `segment_initial_pc`, and ends in `segment_next_pc`, `segment_last_c`
    SEGMENT_L1 * (segment_initial_pc - pc) === 0;
    SEGMENT_LAST * (segment_next_pc - next_pc) === 0;
    for (int index = 0; index < 2; ++index) {
        SEGMENT_LAST * (segment_last_c[index] - c[index]) === 0;
    }

    // Continuations: the segment assumes the state it starts from, and proves the state the next
    // segment starts from. The last segment closes the cycle at segment 0, marked as last.
    const expr next_segment_number = (segment_number + 1) * (1 - is_last_segment);
    direct_update_assumes(MAIN_CONTINUATION_ID,
        [segment_number, 0, segment_initial_pc, ...segment_previous_c]);
    direct_update_proves(MAIN_CONTINUATION_ID,
        [next_segment_number, is_last_segment, segment_next_pc, ...segment_last_c]);
}
```

The operands are not range-checked: an immediate is a 64-bit value of the program, a
result of the operation bus is 32-bit limbs if its operands are, and so is a result Main computes
itself. So every row's limbs are 32-bit, by induction from the state the segment starts from.

Segments are chained as follows: a global term pushes the initial state `[0, 0, BOOT_ADDR, 0]`,
segment `s` pulls `[s, 0, …]` and pushes `[s + 1, 0, …]`, and the last one pushes `[0, 1, …]`,
which a global term pulls.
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

/-- The number of bits of a step of the run. -/
def MAIN_STEP_BITS : ℕ := 36

/-- The most steps a run can take: `2**MAIN_STEP_BITS`. -/
def MAX_STEPS : ℕ := 2 ^ MAIN_STEP_BITS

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

/-- The state `(pc, c0, c1)` is reachable in `n` steps: running `prog` from `BOOT_ADDR` with
`c = 0` for `n` steps gives `pc` and the result `(c0, c1)`. -/
def Reachable (prog : Program) (n : ℕ) (pc c0 c1 : ZMod p) : Prop :=
  (State.step prog)^[n] ⟨(BOOT_ADDR : ZMod p), 0⟩ = ⟨pc, limbs c0 c1⟩

/-- The step from `s` writes only the public outputs the public inputs hold: if it runs a
`PUBOUT`, its index is below `NUM_PUBLIC_OUTPUTS` and its value is that public output. -/
def State.OutputAgrees (prog : Program) (publics : ℕ → ZMod p) (s : State p) : Prop :=
  (prog.at s.pc).external = true →
    OpPublic publics (prog.at s.pc).op ((prog.at s.pc).srcA s.c) ((prog.at s.pc).srcB s.c)

/-- The first `n` steps of the run of `prog` write only the public outputs the public inputs
hold. -/
def OutputsAgree (prog : Program) (publics : ℕ → ZMod p) (n : ℕ) : Prop :=
  ∀ k < n, ((State.step prog)^[k] ⟨(BOOT_ADDR : ZMod p), 0⟩).OutputAgrees prog publics

/-- One more step writes only the public outputs the public inputs hold, if the state it starts
from does. -/
theorem OutputsAgree.succ {prog : Program} {publics : ℕ → ZMod p} {n : ℕ} {s : State p}
    (h : OutputsAgree prog publics n)
    (hs : (State.step prog)^[n] ⟨(BOOT_ADDR : ZMod p), 0⟩ = s)
    (hagree : s.OutputAgrees prog publics) : OutputsAgree prog publics (n + 1) := by
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact h k hk
  · rw [hs]; exact hagree

/-- Messages `[segment, is_last, pc, c0, c1]` of the run of `prog` in segments of `N` steps: a
reachable state, with a result in 32-bit limbs, whose steps so far wrote only the public outputs
the public inputs hold. Notice that if `is_last = 1`, the message to
be pushed has `segment = 0`, so we cannot rely on the segment number for the last message. -/
def continuationChannel (prog : Program) (N : ℕ) : Channel (ZMod p) where
  name := "main continuation"
  arity := 5
  Predicate publics v := v[3].val < 2 ^ 32 ∧ v[4].val < 2 ^ 32 ∧
    (v[1] = 0 → Reachable prog (v[0].val * N) v[2] v[3] v[4] ∧
      OutputsAgree prog publics (v[0].val * N)) ∧
    (v[1] = 1 → ∃ n ≤ MAX_STEPS, Reachable prog n v[2] v[3] v[4] ∧ OutputsAgree prog publics n)

/-- The rank of a continuation. -/
def continuationRank (msg : Array (ZMod p)) : ℕ :=
  if msg[1]?.getD 0 = 0 then (msg[0]?.getD 0).val else MAX_STEPS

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
/-- `is_last_segment` -/
def isLastSegment : Expr := .airval 0
/-- `segment_number` -/
def segmentNumber : Expr := .airval 1
/-- `segment_initial_pc` -/
def segmentInitialPc : Expr := .airval 2
/-- `segment_previous_c[k]` -/
def segmentPreviousC (k : ℕ) : Expr := .airval (3 + k)
/-- `segment_next_pc` -/
def segmentNextPc : Expr := .airval 5
/-- `segment_last_c[k]` -/
def segmentLastC (k : ℕ) : Expr := .airval (6 + k)

/-- `next_segment_number = (segment_number + 1) * (1 - is_last_segment)` -/
def nextSegmentNumber : Expr :=
  .mul (.add segmentNumber (.const 1)) (.sub (.const 1) isLastSegment)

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
/-- `SEGMENT_L1 * (segment_initial_pc - pc) === 0` -/
def initialPc : Expr := .sub (.mul L1 (.sub segmentInitialPc pc)) (.const 0)
/-- `SEGMENT_LAST * (segment_next_pc - next_pc) === 0` -/
def lastPc : Expr := .sub (.mul LN (.sub segmentNextPc nextPc)) (.const 0)
/-- `SEGMENT_LAST * (segment_last_c[k] - c[k]) === 0` -/
def lastC (k : ℕ) : Expr := .sub (.mul LN (.sub (segmentLastC k) (c k))) (.const 0)
/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)

/-- `lookup_assumes(ROM_BUS_ID, [pc, ...a_imm, ...b_imm, op, jmp_offset1, jmp_offset2,
rom_flags])` -/
def readRom : BusTerm := romLookup pc (aImm 0) (aImm 1) (bImm 0) (bImm 1) op jmp1 jmp2 romFlags

/-- `assumes_operation(op, a, b, c, flag, sel: is_external_op)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1] flag isExternalOp

/-- `direct_update_assumes(MAIN_CONTINUATION_ID,
[segment_number, 0, segment_initial_pc, ...segment_previous_c])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MAIN_CONTINUATION_ID
    [segmentNumber, .const 0, segmentInitialPc, segmentPreviousC 0, segmentPreviousC 1]

/-- `direct_update_proves(MAIN_CONTINUATION_ID,
[next_segment_number, is_last_segment, segment_next_pc, ...segment_last_c])` -/
def pushEnd : BusTerm :=
  directUpdateProves MAIN_CONTINUATION_ID
    [nextSegmentNumber, isLastSegment, segmentNextPc, segmentLastC 0, segmentLastC 1]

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
  if i = 0 then inst.airval (3 + k) else cVal inst (i - 1) k
/-- `next_pc` on row `i`. -/
def nextPcVal (inst : Instance F) (i : ℕ) : F :=
  setPcVal inst i * (cVal inst i 0 + jmp1Val inst i) +
    (1 - setPcVal inst i) * (pcVal inst i + jmp2Val inst i) +
    flagVal inst i * (jmp1Val inst i - jmp2Val inst i)
/-- Operand limb `a[k]` on row `i`. -/
def aVal (inst : Instance F) (i k : ℕ) : F := inst.witness k i
/-- Operand limb `b[k]` on row `i`. -/
def bVal (inst : Instance F) (i k : ℕ) : F := inst.witness (2 + k) i
/-- `is_external_op` on row `i`. -/
def extVal (inst : Instance F) (i : ℕ) : F := inst.witness 14 i
/-- `op` on row `i`. -/
def opVal (inst : Instance F) (i : ℕ) : F := inst.witness 15 i

/-- Row `i` runs the instruction at its program counter, a valid one: its `is_external_op` and
`op` are the instruction's, and its operands are what the instruction's sources read from the
previous result. -/
def RowReads {p : ℕ} (prog : Program) (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  (prog.at (pcVal inst i)).Valid ∧
    extVal inst i = ((prog.at (pcVal inst i)).external.toNat : ZMod p) ∧
    opVal inst i = ((prog.at (pcVal inst i)).op : ZMod p) ∧
    limbs (aVal inst i 0) (aVal inst i 1) =
      (prog.at (pcVal inst i)).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1)) ∧
    limbs (bVal inst i 0) (bVal inst i 1) =
      (prog.at (pcVal inst i)).srcB (limbs (prevCVal inst i 0) (prevCVal inst i 1))

end Main

/-- Step `k` of the run of `prog` writes the value `v` to public output `i`: it runs a `PUBOUT`
with operands `i` and `v`. -/
def WritesOutput {p : ℕ} (prog : Program) (k i v : ℕ) : Prop :=
  ∃ s : State p, (State.step prog)^[k] ⟨(BOOT_ADDR : ZMod p), 0⟩ = s ∧
    (prog.at s.pc).external = true ∧ (prog.at s.pc).op = OP_PUBOUT ∧
    (prog.at s.pc).srcA s.c = i ∧ (prog.at s.pc).srcB s.c = v

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

open Main in
def mainAir (N : ℕ) : Air where
  name := "Main"
  N := N
  witness := ["a[0]", "a[1]", "b[0]", "b[1]", "c[0]", "c[1]", "flag", "pc", "a_src_imm",
    "a_imm[0]", "a_imm[1]", "b_src_imm", "b_imm[0]", "b_imm[1]", "is_external_op", "op",
    "set_pc", "jmp_offset1", "jmp_offset2"]
  fixed := [firstRow]
  airvals := ["is_last_segment", "segment_number", "segment_initial_pc", "segment_previous_c[0]",
    "segment_previous_c[1]", "segment_next_pc", "segment_last_c[0]", "segment_last_c[1]"]
  constraints := [
    srcA 0, srcB 0, immA 0, immB 0, flagC 0, copybC 0,
    srcA 1, srcB 1, immA 1, immB 1, flagC 1, copybC 1,
    flagFlag, copybFlag, flagSetPc, setPcC1, pcExpected,
    boolean flag, boolean aSrcImm, boolean bSrcImm, boolean isExternalOp, boolean setPc,
    initialPc, lastPc, lastC 0, lastC 1, boolean isLastSegment]
  busTerms := [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom, pullStart,
    pushEnd]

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

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_L1` on the first row. -/
theorem eval_L1_first (hN : 0 < N) : L1.eval ((mainAir N).env inst) 0 = 1 := by
  rw [L1, eval_firstRow hL1 (show 0 < (mainAir N).N from hN)]
  simp

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_LAST` on the last row. -/
theorem eval_LN_last (hN : 0 < N) : LN.eval ((mainAir N).env inst) (N - 1) = 1 := by
  rw [LN, eval_firstRow_next hL1 (show N - 1 < (mainAir N).N by simp [mainAir]; omega)]
  simp [mainAir]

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
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1)⟩ ∧
      (⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1)⟩ : State p).OutputAgrees prog
        inst.publics ∧ RowReads prog inst i := by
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
  -- an external operation: the operation bus's guarantee
  have opg (hext : (prog.instr r).external = true) :
      (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
        limbs (cVal inst i 0) (cVal inst i 1) = opResult (prog.instr r).op
          (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) ∧
        flagVal inst i = (opFlag (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) : ZMod p) ∧
        OpPublic inst.publics (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) := by
    have dE' : isExternalOp.eval ((mainAir N).env inst) i = 1 := by
      simp only [isExternalOp, Air.eval_witness_cur _ _ hi']
      rw [dE, hext, Bool.toNat_true, Nat.cast_one]
    have g := BusTerm.assumes_guarantees (t := assumeOp) h_op rfl
      (by simpa [assumeOp] using dE') rfl
      (Air.guarantees_of_rowTerm hg (t := assumeOp) (by simp [Air.rowTerms, mainAir, assumeOp])
        (by simp [assumeOp]) hi')
    simp [operation, assumeOp, Main.op, Main.a, Main.b, Main.c, flag,
      Air.eval_witness_cur _ _ hi'] at g
    obtain ⟨gc0, gc1, gspec⟩ := g xa0 xa1 xb0 xb1
    rw [hop] at gspec
    exact ⟨gc0, gc1, (opSpec_iff (by omega) (hv.external hext)).1 gspec⟩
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
      obtain ⟨gc0, gc1, hres, hfl, -⟩ := opg hext
      refine ⟨gc0, gc1, ?_, ?_⟩
      · simp only [Instr.result, hext, ite_true]
        exact hres.symm
      · simp only [Instr.flag, hext, ite_true]
        exact hfl.symm
  obtain ⟨c0, c1, hC, hF⟩ := hres
  refine ⟨c0, c1, ?_, ?_, ?_⟩
  · -- the low limb of `c` is `c[0]`
    have hlow : ((limbs (cVal inst i 0) (cVal inst i 1) % 2 ^ 32 : ℕ) : ZMod p) =
        cVal inst i 0 := by
      rw [limbs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c0, ZMod.natCast_zmod_val]
    simp only [State.step, hat, Instr.srcA, Instr.srcB, ← hA, ← hB, hC]
    ext
    · simp only [nextPc, nextPcVal, hlow, ← hF, setPcVal, jmp1Val, jmp2Val, ← dS, ← hj1, ← hj2]
    · rfl
  · -- a `PUBOUT` writes the public output of its index
    simp only [State.OutputAgrees, hat, Instr.srcA, Instr.srcB, ← hA, ← hB]
    exact fun hext => (opg hext).2.2.2.2
  · -- the row reads the instruction at its program counter
    rw [RowReads, hat]
    exact ⟨hv, dE, hop, hA, hB⟩

/-! ## What an instance establishes -/

open Main in
/-- What an instance of Main establishes about its rows, when the ROM bus means the ROM of
`prog`. -/
structure MainSpec (N : ℕ) (prog : Program) (inst : Instance (ZMod p)) : Prop where
  /-- Every row is one step of the machine: from its program counter and the previous result, in
  32-bit limbs, a step reaches `next_pc` and the row's result, in 32-bit limbs, and writes only
  the public outputs the public inputs hold. -/
  step : ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 → (prevCVal inst i 1).val < 2 ^ 32 →
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      State.step prog ⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1)⟩ =
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1)⟩ ∧
      (⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1)⟩ : State p).OutputAgrees prog
        inst.publics
  /-- Every row but the last moves to the next `pc`. -/
  pcNext : ∀ i, i + 1 < N → pcVal inst (i + 1) = nextPcVal inst i
  /-- The segment starts at `segment_initial_pc`. -/
  initialPc : 0 < N → pcVal inst 0 = inst.airval 2
  /-- The next segment starts at `segment_next_pc`: `next_pc` on the last row. -/
  nextPc : 0 < N → inst.airval 5 = nextPcVal inst (N - 1)
  /-- `segment_last_c` is the result of the last row. -/
  lastC : 0 < N → ∀ k < 2, inst.airval (6 + k) = cVal inst (N - 1) k
  /-- The segment number is at most `MAX_STEPS / N - 1`. -/
  segment : 0 < N → (inst.airval 1).val ≤ MAX_STEPS / N - 1
  /-- Every row reads the instruction at its program counter, from a previous result in 32-bit
  limbs. -/
  reads : ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 → (prevCVal inst i 1).val < 2 ^ 32 →
    RowReads prog inst i

open Main in
/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
segment number's range bus and the ROM bus. -/
theorem mainSpec_of (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
    (hg : (mainAir N).Guarantees channels [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      inst) :
    MainSpec N prog inst := by
  constructor
  · intro i hi h0 h1
    obtain ⟨c0, c1, e, a, -⟩ :=
      mainAir_step N prog channels h_op h_rom hprog inst hc (hg.mono (by simp)) hi h0 h1
    exact ⟨c0, c1, e, a⟩
  · -- consecutive rows: the program counter moves to the next instruction
    intro i hi
    have hi' : i + 1 < (mainAir N).N := hi
    have e := hc pcExpected (by simp [mainAir]) (i + 1) hi'
    simp only [pcExpected, L1, Main.pc, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Int.cast_one, Int.cast_zero, sub_zero, eval_firstRow hL1 hi', Air.eval_witness_cur _ _ hi',
      eval_expectedPc hi, Nat.add_one_ne_zero, ite_false, one_mul, sub_eq_zero] at e
    exact e
  · -- the first row: the segment starts at `segment_initial_pc`
    intro hN
    have h0 : 0 < (mainAir N).N := hN
    have e := hc initialPc (by simp [mainAir]) 0 h0
    simp only [initialPc, segmentInitialPc, Main.pc, Expr.eval_sub', Expr.eval_mul',
      Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero,
      eval_L1_first hN, one_mul, Air.eval_witness_cur _ _ h0] at e
    simp only [pcVal]
    linear_combination -e
  · -- the last row: the next segment starts at its `next_pc`
    intro hN
    have hl : N - 1 < (mainAir N).N := by simp [mainAir]; omega
    have e := hc lastPc (by simp [mainAir]) (N - 1) hl
    simp only [lastPc, segmentNextPc, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero, eval_LN_last hN, one_mul,
      eval_nextPc (show N - 1 < N by omega)] at e
    linear_combination e
  · -- the last row: `segment_last_c` is its `c`
    intro hN k hk
    have hl : N - 1 < (mainAir N).N := by simp [mainAir]; omega
    have e := hc (lastC k) (by interval_cases k <;> simp [mainAir]) (N - 1) hl
    simp only [lastC, segmentLastC, Main.c, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero, eval_LN_last hN, one_mul,
      Air.eval_witness_cur _ _ hl] at e
    simp only [cVal]
    linear_combination e
  · -- the segment number is range-checked
    intro hN
    have g := rangeCheck_guarantees h_seg (Air.guarantees_of_rowTerm hg
      (t := rangeCheck segmentNumber 0 (MAX_STEPS / N - 1)) (by simp [Air.rowTerms, mainAir])
      (by simp) (i := 0) hN)
    simpa [segmentNumber, Air.env] using g
  · -- every row: what it reads
    intro i hi h0 h1
    exact (mainAir_step N prog channels h_op h_rom hprog inst hc (hg.mono (by simp)) hi h0 h1).2.2.2.2

/-! ## Following the program -/

section
open Main
variable {N : ℕ} {prog : Program} {inst : Instance (ZMod p)}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- From the state the segment starts from, reachable after `segment_number · N` steps, every row
starts from a state reachable after `segment_number · N + i` steps. -/
theorem MainSpec.reachable (spec : MainSpec N prog inst)
    (hstart : (inst.airval 3).val < 2 ^ 32 ∧ (inst.airval 4).val < 2 ^ 32 ∧
      Reachable prog ((inst.airval 1).val * N) (pcVal inst 0) (inst.airval 3) (inst.airval 4) ∧
      OutputsAgree prog inst.publics ((inst.airval 1).val * N)) :
    ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 ∧ (prevCVal inst i 1).val < 2 ^ 32 ∧
      Reachable prog ((inst.airval 1).val * N + i) (pcVal inst i) (prevCVal inst i 0)
        (prevCVal inst i 1) ∧ OutputsAgree prog inst.publics ((inst.airval 1).val * N + i) := by
  intro i
  induction i with
  | zero => intro _; simpa [prevCVal] using hstart
  | succ i ih =>
    intro hi
    obtain ⟨b0, b1, hreach, hout⟩ := ih (by omega)
    obtain ⟨c0, c1, hstep, hagree⟩ := spec.step i (by omega) b0 b1
    have e (k : ℕ) : prevCVal inst (i + 1) k = cVal inst i k := by simp [prevCVal]
    rw [e, e, ← Nat.add_assoc]
    refine ⟨c0, c1, ?_, hout.succ hreach hagree⟩
    unfold Reachable at hreach ⊢
    rw [Function.iterate_succ_apply', hreach, hstep, spec.pcNext i hi]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- From the state the segment starts from, the state after its last row is reachable after
`(segment_number + 1) · N` steps. -/
theorem MainSpec.reachable_end (spec : MainSpec N prog inst) (hN : 0 < N)
    (hstart : (inst.airval 3).val < 2 ^ 32 ∧ (inst.airval 4).val < 2 ^ 32 ∧
      Reachable prog ((inst.airval 1).val * N) (pcVal inst 0) (inst.airval 3) (inst.airval 4) ∧
      OutputsAgree prog inst.publics ((inst.airval 1).val * N)) :
    (cVal inst (N - 1) 0).val < 2 ^ 32 ∧ (cVal inst (N - 1) 1).val < 2 ^ 32 ∧
      Reachable prog ((inst.airval 1).val * N + N) (nextPcVal inst (N - 1)) (cVal inst (N - 1) 0)
        (cVal inst (N - 1) 1) ∧ OutputsAgree prog inst.publics ((inst.airval 1).val * N + N) := by
  obtain ⟨b0, b1, hreach, hout⟩ := spec.reachable hstart (N - 1) (by omega)
  obtain ⟨c0, c1, hstep, hagree⟩ := spec.step (N - 1) (by omega) b0 b1
  rw [show (inst.airval 1).val * N + N = (inst.airval 1).val * N + (N - 1) + 1 by omega]
  refine ⟨c0, c1, ?_, hout.succ hreach hagree⟩
  unfold Reachable at hreach ⊢
  rw [Function.iterate_succ_apply', hreach, hstep]

/-- The segment number after one below `MAX_STEPS` does not wrap around. -/
theorem val_segment_succ {s : ZMod p} (hs : s.val < MAX_STEPS) : (s + 1).val = s.val + 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  simp only [MAX_STEPS, MAIN_STEP_BITS] at hs
  have e : s + 1 = ((s.val + 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [e, val_natCast_of_lt (by omega)]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A segment number in range is below `MAX_STEPS`. -/
theorem segment_lt_max {s : ℕ} (hs : s ≤ MAX_STEPS / N - 1) : s < MAX_STEPS := by
  have := Nat.div_le_self MAX_STEPS N
  have : 0 < MAX_STEPS := by simp [MAX_STEPS]
  omega

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A segment whose number is in range ends after at most `MAX_STEPS` steps. -/
theorem steps_le_max (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) {s : ℕ}
    (hs : s ≤ MAX_STEPS / N - 1) : s * N + N ≤ MAX_STEPS := by
  have h1 : 1 ≤ MAX_STEPS / N := (Nat.one_le_div_iff hN).2 hN_max
  calc s * N + N = (s + 1) * N := by ring
    _ ≤ MAX_STEPS / N * N := Nat.mul_le_mul_right N (by omega)
    _ ≤ MAX_STEPS := Nat.div_mul_le_self _ _

/-- A row that runs `PUBOUT`, with operands `i` and `v`, in a segment that starts from a reachable
state, is a step of the run, within its first `MAX_STEPS`, that writes `v` to public output `i`. -/
theorem MainSpec.writes_output (spec : MainSpec N prog inst) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hstart : (inst.airval 3).val < 2 ^ 32 ∧ (inst.airval 4).val < 2 ^ 32 ∧
      Reachable prog ((inst.airval 1).val * N) (pcVal inst 0) (inst.airval 3) (inst.airval 4) ∧
      OutputsAgree prog inst.publics ((inst.airval 1).val * N))
    {j : ℕ} (hj : j < N) (hext : extVal inst j ≠ 0) (hop : opVal inst j = (OP_PUBOUT : ZMod p))
    {i v : ℕ} (ha : limbs (aVal inst j 0) (aVal inst j 1) = i)
    (hb : limbs (bVal inst j 0) (bVal inst j 1) = v) :
    ∃ k < MAX_STEPS, WritesOutput (p := p) prog k i v := by
  have hp := (Fact.out : 2 ^ 36 < p)
  obtain ⟨b0, b1, hreach, -⟩ := spec.reachable hstart j hj
  obtain ⟨hv, hE, hO, hA, hB⟩ := spec.reads j hj b0 b1
  refine ⟨(inst.airval 1).val * N + j, ?_, _, hreach, ?_⟩
  · have := steps_le_max hN hN_max (spec.segment hN)
    omega
  -- the row's operation is external, so its op code is a modelled one: `PUBOUT`
  have he : (prog.at (pcVal inst j)).external = true := by
    cases h : (prog.at (pcVal inst j)).external
    · rw [h] at hE
      exact absurd (by simpa using hE) hext
    · rfl
  have hm := hv.external he
  have hlt : (prog.at (pcVal inst j)).op < 2 ^ 8 := by
    simp [modelledOps, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ, OP_PUBOUT] at hm
    omega
  have hop' : (prog.at (pcVal inst j)).op = OP_PUBOUT :=
    natCast_inj (by omega) (by simp [OP_PUBOUT]; omega) (hO.symm.trans hop)
  exact ⟨he, hop', hA.symm.trans ha, hB.symm.trans hb⟩

end

/-! ## Soundness -/

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
open Main in
/-- Every interaction of Main on the operation bus is its operation pull, on some row. -/
theorem mainAir_mem_operation {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (mainAir N).interactions inst) (h_bus : x.busId = OPERATION_BUS_ID) :
    ∃ j < N, x = assumeOp.eval ((mainAir N).env inst) j := by
  obtain ⟨t, ht, ⟨hscope, j, hj, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨j, hj, ?_⟩
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact absurd h_bus (rangeBusId_ne_of_lt (by decide) _ _)
    · rfl
    · simp [readRom, ROM_BUS_ID, OPERATION_BUS_ID] at h_bus
    · simp [pullStart] at hscope
    · simp [pushEnd] at hscope
  · exfalso
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · simp at hscope
    · simp [assumeOp] at hscope
    · simp [readRom] at hscope
    · simp [pullStart, MAIN_CONTINUATION_ID, OPERATION_BUS_ID] at h_bus
    · simp [pushEnd, MAIN_CONTINUATION_ID, OPERATION_BUS_ID] at h_bus

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
open Main in
/-- Every interaction of Main on the continuation bus is its start pull or its end push. -/
theorem mainAir_mem_continuation {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (mainAir N).interactions inst) (h_bus : x.busId = MAIN_CONTINUATION_ID) :
    x = pullStart.eval ((mainAir N).env inst) 0 ∨ x = pushEnd.eval ((mainAir N).env inst) 0 := by
  obtain ⟨t, ht, ⟨hscope, _, _, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · exfalso
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
    · simp [assumeOp, OPERATION_BUS_ID, MAIN_CONTINUATION_ID] at h_bus
    · simp [readRom, ROM_BUS_ID, MAIN_CONTINUATION_ID] at h_bus
    · simp [pullStart] at hscope
    · simp [pushEnd] at hscope
  · simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · simp at hscope
    · simp [assumeOp] at hscope
    · simp [readRom] at hscope
    · exact .inl rfl
    · exact .inr rfl

open Main in
/-- Main is sound in every system that gives the operation bus, the 16-bit range bus, the ROM
bus and the continuation bus their meanings, for a valid program and segments of
`0 < N ≤ MAX_STEPS` rows. -/
theorem mainAir_soundness (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_cont : channels MAIN_CONTINUATION_ID = (continuationChannel prog N).toRaw)
    (hprog : prog.Valid p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) :
    (mainAir N).Soundness channels
      [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_CONTINUATION_ID]
      (MainSpec N prog) := by
  have spec_of (inst : Instance (ZMod p)) (hc : (mainAir N).ConstraintsHold inst)
      (hg : (mainAir N).Guarantees channels
        [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_CONTINUATION_ID] inst) :
      MainSpec N prog inst :=
    mainSpec_of N prog channels h_op h_seg h_rom hprog inst hc (hg.mono (by simp))
  apply Air.soundness_of_rows
  · intro inst hc hg i hi x hx
    have hi : i < N := hi
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hscope⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    -- the range check, the operation and the ROM lookup are pulls, with no requirement
    · exact rangeCheck_requirements h_seg _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (assumeOp_sel hc hi)
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _
    -- the continuations are once per instance
    · simp [pullStart] at hscope
    · simp [pushEnd] at hscope
  · intro inst hc hg x hx
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hscope⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · simp at hscope
    · simp [assumeOp] at hscope
    · simp [readRom] at hscope
    · -- the start pull has selector 1
      exact BusTerm.assumes_requirements h_cont rfl (.inr (by simp [pullStart]))
    · -- the end push: the state the next segment starts from is reachable
      apply BusTerm.proves_requirements h_cont rfl rfl
      intro _
      have spec := spec_of inst hc hg
      -- the state this segment starts from is reachable
      have g := BusTerm.assumes_guarantees h_cont rfl (by simp [pullStart]) rfl
        (Air.guarantees_of_instanceTerm hg (t := pullStart)
          (by simp [Air.instanceTerms, mainAir, pullStart]) (by simp [pullStart]))
      simp [continuationChannel, pullStart, segmentNumber, segmentInitialPc, segmentPreviousC] at g
      obtain ⟨g3, g4, greach, gout⟩ := g
      obtain ⟨c0, c1, hend, hendout⟩ :=
        spec.reachable_end hN ⟨g3, g4, by rw [spec.initialPc hN]; exact greach, gout⟩
      have hbound := steps_le_max hN hN_max (spec.segment hN)
      have hseg := segment_lt_max (spec.segment hN)
      have h5 := spec.nextPc hN
      have h6 : inst.airval 6 = cVal inst (N - 1) 0 := spec.lastC hN 0 (by norm_num)
      have h7 : inst.airval 7 = cVal inst (N - 1) 1 := spec.lastC hN 1 (by norm_num)
      simp [continuationChannel, pushEnd, nextSegmentNumber, isLastSegment, segmentNumber,
        segmentNextPc, segmentLastC, h5, h6, h7]
      refine ⟨c0, c1, fun hl => ?_, fun _ => ⟨_, hbound, hend, hendout⟩⟩
      rw [hl, sub_zero, mul_one, val_segment_succ hseg, Nat.add_mul, one_mul]
      exact ⟨hend, hendout⟩
  · exact spec_of

open Main in
/-- Main relies on the range, operation, ROM and continuation buses, and adds requirements to
the continuation bus only, which is its state bus: within an instance, the segment it pushes
comes after the one it pulls. -/
def mainFormal (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_cont : channels MAIN_CONTINUATION_ID = (continuationChannel prog N).toRaw)
    (hprog : prog.Valid p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) :
    FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N prog
  guaranteeBuses :=
    [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID, MAIN_CONTINUATION_ID]
  soundness := mainAir_soundness N prog channels h_op h_seg h_rom h_cont hprog hN hN_max
  requirementBuses := [MAIN_CONTINUATION_ID]
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht hQ inst hc i hr
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact rangeCheck_requirements h_seg _ _ _
    · exact BusTerm.assumes_requirements h_op rfl (assumeOp_sel hc (hr rfl))
    · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _
    all_goals simp [pullStart, pushEnd] at hQ)
  stateBuses := [MAIN_CONTINUATION_ID]
  stateBuses_relied := by simp
  rank _ msg := continuationRank msg
  rank_lt := by
    intro inst hc hg x hx y hy hx_bus hy_bus hx_pull hy_zero hy_pull
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_bus hy_bus
    have hp := (Fact.out : 2 ^ 36 < p)
    have h_seg_ne : rangeBusId 0 (MAX_STEPS / N - 1) ≠ MAIN_CONTINUATION_ID :=
      rangeBusId_ne_of_lt (by decide) _ _
    -- the segment number is below `MAX_STEPS`
    have hseg := segment_lt_max <| (mainSpec_of N prog channels h_op h_seg h_rom hprog inst hc (hg.mono (by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      rcases hb with rfl | rfl | rfl
      · exact ⟨.inl rfl, h_seg_ne⟩
      · exact ⟨.inr (.inl rfl), by simp [OPERATION_BUS_ID, MAIN_CONTINUATION_ID]⟩
      · exact ⟨.inr (.inr (.inl rfl)), by simp [ROM_BUS_ID, MAIN_CONTINUATION_ID]⟩))).segment hN
    have one_ne := one_ne_neg_one (p := p) (by omega)
    -- the pull is the start pull, and the push the end push
    rcases mainAir_mem_continuation hx hx_bus with rfl | rfl
    swap
    · exfalso
      simp only [pushEnd, directUpdateProves, BusTerm.eval, BusKind.sign, Int.cast_one,
        Expr.eval_one, one_mul] at hx_pull
      exact one_ne hx_pull
    rcases mainAir_mem_continuation hy hy_bus with rfl | rfl
    · exfalso
      simp only [pullStart, directUpdateAssumes, BusTerm.eval, BusKind.sign, Int.cast_neg,
        Int.cast_one, Expr.eval_one, mul_one] at hy_pull
      exact hy_pull rfl
    -- the push starts the next segment, or ends the run
    simp [continuationRank, pullStart, pushEnd, BusTerm.eval, nextSegmentNumber, isLastSegment,
      segmentNumber]
    split_ifs with h
    · rw [h, sub_zero, mul_one, val_segment_succ hseg]
      omega
    · omega

end Zisk
