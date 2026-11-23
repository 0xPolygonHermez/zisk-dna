import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Permutation
import PilLean.Std.Fixed
import Zisk.OperationChannel
import Zisk.Airs.Rom
import Zisk.Airs.Mem.Mem
import PilLean.Utils.ZMod
import PilLean.Utils.ByteRuns

/-!
# Main

A simplified ZisK Main: row `i` runs one instruction of a program, and moves to the next one. Its
operands `a` and `b` are immediates of the instruction, words read from memory, or the result `c`
of the previous row; `b` may also be loaded indirectly, `ind_width` bytes from `a + offset`. The
result may be stored to memory, as a word at an address of the instruction, or indirectly, as its
low `ind_width` bytes from `a + offset`. Its operation is either external, proved on the operation
bus, or one Main runs itself.

```
airtemplate Main(const int N) {
    col fixed SEGMENT_STEP = [0..(N-1)];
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
    const expr STEP = segment_number * N + SEGMENT_STEP;

    col witness a[2], b[2], c[2];
    col witness flag, pc;
    col witness a_src_imm, a_src_mem, a_offset_imm0, a_imm1;
    col witness b_src_imm, b_src_mem, b_offset_imm0, b_imm1;
    col witness b_src_ind, ind_width;
    col witness store_mem, store_ind, store_offset;
    col witness is_external_op, op;
    col witness set_pc, jmp_offset1, jmp_offset2;

    const expr a_src_c = 1 - a_src_imm - a_src_mem;
    const expr b_src_c = 1 - b_src_imm - b_src_mem - b_src_ind;
    const expr a_imm[2] = [a_offset_imm0, a_imm1];
    const expr b_imm[2] = [b_offset_imm0, b_imm1];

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
    //    - A branch is taken (`flag = 1`, `set_pc = 0`) ==> pc = pc + jmp_offset1
    const expr expected_current_pc = 'set_pc * ('c[0] + 'jmp_offset1) +
        (1 - 'set_pc) * ('pc + 'jmp_offset2) + 'flag * ('jmp_offset1 - 'jmp_offset2);
    (1 - SEGMENT_L1) * (pc - expected_current_pc) === 0;
    const expr next_pc = expected_current_pc';

    flag * (1 - flag) === 0;
    a_src_imm * (1 - a_src_imm) === 0;
    a_src_mem * (1 - a_src_mem) === 0;
    b_src_imm * (1 - b_src_imm) === 0;
    b_src_mem * (1 - b_src_mem) === 0;
    is_external_op * (1 - is_external_op) === 0;
    store_mem * (1 - store_mem) === 0;
    set_pc * (1 - set_pc) === 0;
    b_src_ind * (1 - b_src_ind) === 0;
    store_ind * (1 - store_ind) === 0;

    // Main follows the program
    const expr rom_flags = 1 + 2 * a_src_imm + 2**2 * a_src_mem + 2**3 * b_src_imm
        + 2**4 * b_src_mem + 2**5 * is_external_op + 2**6 * store_mem + 2**7 * set_pc
        + 2**8 * store_ind + 2**9 * b_src_ind;
    lookup_assumes(ROM_BUS_ID, [pc, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
        store_offset, jmp_offset1, jmp_offset2, rom_flags]);

    // If the instruction is an external operation, delegate it to the corresponding operation handler
    assumes_operation(op, a, b, c, flag, sel: is_external_op);

    // Memory: the loads of `a` and `b`, and the store of `c`, at their slots within the main step.
    // An indirect access is at `a[0]` plus the instruction's signed offset, of `ind_width` bytes.
    const expr addr1 = b_offset_imm0 + b_src_ind * a[0];
    const expr addr2 = store_offset + store_ind * a[0];
    (store_ind + b_src_ind) * a[1] === 0;
    mem_load(addr: a_offset_imm0, mem_step: main_step_to_mem_step(STEP, 0), value: a,
        sel: a_src_mem);
    mem_load(addr: addr1, mem_step: main_step_to_mem_step(STEP, 1),
        bytes: b_src_ind * (ind_width - 8) + 8, value: b, sel: b_src_mem + b_src_ind);
    mem_store(addr: addr2, mem_step: main_step_to_mem_step(STEP, 2),
        bytes: store_ind * (ind_width - 8) + 8, value: c, sel: store_mem + store_ind);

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

    // The run starts at BOOT_ADDR with c = 0, in segment 0, and ends at END_PC_ADDR with c = 0,
    // where the last segment closes the cycle.
    direct_global_update_proves(MAIN_CONTINUATION_ID, [0, 0, BOOT_ADDR, 0, 0]);
    direct_global_update_assumes(MAIN_CONTINUATION_ID, [0, 1, END_PC_ADDR, 0, 0]);
}
```

The operands are not range-checked: an immediate is a 64-bit value of the program, a
result of the operation bus is 32-bit limbs if its operands are, and so is a result Main computes
itself, or a word of memory, which some row stored. So every row's limbs are 32-bit, by induction
along the run.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-! ## The machine

What Main runs: a state is the program counter, the result `c` of the last instruction, and the
memory, byte by byte. A step runs the instruction at `pc`, on operands that are its immediates,
words of memory, the 8 bytes from a byte address, little-endian (`load8`), or `c`, may store its
result as such a word (`store8`), and moves to the next instruction.
-/

section
variable {p : ℕ}

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

/-- The number of bits of a step of the run. -/
def MAIN_STEP_BITS : ℕ := 36

/-- The most steps a run can take. -/
def MAX_STEPS : ℕ := 2 ^ MAIN_STEP_BITS

/-- The state of the machine: the program counter, the last result, and the memory, byte by byte. -/
@[ext] structure State (p : ℕ) where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ZMod p
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The memory, byte by byte: the byte at each byte address. -/
  mem : ℕ → ℕ

/-- The number of the `w` bytes of `mem` from the byte address `a`, little-endian. -/
def loadN (mem : ℕ → ℕ) (a w : ℕ) : ℕ := ∑ k ∈ Finset.range w, mem (a + k) * 256 ^ k

/-- `mem` with the low `w` bytes of `v` written from the byte address `a`, little-endian. -/
def storeN (mem : ℕ → ℕ) (a v w : ℕ) : ℕ → ℕ :=
  fun x => if a ≤ x ∧ x < a + w then v / 256 ^ (x - a) % 256 else mem x

/-- The word of the 8 bytes of `mem` from the byte address `a`, little-endian. -/
def load8 (mem : ℕ → ℕ) (a : ℕ) : ℕ := loadN mem a 8

/-- `mem` with the word `v` written to the 8 bytes from the byte address `a`, little-endian. -/
def store8 (mem : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ := storeN mem a v 8

/-- Storing `w` bytes keeps every byte a byte. -/
theorem storeN_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v w x : ℕ) : storeN mem a v w x < 256 := by
  unfold storeN
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact h x

/-- A word of bytes is below `2⁶⁴`. -/
theorem load8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) : load8 mem a < 2 ^ 64 := by
  rw [load8, loadN, ← bytesN_eq_sum (fun k => mem (a + k)) 8]
  exact bytesN_lt fun k _ => h _

/-- Storing a word keeps every byte a byte. -/
theorem store8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v x : ℕ) : store8 mem a v x < 256 :=
  storeN_lt h a v 8 x

/-- The word just stored is read back. -/
theorem load8_store8_self (mem : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 2 ^ 64) :
    load8 (store8 mem a v) a = v := by
  have e : load8 (store8 mem a v) a = bytesN (fun k => v / 256 ^ k % 256) 8 := by
    rw [load8, loadN, bytesN_eq_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [store8, storeN, ite_eq_left (show a ≤ a + k ∧ a + k < a + 8 by omega), Nat.add_sub_cancel_left]
  rw [e, bytesN_bytes, Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A word stored elsewhere leaves the word at `b` alone. -/
theorem load8_store8_of_disjoint (mem : ℕ → ℕ) {a b : ℕ} (v : ℕ) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    load8 (store8 mem a v) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [store8, storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + 8) by omega)]

/-- A value stored elsewhere leaves the word at `b` alone. -/
theorem load8_storeN_of_disjoint (mem : ℕ → ℕ) {a b w : ℕ} (v : ℕ) (h : a + w ≤ b ∨ b + 8 ≤ a) :
    load8 (storeN mem a v w) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + w) by omega)]

/-- The word of bytes from `a` as `bytesN`. -/
theorem load8_eq_bytesN (mem : ℕ → ℕ) (a : ℕ) : load8 mem a = bytesN (fun k => mem (a + k)) 8 := by
  rw [load8, loadN, bytesN_eq_sum]

/-- Byte `o` of the word from `a` is the byte at `a + o`. -/
theorem load8_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o : ℕ} (ho : o < 8) :
    load8 mem a / 256 ^ o % 256 = mem (a + o) := by
  rw [load8_eq_bytesN]
  have := bytesN_window (x := fun k => mem (a + k)) (n := 8) (o := o) (w := 1)
    (fun k _ => h _) (by omega)
  simpa [bytesN, Nat.add_assoc] using this

/-- Storing the byte `c` at `a + o` changes the word from `a` by its byte `o`. -/
theorem load8_storeN_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o c : ℕ} (ho : o < 8)
    (hc : c < 256) :
    load8 (storeN mem (a + o) c 1) a + load8 mem a / 256 ^ o % 256 * 256 ^ o =
      load8 mem a + c * 256 ^ o := by
  rw [load8_eq_bytesN, load8_eq_bytesN]
  have := bytesN_replace (x := fun k => mem (a + k)) (y := fun k => storeN mem (a + o) c 1 (a + k))
    (n := 8) (o := o) (w := 1) (fun k _ => h _) (by omega) (by
      intro k _ hk
      simp only [storeN]
      rw [ite_eq_right (show ¬ (a + o ≤ a + k ∧ a + k < a + o + 1) by omega)])
  rw [pow_one] at this
  rw [this]
  congr 2
  simp [bytesN, storeN, Nat.mod_eq_of_lt hc]

/-- Where the run starts: `BOOT_ADDR`, with `c = 0` and an empty memory. -/
def State.boot : State p := ⟨(BOOT_ADDR : ZMod p), 0, fun _ => 0⟩

/-- The source of operand `a`. -/
def Instr.srcA (ins : Instr) (c : ℕ) (mem : ℕ → ℕ) : ℕ :=
  if ins.aSrcImm then ins.aImm else if ins.aSrcMem then load8 mem (ins.aImm % 2 ^ 32) else c

/-- The byte address `a + offset` of an indirect access, from the operand `a`. -/
def indAddr (a : ℕ) (offset : ℤ) : ℕ := ((a : ℤ) + offset).toNat

/-- The source of operand `b`. -/
def Instr.srcB (ins : Instr) (a c : ℕ) (mem : ℕ → ℕ) : ℕ :=
  if ins.bSrcImm then ins.bImm else if ins.bSrcMem then load8 mem (ins.bImm % 2 ^ 32)
  else if ins.bSrcInd then loadN mem (indAddr a ins.bIndOffset) ins.indWidth else c

/-- The result of the instruction. -/
def Instr.result (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opResult ins.op a b else if ins.op = OP_FLAG then 0 else b

/-- The flag of the instruction. -/
def Instr.flag (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opFlag ins.op a b else if ins.op = OP_FLAG then 1 else 0

/-- The memory after the instruction stores its result `c`, if it does. -/
def Instr.store (ins : Instr) (a : ℕ) (mem : ℕ → ℕ) (c : ℕ) : ℕ → ℕ :=
  if ins.storeMem then store8 mem ins.storeOffset c
  else if ins.storeInd then storeN mem (indAddr a ins.storeIndOffset) c ins.indWidth else mem

/-- The next program counter. -/
def nextPc (ins : Instr) (pc : ZMod p) (c flag : ℕ) : ZMod p :=
  (ins.setPc.toNat : ZMod p) * (((c % 2 ^ 32 : ℕ) : ZMod p) + (ins.jmp1 : ZMod p)) +
    (1 - (ins.setPc.toNat : ZMod p)) * (pc + (ins.jmp2 : ZMod p)) +
    (flag : ZMod p) * ((ins.jmp1 : ZMod p) - (ins.jmp2 : ZMod p))

/-- One step: run the instruction at `pc` on its operands, store its result if it does, and move to
the next instruction with its result. -/
def State.step (prog : Program) (s : State p) : State p :=
  let ins := prog.at s.pc
  let a := ins.srcA s.c s.mem
  let b := ins.srcB a s.c s.mem
  let c := ins.result a b
  ⟨nextPc ins s.pc c (ins.flag a b), c, ins.store a s.mem c⟩

/-- The step from `s` writes only the public outputs the public inputs hold: if it runs a
`PUBOUT`, its index is below `NUM_PUBLIC_OUTPUTS` and its value is that public output. -/
def State.OutputAgrees (prog : Program) (publics : ℕ → ZMod p) (s : State p) : Prop :=
  (prog.at s.pc).external = true →
    OpPublic publics (prog.at s.pc).op ((prog.at s.pc).srcA s.c s.mem)
      ((prog.at s.pc).srcB ((prog.at s.pc).srcA s.c s.mem) s.c s.mem)

/-- The first `n` steps of the run of `prog` write only the public outputs the public inputs
hold. -/
def OutputsAgree (prog : Program) (publics : ℕ → ZMod p) (n : ℕ) : Prop :=
  ∀ k < n, ((State.step prog)^[k] State.boot).OutputAgrees prog publics

/-- Step `k` of the run of `prog` writes the value `v` to public output `i`: it runs a `PUBOUT`
with operands `i` and `v`. -/
def WritesOutput (prog : Program) (k i v : ℕ) : Prop :=
  ∃ s : State p, (State.step prog)^[k] State.boot = s ∧
    (prog.at s.pc).external = true ∧ (prog.at s.pc).op = OP_PUBOUT ∧
    (prog.at s.pc).srcA s.c s.mem = i ∧
    (prog.at s.pc).srcB ((prog.at s.pc).srcA s.c s.mem) s.c s.mem = v

/-- Main's continuation bus, `[segment_number, is_last_segment, pc, c[0], c[1]]`, carries no
predicate: that the segments form one chain comes from counting its messages, over the whole system
(`Zisk.Segments`). -/
def mainContinuation : Channel (ZMod p) := Channel.counted "main continuation" 5

end

namespace Main

/-! AIR elements -/
/-- Witness column `a[k]`: the `k`-th 32-bit limb of the first operand. -/
def a (k : ℕ) : Expr := .witness k 0
/-- Witness column `b[k]`: the `k`-th 32-bit limb of the second operand. -/
def b (k : ℕ) : Expr := .witness (2 + k) 0
/-- Witness column `c[k]`: the `k`-th 32-bit limb of the result. -/
def c (k : ℕ) : Expr := .witness (4 + k) 0
/-- Witness column `flag`: the flag the operation returns with its result; when it is `1`, the
branch is taken. -/
def flag : Expr := .witness 6 0
/-- Witness column `pc`: the program counter, the address of the instruction the row runs. -/
def pc : Expr := .witness 7 0
/-- Witness column `a_src_imm`: `1` when `a` is the immediate of the instruction. -/
def aSrcImm : Expr := .witness 8 0
/-- Witness columns `a_imm[k]`, that is `a_offset_imm0` and `a_imm1`: the `k`-th limb of the
immediate of `a`. `a_offset_imm0` is also the address `a` is loaded from. -/
def aImm (k : ℕ) : Expr := .witness (9 + k) 0
/-- Witness column `b_src_imm`: `1` when `b` is the immediate of the instruction. -/
def bSrcImm : Expr := .witness 11 0
/-- Witness columns `b_imm[k]`, that is `b_offset_imm0` and `b_imm1`: the `k`-th limb of the
immediate of `b`. `b_offset_imm0` is also the address `b` is loaded from, or its offset from `a[0]`
when `b` is loaded indirectly. -/
def bImm (k : ℕ) : Expr := .witness (12 + k) 0
/-- Witness column `is_external_op`: `1` when the operation is external, proved on the operation
bus. -/
def isExternalOp : Expr := .witness 14 0
/-- Witness column `op`: the op code of the operation. -/
def op : Expr := .witness 15 0
/-- Witness column `set_pc`: `1` when the instruction makes a computed jump, to `c[0] +
jmp_offset1`. -/
def setPc : Expr := .witness 16 0
/-- Witness column `jmp_offset1`: the offset the next `pc` adds to `pc` when the branch is taken, or
to `c[0]` on a computed jump. -/
def jmp1 : Expr := .witness 17 0
/-- Witness column `jmp_offset2`: the offset the next `pc` adds to `pc` when there is neither a
branch taken nor a computed jump. -/
def jmp2 : Expr := .witness 18 0
/-- Witness column `a_src_mem`: `1` when `a` is loaded from memory, at the address `a_offset_imm0`.
-/
def aSrcMem : Expr := .witness 19 0
/-- Witness column `b_src_mem`: `1` when `b` is loaded from memory, at the address `b_offset_imm0`.
-/
def bSrcMem : Expr := .witness 20 0
/-- Witness column `store_mem`: `1` when `c` is stored to memory, at the address `store_offset`. -/
def storeMem : Expr := .witness 21 0
/-- Witness column `store_offset`: the address `c` is stored to, or its offset from `a[0]` when `c`
is stored indirectly. -/
def storeOffset : Expr := .witness 22 0
/-- Witness column `b_src_ind`: `1` when `b` is loaded indirectly, `ind_width` bytes from `a[0] +
b_offset_imm0`. -/
def bSrcInd : Expr := .witness 23 0
/-- Witness column `store_ind`: `1` when `c` is stored indirectly, its low `ind_width` bytes from
`a[0] + store_offset`. -/
def storeInd : Expr := .witness 24 0
/-- Witness column `ind_width`: the number of bytes of an indirect load or store. -/
def indWidth : Expr := .witness 25 0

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

/-- `STEP = segment_number * N + SEGMENT_STEP`: the step of the whole run. -/
def step (N : ℕ) : Expr := .add (.mul segmentNumber (.const N)) segStep

/-- `next_segment_number = (segment_number + 1) * (1 - is_last_segment)` -/
def nextSegmentNumber : Expr :=
  .mul (.add segmentNumber (.const 1)) (.sub (.const 1) isLastSegment)

/-- `a_src_c = 1 - a_src_imm - a_src_mem` -/
def aSrcC : Expr := .sub (.sub (.const 1) aSrcImm) aSrcMem
/-- `b_src_c = 1 - b_src_imm - b_src_mem - b_src_ind` -/
def bSrcC : Expr := .sub (.sub (.sub (.const 1) bSrcImm) bSrcMem) bSrcInd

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

/-- `rom_flags = 1 + 2 * a_src_imm + 2**2 * a_src_mem + 2**3 * b_src_imm + 2**4 * b_src_mem +
2**5 * is_external_op + 2**6 * store_mem + 2**7 * set_pc + 2**8 * store_ind + 2**9 * b_src_ind` -/
def romFlags : Expr :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.const 1) (.mul (.const 2) aSrcImm))
    (.mul (.const 4) aSrcMem)) (.mul (.const 8) bSrcImm)) (.mul (.const 16) bSrcMem))
    (.mul (.const 32) isExternalOp)) (.mul (.const 64) storeMem)) (.mul (.const 128) setPc))
    (.mul (.const 256) storeInd)) (.mul (.const 512) bSrcInd)

/-- `addr1 = b_offset_imm0 + b_src_ind * a[0]`: the byte address `b` is loaded from. -/
def addr1 : Expr := .add (bImm 0) (.mul bSrcInd (a 0))
/-- `addr2 = store_offset + store_ind * a[0]`: the byte address `c` is stored to. -/
def addr2 : Expr := .add storeOffset (.mul storeInd (a 0))
/-- `sel * (ind_width - 8) + 8`: the bytes of an access, `ind_width` if it is indirect. -/
def bytes (sel : Expr) : Expr := .add (.mul sel (.sub indWidth (.const 8))) (.const 8)

/-- `(store_ind + b_src_ind) * a[1] === 0`: an indirect access reads its address from the low limb
of `a`, so the high one is 0. -/
def indHigh : Expr := .sub (.mul (.add storeInd bSrcInd) (a 1)) (.const 0)

/-- `a_src_c * (a[k] - previous_c) === 0` -/
def srcA (k : ℕ) : Expr := .sub (.mul aSrcC (.sub (a k) (previousC k))) (.const 0)
/-- `b_src_c * (b[k] - previous_c) === 0` -/
def srcB (k : ℕ) : Expr := .sub (.mul bSrcC (.sub (b k) (previousC k))) (.const 0)
/-- `a_src_imm * (a[k] - a_imm[k]) === 0`, with `a_imm = [a_offset_imm0, a_imm1]` -/
def immA (k : ℕ) : Expr := .sub (.mul aSrcImm (.sub (a k) (aImm k))) (.const 0)
/-- `b_src_imm * (b[k] - b_imm[k]) === 0`, with `b_imm = [b_offset_imm0, b_imm1]` -/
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

/-- `lookup_assumes(ROM_BUS_ID, [pc, a_offset_imm0, a_imm1, b_offset_imm0, b_imm1, ind_width, op,
store_offset, jmp_offset1, jmp_offset2, rom_flags])` -/
def readRom : BusTerm :=
  romLookup pc (aImm 0) (aImm 1) (bImm 0) (bImm 1) indWidth op storeOffset jmp1 jmp2 romFlags

/-- `assumes_operation(op, a, b, c, flag, sel: is_external_op)` -/
def assumeOp : BusTerm :=
  assumesOperation op [a 0, a 1] [b 0, b 1] [c 0, c 1] flag isExternalOp

/-- `mem_load(addr: a_offset_imm0, mem_step: main_step_to_mem_step(STEP, 0), value: a,
sel: a_src_mem)` -/
def loadA (N : ℕ) : BusTerm :=
  Mem.memLoad (aImm 0) (Mem.mainStepToMemStep (step N) 0) (.const 8) [a 0, a 1] aSrcMem

/-- `mem_load(addr: addr1, mem_step: main_step_to_mem_step(STEP, 1),
bytes: b_src_ind * (ind_width - 8) + 8, value: b, sel: b_src_mem + b_src_ind)` -/
def loadB (N : ℕ) : BusTerm :=
  Mem.memLoad addr1 (Mem.mainStepToMemStep (step N) 1) (bytes bSrcInd) [b 0, b 1]
    (.add bSrcMem bSrcInd)

/-- `mem_store(addr: addr2, mem_step: main_step_to_mem_step(STEP, 2),
bytes: store_ind * (ind_width - 8) + 8, value: c, sel: store_mem + store_ind)` -/
def storeC (N : ℕ) : BusTerm :=
  Mem.memStore addr2 (Mem.mainStepToMemStep (step N) 2) (bytes storeInd) [c 0, c 1]
    (.add storeMem storeInd)

/-- `direct_update_assumes(MAIN_CONTINUATION_ID,
[segment_number, 0, segment_initial_pc, ...segment_previous_c])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MAIN_CONTINUATION_BUS_ID
    [segmentNumber, .const 0, segmentInitialPc, segmentPreviousC 0, segmentPreviousC 1]

/-- `direct_update_proves(MAIN_CONTINUATION_ID,
[next_segment_number, is_last_segment, segment_next_pc, ...segment_last_c])` -/
def pushEnd : BusTerm :=
  directUpdateProves MAIN_CONTINUATION_BUS_ID
    [nextSegmentNumber, isLastSegment, segmentNextPc, segmentLastC 0, segmentLastC 1]

/-- `direct_global_update_proves(MAIN_CONTINUATION_ID, [0, 0, BOOT_ADDR, 0, 0])`: the push of the
initial state, a global term of the system. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 0, .const BOOT_ADDR, .const 0, .const 0] }

/-- `direct_global_update_assumes(MAIN_CONTINUATION_ID, [0, 1, END_PC_ADDR, 0, 0])`: the pull of
the final state, a global term of the system. -/
def finalState : BusTerm :=
  { kind := .assumes, busId := MAIN_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 1, .const END_PC_ADDR, .const 0, .const 0] }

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
/-- `a_offset_imm0` on row `i`: the low limb of the immediate `a`, and the address `a` is loaded
from. -/
def aOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 9 i
/-- `b_offset_imm0` on row `i`. -/
def bOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 12 i
/-- `a_src_mem` on row `i`. -/
def aSrcMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 19 i
/-- `b_src_mem` on row `i`. -/
def bSrcMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 20 i
/-- `store_mem` on row `i`. -/
def storeMemVal (inst : Instance F) (i : ℕ) : F := inst.witness 21 i
/-- `store_offset` on row `i`. -/
def storeOffsetVal (inst : Instance F) (i : ℕ) : F := inst.witness 22 i
/-- `b_src_ind` on row `i`. -/
def bSrcIndVal (inst : Instance F) (i : ℕ) : F := inst.witness 23 i
/-- `store_ind` on row `i`. -/
def storeIndVal (inst : Instance F) (i : ℕ) : F := inst.witness 24 i
/-- `ind_width` on row `i`. -/
def indWidthVal (inst : Instance F) (i : ℕ) : F := inst.witness 25 i
/-- `addr1` on row `i`: the byte address `b` is loaded from. -/
def addr1Val (inst : Instance F) (i : ℕ) : F := bOffsetVal inst i + bSrcIndVal inst i * aVal inst i 0
/-- `addr2` on row `i`: the byte address `c` is stored to. -/
def addr2Val (inst : Instance F) (i : ℕ) : F :=
  storeOffsetVal inst i + storeIndVal inst i * aVal inst i 0
/-- The bytes of the load of `b` on row `i`. -/
def bytesBVal (inst : Instance F) (i : ℕ) : F := bSrcIndVal inst i * (indWidthVal inst i - 8) + 8
/-- The bytes of the store of `c` on row `i`. -/
def bytesCVal (inst : Instance F) (i : ℕ) : F := storeIndVal inst i * (indWidthVal inst i - 8) + 8
/-- `STEP` on row `i`. -/
def stepVal (N : ℕ) (inst : Instance F) (i : ℕ) : F := inst.airval 1 * N + i

/-- Row `i` runs the instruction at its program counter, a valid one: its `is_external_op`, `op`,
memory flags and addresses are the instruction's. -/
def RowReads {p : ℕ} (prog : Program) (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  (prog.at (pcVal inst i)).Valid ∧
    extVal inst i = ((prog.at (pcVal inst i)).external.toNat : ZMod p) ∧
    opVal inst i = ((prog.at (pcVal inst i)).op : ZMod p) ∧
    aSrcMemVal inst i = ((prog.at (pcVal inst i)).aSrcMem.toNat : ZMod p) ∧
    bSrcMemVal inst i = ((prog.at (pcVal inst i)).bSrcMem.toNat : ZMod p) ∧
    storeMemVal inst i = ((prog.at (pcVal inst i)).storeMem.toNat : ZMod p) ∧
    aOffsetVal inst i = (((prog.at (pcVal inst i)).aImm % 2 ^ 32 : ℕ) : ZMod p) ∧
    bOffsetVal inst i = ((prog.at (pcVal inst i)).bOffset0 : ZMod p) ∧
    storeOffsetVal inst i = ((prog.at (pcVal inst i)).storeOffset0 : ZMod p) ∧
    bSrcIndVal inst i = ((prog.at (pcVal inst i)).bSrcInd.toNat : ZMod p) ∧
    storeIndVal inst i = ((prog.at (pcVal inst i)).storeInd.toNat : ZMod p) ∧
    indWidthVal inst i = ((prog.at (pcVal inst i)).indWidth : ZMod p) ∧
    ((prog.at (pcVal inst i)).bSrcInd = true ∨ (prog.at (pcVal inst i)).storeInd = true →
      aVal inst i 1 = 0)

/-- Row `i` loads what the memory `mem` holds: if it loads `a`, its limbs are 32-bit and stand for
the word of the 8 bytes at its byte address, and the same for `b`; if it loads `b` indirectly, its
address is a number below `2³²`, and `b` stands for the `ind_width` bytes there. -/
def LoadsFrom {p : ℕ} (mem : ℕ → ℕ) (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  (aSrcMemVal inst i = 1 → (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 ∧
    limbs (aVal inst i 0) (aVal inst i 1) = load8 mem (aOffsetVal inst i).val) ∧
  (bSrcMemVal inst i = 1 → (bVal inst i 0).val < 2 ^ 32 ∧ (bVal inst i 1).val < 2 ^ 32 ∧
    limbs (bVal inst i 0) (bVal inst i 1) = load8 mem (bOffsetVal inst i).val) ∧
  (bSrcIndVal inst i = 1 → (bVal inst i 0).val < 2 ^ 32 ∧ (bVal inst i 1).val < 2 ^ 32 ∧
    (addr1Val inst i).val < 2 ^ 32 ∧
    limbs (bVal inst i 0) (bVal inst i 1) = loadN mem (addr1Val inst i).val (indWidthVal inst i).val)

end Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

open Main in
/-- Main on `N` rows, as data: its 26 witness columns, its fixed columns `SEGMENT_L1` and
`SEGMENT_STEP`, its 8 air values, its constraints and its bus terms, transcribed from the PIL in the
module docstring. -/
def mainAir (N : ℕ) : Air where
  name := "Main"
  N := N
  witness := ["a[0]", "a[1]", "b[0]", "b[1]", "c[0]", "c[1]", "flag", "pc", "a_src_imm",
    "a_offset_imm0", "a_imm1", "b_src_imm", "b_offset_imm0", "b_imm1", "is_external_op", "op",
    "set_pc", "jmp_offset1", "jmp_offset2", "a_src_mem", "b_src_mem", "store_mem", "store_offset",
    "b_src_ind", "store_ind", "ind_width"]
  fixed := [firstRow, { name := "SEGMENT_STEP", value := fun r => r }]
  airvals := ["is_last_segment", "segment_number", "segment_initial_pc", "segment_previous_c[0]",
    "segment_previous_c[1]", "segment_next_pc", "segment_last_c[0]", "segment_last_c[1]"]
  constraints := [
    srcA 0, srcB 0, immA 0, immB 0, flagC 0, copybC 0,
    srcA 1, srcB 1, immA 1, immB 1, flagC 1, copybC 1,
    flagFlag, copybFlag, flagSetPc, setPcC1, pcExpected,
    boolean flag, boolean aSrcImm, boolean bSrcImm, boolean isExternalOp, boolean setPc,
    initialPc, lastPc, lastC 0, lastC 1, boolean isLastSegment,
    boolean aSrcMem, boolean bSrcMem, boolean storeMem, boolean bSrcInd, boolean storeInd, indHigh]
  busTerms := [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom, loadA N, loadB N,
    storeC N, pullStart, pushEnd]

/-! ## Reading a row -/

namespace Main

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The first fixed column of Main is `SEGMENT_L1`, `1` on the first row only. -/
theorem hL1 : (mainAir N).fixed[0]? = some firstRow := rfl

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `previous_c` reads on row `i`. -/
theorem eval_previousC {k : ℕ} (hi : i < N) :
    (previousC k).eval ((mainAir N).env publics inst) i = prevCVal inst i k := by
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
    expectedPc.eval ((mainAir N).env publics inst) (i + 1) = nextPcVal inst i := by
  simp [expectedPc, setPcPrev, cPrev, jmp1Prev, jmp2Prev, pcPrev, flagPrev, nextPcVal, setPcVal,
    cVal, jmp1Val, jmp2Val, pcVal, flagVal,
    Air.eval_witness_prev _ _ (show i + 1 < (mainAir N).N from hi)]

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_L1` on the first row. -/
theorem eval_L1_first (hN : 0 < N) : L1.eval ((mainAir N).env publics inst) 0 = 1 := by
  rw [L1, eval_firstRow hL1 (show 0 < (mainAir N).N from hN)]
  simp

omit [Fact (2 ^ 36 < p)] in
/-- `SEGMENT_LAST` on the last row. -/
theorem eval_LN_last (hN : 0 < N) : LN.eval ((mainAir N).env publics inst) (N - 1) = 1 := by
  rw [LN, eval_firstRow_next hL1 (show N - 1 < (mainAir N).N by simp [mainAir]; omega)]
  simp [mainAir]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `next_pc` reads on row `i`. -/
theorem eval_nextPc
    (hi : i < N) : nextPc.eval ((mainAir N).env publics inst) i = nextPcVal inst i := by
  simp [nextPc, nextPcVal, c, pc, flag, setPc, jmp1, jmp2, cVal, pcVal, flagVal, setPcVal,
    jmp1Val, jmp2Val, Air.eval_witness_cur _ _ (show i < (mainAir N).N from hi)]

omit [Fact (2 ^ 36 < p)] in
/-- A boolean column is 0 or 1. -/
theorem eval_bool {x : Expr} (hc : (mainAir N).ConstraintsHold publics inst)
    (hx : boolean x ∈ (mainAir N).constraints) (hi : i < N) :
    x.eval ((mainAir N).env publics inst) i = 0 ∨ x.eval ((mainAir N).env publics inst) i = 1 := by
  have e := hc _ hx i hi
  simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
    sub_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- What `STEP` reads on row `i`. -/
theorem eval_step
    (hi : i < N) : (step N).eval ((mainAir N).env publics inst) i = stepVal N inst i := by
  simp [step, segmentNumber, segStep, stepVal, Air.env, mainAir, rowAt_zero hi]

omit [Fact (2 ^ 36 < p)] in
/-- The operation is pulled with selector `is_external_op`: 0 or 1. -/
theorem assumeOp_sel (hc : (mainAir N).ConstraintsHold publics inst) (hi : i < N) :
    assumeOp.mult.eval ((mainAir N).env publics inst) i = 0 ∨
      assumeOp.mult.eval ((mainAir N).env publics inst) i = 1 :=
  eval_bool hc (x := isExternalOp) (by simp [mainAir]) hi

end Main

/-! ## One row is one step -/

omit [Fact (2 ^ 36 < p)] in
/-- An operand is read from where the instruction says: its 64-bit immediate, a word of memory, or
the previous result. Either way it is 32-bit limbs, if the previous result and the word are. -/
theorem operand_src {srcImm srcMem : Bool} {imm m : ℕ} (hp : 2 ^ 32 < p) (himm : imm < 2 ^ 64)
    (hexcl : srcImm = true → srcMem = false)
    {sI sM x0 x1 i0 i1 c0 c1 : ZMod p} (hsI : sI = (srcImm.toNat : ZMod p))
    (hsM : sM = (srcMem.toNat : ZMod p))
    (hi0 : i0 = ((imm % 2 ^ 32 : ℕ) : ZMod p)) (hi1 : i1 = ((imm / 2 ^ 32 : ℕ) : ZMod p))
    (hsrc0 : (1 - sI - sM) * (x0 - c0) = 0) (hsrc1 : (1 - sI - sM) * (x1 - c1) = 0)
    (himm0 : sI * (x0 - i0) = 0) (himm1 : sI * (x1 - i1) = 0)
    (hc0 : c0.val < 2 ^ 32) (hc1 : c1.val < 2 ^ 32)
    (hmem : srcMem = true → x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = m) :
    x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧
      limbs x0 x1 = if srcImm then imm else if srcMem then m else limbs c0 c1 := by
  cases srcImm <;> cases srcMem
  · simp only [Bool.toNat_false, Nat.cast_zero] at hsI hsM
    subst hsI hsM
    simp only [sub_zero, one_mul, sub_eq_zero] at hsrc0 hsrc1
    subst hsrc0 hsrc1
    exact ⟨hc0, hc1, by simp⟩
  · obtain ⟨h0, h1, h⟩ := hmem rfl
    exact ⟨h0, h1, by simpa using h⟩
  · simp only [Bool.toNat_true, Nat.cast_one] at hsI
    subst hsI
    simp only [one_mul, sub_eq_zero] at himm0 himm1
    subst himm0 himm1 hi0 hi1
    obtain ⟨h, b0, b1⟩ := limbs_split hp himm
    exact ⟨b0, b1, by simpa using h⟩
  · exact absurd (hexcl rfl) (by decide)

omit [Fact (2 ^ 36 < p)] in
/-- An indirect address read as a number: if `offset + a` is, in the field, a number below `2³²`,
then it is that number, `a + offset` without wrapping. -/
theorem indAddr_of_field (hp : 2 ^ 34 < p) {a X : ℕ} {off : ℤ} (ha : a < 2 ^ 32)
    (hoff : off.natAbs < 2 ^ 32) (hX : X < 2 ^ 32)
    (h : (off : ZMod p) + (a : ZMod p) = (X : ZMod p)) : indAddr a off = X := by
  have e := intCast_inj (p := p) (a := (a : ℤ) + off) (b := X) (by push_cast; linear_combination h)
    (by rw [abs_lt]; constructor <;> omega)
  simp only [indAddr, e, Int.toNat_natCast]

open Main in
/-- Row `i` of an instance is one step of the machine, from any memory its loads agree with: from
its program counter, the previous result in 32-bit limbs and that memory, a step reaches `next_pc`,
the row's result, also in 32-bit limbs, and the memory with the result stored, if it is; and its
operands are the step's. It needs the row's constraints and its guarantees on the operation bus
and the ROM bus. -/
theorem mainAir_step (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels [OPERATION_BUS_ID, ROM_BUS_ID] publics inst)
    {i : ℕ} (hi : i < N) (h0 : (prevCVal inst i 0).val < 2 ^ 32)
    (h1 : (prevCVal inst i 1).val < 2 ^ 32) (mem : ℕ → ℕ) (hload : LoadsFrom mem inst i) :
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      State.step prog ⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem⟩ =
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1),
          (prog.at (pcVal inst i)).store (limbs (aVal inst i 0) (aVal inst i 1)) mem
            (limbs (cVal inst i 0) (cVal inst i 1))⟩ ∧
      (⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem⟩ : State p).OutputAgrees
        prog publics ∧
      limbs (aVal inst i 0) (aVal inst i 1) =
        (prog.at (pcVal inst i)).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem ∧
      limbs (bVal inst i 0) (bVal inst i 1) =
        (prog.at (pcVal inst i)).srcB (limbs (aVal inst i 0) (aVal inst i 1))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem ∧
      (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  have holds (e : Expr) (he : e ∈ (mainAir N).constraints) :
      e.eval ((mainAir N).env publics inst) i = 0 := hc e he i hi'
  -- the row runs the instruction of the ROM row `r`
  obtain ⟨r, hr, hpc, ha0, ha1, hb0, hb1, hw, hop, hst, hj1, hj2, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      (by simp [readRom]) hi')
  simp only [Main.pc, aImm, bImm, Main.op, storeOffset, jmp1, jmp2, indWidth,
    Air.eval_witness_cur _ _ hi'] at hpc ha0 ha1 hb0 hb1 hw hop hst hj1 hj2
  have hv := hprog.instr r hr
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addr hr hpc.symm
  -- its flags, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env publics inst) i *
        (1 - x.eval ((mainAir N).env publics inst) i) = 0 := by
    have e := holds _ hx
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  have b1 := bool aSrcImm (by simp [mainAir])
  have b2 := bool aSrcMem (by simp [mainAir])
  have b3 := bool bSrcImm (by simp [mainAir])
  have b4 := bool bSrcMem (by simp [mainAir])
  have b5 := bool isExternalOp (by simp [mainAir])
  have b6 := bool storeMem (by simp [mainAir])
  have b7 := bool setPc (by simp [mainAir])
  have b8 := bool storeInd (by simp [mainAir])
  have b9 := bool bSrcInd (by simp [mainAir])
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨dA, dAM, dB, dBM, dE, dSM, dS, dSI, dBI⟩ :=
    (prog.instr r).flags_decode (by omega) b1 b2 b3 b4 b5 b6 b7 b8 b9 hfl
  simp only [aSrcImm, aSrcMem, bSrcImm, bSrcMem, isExternalOp, storeMem, setPc, storeInd, bSrcInd,
    Air.eval_witness_cur _ _ hi'] at dA dAM dB dBM dE dSM dS dSI dBI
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
  have ih := row indHigh (by simp [mainAir])
  simp only [srcA, srcB, immA, immB, aSrcC, bSrcC, indHigh, Main.a, Main.b, aImm, bImm, aSrcImm,
    bSrcImm, aSrcMem, bSrcMem, bSrcInd, storeInd, Expr.eval_sub', Expr.eval_mul', Expr.eval_add',
    Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi',
    eval_previousC hi] at sa0 sa1 sb0 sb1 ia0 ia1 ib0 ib1 ih
  -- a load reads the word at the instruction's address
  have hoffA : (aOffsetVal inst i).val = (prog.instr r).aImm % 2 ^ 32 := by
    rw [aOffsetVal, show inst.witness 9 i = _ from ha0, val_natCast_of_lt]
    have := Nat.mod_lt (prog.instr r).aImm (show 0 < 2 ^ 32 by norm_num); omega
  have loadA : (prog.instr r).aSrcMem = true → (inst.witness 0 i).val < 2 ^ 32 ∧
      (inst.witness 1 i).val < 2 ^ 32 ∧ limbs (inst.witness 0 i) (inst.witness 1 i) =
        load8 mem ((prog.instr r).aImm % 2 ^ 32) := by
    intro h
    rw [← hoffA]
    exact hload.1 (by rw [aSrcMemVal, dAM, h]; simp)
  obtain ⟨xa0, xa1, hA⟩ := operand_src (by omega) hv.aImm hv.aSrc dA dAM ha0 ha1 sa0 sa1 ia0 ia1
    h0 h1 loadA
  -- operand `b`: as `a`, or loaded indirectly from `a + offset`
  have hB : (inst.witness (2 + 0) i).val < 2 ^ 32 ∧ (inst.witness (2 + 1) i).val < 2 ^ 32 ∧
      limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i) =
        (prog.instr r).srcB (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem := by
    cases hind : (prog.instr r).bSrcInd
    · -- not indirect: an immediate, a word of memory or the previous result
      rw [hind, Bool.toNat_false, Nat.cast_zero] at dBI
      rw [dBI, sub_zero] at sb0 sb1
      have hb0' : inst.witness 12 i = (((prog.instr r).bImm % 2 ^ 32 : ℕ) : ZMod p) := by
        rw [hb0, Instr.bOffset0, hind]
        simp only [Bool.false_eq_true, ite_false, Int.cast_natCast]
      have hoffB : (bOffsetVal inst i).val = (prog.instr r).bImm % 2 ^ 32 := by
        rw [bOffsetVal, hb0', val_natCast_of_lt]
        have := Nat.mod_lt (prog.instr r).bImm (show 0 < 2 ^ 32 by norm_num); omega
      have loadB : (prog.instr r).bSrcMem = true → (inst.witness (2 + 0) i).val < 2 ^ 32 ∧
          (inst.witness (2 + 1) i).val < 2 ^ 32 ∧
          limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i) =
            load8 mem ((prog.instr r).bImm % 2 ^ 32) := by
        intro h
        rw [← hoffB]
        exact hload.2.1 (by rw [bSrcMemVal, dBM, h]; simp)
      obtain ⟨xb0, xb1, hB⟩ := operand_src (by omega) hv.bImm hv.bSrc dB dBM hb0' hb1 sb0 sb1
        ib0 ib1 h0 h1 loadB
      refine ⟨xb0, xb1, ?_⟩
      rw [hB]
      simp only [Instr.srcB, hind, Bool.false_eq_true, ite_false]
    · -- indirect: the `ind_width` bytes at `a + offset`, with `a` its low limb
      obtain ⟨hI, hM⟩ := hv.bInd hind
      rw [hind, Bool.toNat_true, Nat.cast_one] at dBI
      obtain ⟨xb0, xb1, haddr, hload⟩ := hload.2.2 (by rw [bSrcIndVal, dBI])
      have ha1z : inst.witness 1 i = 0 := by
        rw [dBI] at ih
        have hS : inst.witness 24 i = 0 ∨ inst.witness 24 i = 1 := by
          have h := b8
          simp only [storeInd, Air.eval_witness_cur _ _ hi'] at h
          rcases mul_eq_zero.1 h with h' | h'
          · exact .inl h'
          · exact .inr (sub_eq_zero.1 h').symm
        have h2 : (2 : ZMod p) ≠ 0 := fun h => by
          have := natCast_inj (p := p) (m := 2) (n := 0) (by omega) (by omega) (by simpa using h)
          omega
        rcases hS with h' | h' <;> rw [h'] at ih
        · simpa using ih
        · rcases mul_eq_zero.1 ih with h | h
          · exact absurd (by linear_combination h) h2
          · exact h
      have ea : limbs (inst.witness 0 i) (inst.witness 1 i) = (inst.witness 0 i).val := by
        simp [limbs, ha1z]
      have eaddr : (addr1Val inst i).val =
          indAddr (limbs (inst.witness 0 i) (inst.witness 1 i)) (prog.instr r).bIndOffset := by
        rw [ea]
        refine (indAddr_of_field (lt_trans (by norm_num) hp) xa0 hv.bIndOffset haddr ?_).symm
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        simp only [addr1Val, bOffsetVal, bSrcIndVal, aVal, hb0, Instr.bOffset0, hind, ite_true, dBI,
          one_mul]
      have ewidth : (indWidthVal inst i).val = (prog.instr r).indWidth := by
        rw [indWidthVal, hw, val_natCast_of_lt]
        rcases hv.indWidth with h | h | h | h <;> rw [h] <;> omega
      refine ⟨xb0, xb1, ?_⟩
      simp only [bVal] at hload
      rw [hload, eaddr, ewidth]
      simp only [Instr.srcB, hind, hI, hM, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨xb0, xb1, hB⟩ := hB
  -- an external operation: the operation bus's guarantee
  have opg (hext : (prog.instr r).external = true) :
      (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
        limbs (cVal inst i 0) (cVal inst i 1) = opResult (prog.instr r).op
          (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) ∧
        flagVal inst i = (opFlag (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) : ZMod p) ∧
        OpPublic publics (prog.instr r).op (limbs (inst.witness 0 i) (inst.witness 1 i))
          (limbs (inst.witness (2 + 0) i) (inst.witness (2 + 1) i)) := by
    have dE' : isExternalOp.eval ((mainAir N).env publics inst) i = 1 := by
      simp only [isExternalOp, Air.eval_witness_cur _ _ hi']
      rw [dE, hext, Bool.toNat_true, Nat.cast_one]
    have g := BusTerm.assumes_guarantees (t := assumeOp) h_op rfl
      (by simpa [assumeOp] using dE') rfl
      (Air.guarantees_of_rowTerm hg (t := assumeOp) (by simp [Air.rowTerms, mainAir, assumeOp])
        (by simp [assumeOp]) hi')
    simp [operation, assumeOp, Main.op, Main.a, Main.b, Main.c, flag,
      Air.eval_witness_cur _ _ hi'] at g
    have hmod := hv.external hext
    obtain ⟨gc0, gc1, gspec⟩ := g (by
      rw [hop, val_natCast_of_lt (by have := lt_of_mem_modelledOps hmod; omega)]; exact hmod)
      xa0 xa1 xb0 xb1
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
  have hA' : (prog.instr r).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem =
      limbs (inst.witness 0 i) (inst.witness 1 i) := by rw [hA]; rfl
  refine ⟨c0, c1, ?_, ?_, ?_, ?_⟩
  · -- the low limb of `c` is `c[0]`
    have hlow : ((limbs (cVal inst i 0) (cVal inst i 1) % 2 ^ 32 : ℕ) : ZMod p) =
        cVal inst i 0 := by
      rw [limbs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c0, ZMod.natCast_zmod_val]
    simp only [State.step, hat]
    rw [hA', ← hB, hC]
    ext
    · simp only [nextPc, nextPcVal, hlow, ← hF, setPcVal, jmp1Val, jmp2Val, ← dS, ← hj1, ← hj2]
    · rfl
    · rfl
  · -- a `PUBOUT` writes the public output of its index
    simp only [State.OutputAgrees, hat]
    rw [hA', ← hB]
    exact fun hext => (opg hext).2.2.2.2
  · -- the operands
    rw [hat]
    exact hA
  · rw [hat]
    exact ⟨hB, xa0, xa1⟩

open Main in
/-- Row `i` of an instance reads the instruction at its program counter, a valid one, from its
constraints and its guarantee on the ROM bus. -/
theorem mainAir_reads (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels [ROM_BUS_ID] publics inst) {i : ℕ} (hi : i < N) :
    RowReads prog inst i := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  -- the row reads the ROM row `r`
  obtain ⟨r, hr, hpc, ha0, -, hb0, -, hw, hop, hst, -, -, hfl⟩ := romLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, mainAir, readRom])
      (by simp [readRom]) hi')
  simp only [Main.pc, aImm, bImm, Main.op, storeOffset, indWidth, Air.eval_witness_cur _ _ hi']
    at hpc ha0 hb0 hw hop hst
  have hat : prog.at (pcVal inst i) = prog.instr r := prog.at_eq hprog.addr hr hpc.symm
  -- its flags, unpacked
  have bool (x : Expr) (hx : boolean x ∈ (mainAir N).constraints) :
      x.eval ((mainAir N).env publics inst) i *
        (1 - x.eval ((mainAir N).env publics inst) i) = 0 := by
    have e := hc _ hx i hi'
    simpa only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one, Int.cast_zero,
      sub_zero] using e
  simp only [romFlags, Expr.eval_add', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_ofNat] at hfl
  obtain ⟨-, dAM, -, dBM, dE, dSM, -, dSI, dBI⟩ := (prog.instr r).flags_decode (by omega)
    (bool aSrcImm (by simp [mainAir])) (bool aSrcMem (by simp [mainAir]))
    (bool bSrcImm (by simp [mainAir])) (bool bSrcMem (by simp [mainAir]))
    (bool isExternalOp (by simp [mainAir])) (bool storeMem (by simp [mainAir]))
    (bool setPc (by simp [mainAir])) (bool storeInd (by simp [mainAir]))
    (bool bSrcInd (by simp [mainAir])) hfl
  simp only [aSrcMem, bSrcMem, isExternalOp, storeMem, storeInd, bSrcInd,
    Air.eval_witness_cur _ _ hi'] at dAM dBM dE dSM dSI dBI
  -- an indirect access has `a[1] = 0`
  have ih := hc indHigh (by simp [mainAir]) i hi'
  simp only [indHigh, Main.a, storeInd, bSrcInd, Expr.eval_sub', Expr.eval_mul', Expr.eval_add',
    Expr.eval_const, Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi', dSI, dBI] at ih
  have hind : (prog.instr r).bSrcInd = true ∨ (prog.instr r).storeInd = true → aVal inst i 1 = 0 := by
    intro h
    have hv := hprog.instr r hr
    have hpos : ((prog.instr r).storeInd.toNat : ZMod p) + ((prog.instr r).bSrcInd.toNat : ZMod p) ≠
        0 := by
      rw [← Nat.cast_add]
      intro h0
      have t1 := Bool.toNat_le (prog.instr r).storeInd
      have t2 := Bool.toNat_le (prog.instr r).bSrcInd
      have := natCast_inj (p := p) (m := (prog.instr r).storeInd.toNat + (prog.instr r).bSrcInd.toNat)
        (n := 0) (by omega) (by omega) (by rw [Nat.cast_zero]; exact h0)
      rcases h with h | h <;> simp [h] at this
    exact (mul_eq_zero.1 ih).resolve_left hpos
  rw [RowReads, hat]
  exact ⟨hprog.instr r hr, dE, hop, dAM, dBM, dSM, ha0, hb0, hst, dBI, dSI, hw, hind⟩

/-! ## What an instance establishes -/

open Main in
/-- What an instance of Main establishes about its rows, with the public inputs `publics`, when the
ROM bus means the ROM of `prog`. -/
structure MainSpec (N : ℕ) (prog : Program) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    Prop where
  /-- Every row is one step of the machine, from any memory its loads agree with: from its program
  counter, the previous result in 32-bit limbs and the memory, a step reaches `next_pc`, the row's
  result in 32-bit limbs, and the memory with it stored, if it is; it writes only the public
  outputs the public inputs hold; and its operands are the step's. -/
  step : ∀ i < N, (prevCVal inst i 0).val < 2 ^ 32 → (prevCVal inst i 1).val < 2 ^ 32 →
    ∀ mem, LoadsFrom mem inst i →
    (cVal inst i 0).val < 2 ^ 32 ∧ (cVal inst i 1).val < 2 ^ 32 ∧
      State.step prog ⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem⟩ =
        ⟨nextPcVal inst i, limbs (cVal inst i 0) (cVal inst i 1),
          (prog.at (pcVal inst i)).store (limbs (aVal inst i 0) (aVal inst i 1)) mem
            (limbs (cVal inst i 0) (cVal inst i 1))⟩ ∧
      (⟨pcVal inst i, limbs (prevCVal inst i 0) (prevCVal inst i 1), mem⟩ : State p).OutputAgrees
        prog publics ∧
      limbs (aVal inst i 0) (aVal inst i 1) =
        (prog.at (pcVal inst i)).srcA (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem ∧
      limbs (bVal inst i 0) (bVal inst i 1) =
        (prog.at (pcVal inst i)).srcB (limbs (aVal inst i 0) (aVal inst i 1))
          (limbs (prevCVal inst i 0) (prevCVal inst i 1)) mem ∧
      (aVal inst i 0).val < 2 ^ 32 ∧ (aVal inst i 1).val < 2 ^ 32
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
  /-- Every row reads the instruction at its program counter. -/
  reads : ∀ i < N, RowReads prog inst i

open Main in
/-- The rows of an instance, from its constraints and its guarantees on the operation bus, the
segment number's range bus and the ROM bus. -/
theorem mainSpec_of (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      publics inst) :
    MainSpec N prog publics inst := by
  constructor
  · intro i hi h0 h1 mem hload
    exact mainAir_step N prog channels h_op h_rom hprog publics inst hc (hg.mono (by simp)) hi
      h0 h1 mem hload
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
  · -- every row: what it reads, whatever the memory and the previous result
    intro i hi
    exact mainAir_reads N prog channels h_rom hprog publics inst hc (hg.mono (by simp)) hi

/-! ## Bounds -/

section
open Main
variable {N : ℕ}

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

end

/-! ## Soundness -/

section
open Main
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of Main on the operation bus is its operation pull, on some row. -/
theorem mainAir_mem_operation (hx : x ∈ (mainAir N).interactions publics inst)
    (h_bus : x.busId = OPERATION_BUS_ID) :
    ∃ j < N, x = assumeOp.eval ((mainAir N).env publics inst) j := by
  obtain ⟨t, ht, ⟨hscope, j, hj, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨j, hj, ?_⟩
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h_bus (rangeBusId_ne_of_lt (by decide) _ _)
    · rfl
    all_goals simp [readRom, loadA, loadB, storeC, pullStart, pushEnd, ROM_BUS_ID, MEMORY_BUS_ID,
      OPERATION_BUS_ID] at h_bus hscope
  · exfalso
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [assumeOp, readRom, loadA, loadB, storeC, pullStart, pushEnd,
      MAIN_CONTINUATION_BUS_ID, OPERATION_BUS_ID] at h_bus hscope

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of Main on the continuation bus is its start pull or its end push. -/
theorem mainAir_mem_continuation (hx : x ∈ (mainAir N).interactions publics inst)
    (h_bus : x.busId = MAIN_CONTINUATION_BUS_ID) :
    x = pullStart.eval ((mainAir N).env publics inst) 0 ∨ x =
        pushEnd.eval ((mainAir N).env publics inst) 0 := by
  obtain ⟨t, ht, ⟨hscope, _, _, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · exfalso
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
    all_goals simp [assumeOp, readRom, loadA, loadB, storeC, pullStart, pushEnd, ROM_BUS_ID,
      MEMORY_BUS_ID, OPERATION_BUS_ID, MAIN_CONTINUATION_BUS_ID] at h_bus hscope
  · simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inl rfl | exact .inr rfl |
      simp [assumeOp, readRom, loadA, loadB, storeC] at hscope

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of Main on the memory bus is the load of `a`, the load of `b` or the store
of `c`, on some row. -/
theorem mainAir_mem_memory (hx : x ∈ (mainAir N).interactions publics inst)
    (h_bus : x.busId = MEMORY_BUS_ID) :
    ∃ j < N, x = (loadA N).eval ((mainAir N).env publics inst) j ∨
      x = (loadB N).eval ((mainAir N).env publics inst) j ∨ x =
          (storeC N).eval ((mainAir N).env publics inst) j := by
  obtain ⟨t, ht, ⟨hscope, j, hj, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨j, hj, ?_⟩
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h_bus (rangeBusId_ne_of_lt (by decide) _ _)
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) |
      simp [assumeOp, readRom, pullStart, pushEnd, ROM_BUS_ID, MEMORY_BUS_ID,
        OPERATION_BUS_ID] at h_bus hscope
  · exfalso
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [assumeOp, readRom, loadA, loadB, storeC, pullStart, pushEnd,
      MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID] at h_bus hscope

end

omit [Fact (2 ^ 36 < p)] in
/-- Main's interactions, on any row and once per instance, add no requirement on the buses it
uses, given its constraints: its pulls have selectors 0 or 1, and the memory and continuation
buses only count. -/
theorem mainAir_requirements (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID =
      mainContinuation.toRaw)
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : (mainAir N).ConstraintsHold publics inst) {t : BusTerm}
    (ht : t ∈ (mainAir N).busTerms) {i : ℕ} (hi : t.scope = .row → i < N) :
    (t.eval ((mainAir N).env publics inst) i).Requirements (channels t.busId) publics := by
  simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rangeCheck_requirements h_seg _ _ _
  · exact BusTerm.assumes_requirements h_op rfl (Main.assumeOp_sel hc (hi rfl))
  · exact romLookup_requirements h_rom _ _ _ _ _ _ _ _ _ _ _ _ _
  all_goals exact BusTerm.counted_requirements (by assumption)

open Main in
/-- Main is sound in every system that gives the operation bus, the segment number's range bus
and the ROM bus their meanings, and where the memory and continuation buses only count, for a
valid program. -/
theorem mainAir_soundness (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID =
      mainContinuation.toRaw)
    (hprog : prog.Valid p) :
    (mainAir N).Soundness channels [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID]
      (MainSpec N prog) := by
  apply Air.soundness_of_rows
  · intro publics inst hc _ i hi x hx
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    exact mainAir_requirements N prog channels h_op h_seg h_rom h_mem h_cont publics inst hc ht
      fun _ => hi
  · intro publics inst hc _ x hx
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hscope⟩, rfl⟩ := hx
    exact mainAir_requirements N prog channels h_op h_seg h_rom h_mem h_cont publics inst hc ht
      fun h => by simp [h] at hscope
  · exact fun inst hc hg => mainSpec_of N prog channels h_op h_seg h_rom hprog inst hc hg

/-! ## What Main counts

Main's continuation bus and the memory bus carry no predicate: the system counts their messages
(`FormalSystem.matched`). On its continuation bus, a Main instance pulls where its segment starts
and pushes where it ends. On the memory bus, it pulls its accesses: the loads of `a` and `b` and the
store of `c` of every row that makes them.
-/

namespace Main

/-- The memory step of the `k`-th access of row `i`, `main_step_to_mem_step(STEP, k)`, as a
number: `RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * STEP + k`. -/
def memStepVal (N : ℕ) (inst : Instance (ZMod p)) (i k : ℕ) : ℕ :=
  1 + 4 * ((inst.airval 1).val * N + i) + k

/-- The memory accesses of row `i`, those it makes: the load of `a`, the load of `b` and the store
of `c`. -/
def rowAccessesW (N : ℕ) (inst : Instance (ZMod p)) (i : ℕ) :
    List (MemAccess (ZMod p × ZMod p) × ZMod p) :=
  (if aSrcMemVal inst i = 1 then
    [(⟨false, (aOffsetVal inst i).val, memStepVal N inst i 0, (aVal inst i 0, aVal inst i 1)⟩, 8)]
  else []) ++
  (if bSrcMemVal inst i + bSrcIndVal inst i = 1 then
    [(⟨false, (addr1Val inst i).val, memStepVal N inst i 1, (bVal inst i 0, bVal inst i 1)⟩,
      bytesBVal inst i)]
  else []) ++
  (if storeMemVal inst i + storeIndVal inst i = 1 then
    [(⟨true, (addr2Val inst i).val, memStepVal N inst i 2, (cVal inst i 0, cVal inst i 1)⟩,
      bytesCVal inst i)]
  else [])

/-- The memory accesses of row `i`, those it makes. -/
def rowAccesses (N : ℕ) (inst : Instance (ZMod p)) (i : ℕ) : List (MemAccess (ZMod p × ZMod p)) :=
  (rowAccessesW N inst i).map Prod.fst

/-- The messages of the memory accesses of row `i`, with their widths. -/
def rowMsgs (N : ℕ) (inst : Instance (ZMod p)) (i : ℕ) : List (Array (ZMod p)) :=
  (rowAccessesW N inst i).map fun x => accessMsgW x.1 x.2

/-- The messages of the memory accesses of an instance, row by row. -/
def msgs (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range N).flatMap (rowMsgs N inst)

/-- The memory accesses of an instance, row by row. -/
def accesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  (List.range N).flatMap (rowAccesses N inst)

end Main

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
open Main

omit [Fact (2 ^ 36 < p)] in
/-- The row terms of Main. -/
theorem mainAir_rowTerms :
    (mainAir N).rowTerms = [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom,
      loadA N, loadB N, storeC N] := by
  simp [Air.rowTerms, mainAir, assumeOp, readRom, loadA, loadB, storeC, pullStart, pushEnd]

omit [Fact (2 ^ 36 < p)] in
/-- What the `k`-th memory step reads on row `i`. -/
theorem eval_memStep {i : ℕ} (hi : i < N) (k : ℕ) :
    (Mem.mainStepToMemStep (step N) k).eval ((mainAir N).env publics inst) i =
      (memStepVal N inst i k : ZMod p) := by
  rw [Mem.mainStepToMemStep, Expr.eval_add', Expr.eval_add', Expr.eval_mul', eval_step hi]
  simp [memStepVal, stepVal, RESERVED_MEM_STEPS, MAX_MEM_STEPS_PER_MAIN_STEP]

omit [Fact (2 ^ 36 < p)] in
/-- On a row that reads a valid instruction, `b` comes from at most one place in memory, and `c`
goes to at most one: their selectors are 0 or 1. -/
theorem sel_bits {prog : Program} {i : ℕ} (hr : RowReads prog inst i) :
    (bSrcMemVal inst i + bSrcIndVal inst i = 0 ∨ bSrcMemVal inst i + bSrcIndVal inst i = 1) ∧
    (storeMemVal inst i + storeIndVal inst i = 0 ∨ storeMemVal inst i + storeIndVal inst i = 1) := by
  obtain ⟨hv, -, -, -, hBM, hSM, -, -, -, hBI, hSI, -⟩ := hr
  rw [hBM, hBI, hSM, hSI]
  constructor
  · cases h : (prog.at (pcVal inst i)).bSrcInd
    · cases (prog.at (pcVal inst i)).bSrcMem <;> simp
    · simp [(hv.bInd h).2]
  · cases h : (prog.at (pcVal inst i)).storeInd
    · cases (prog.at (pcVal inst i)).storeMem <;> simp
    · simp [hv.storeKind h]

/-- On one row, Main pulls its accesses from the memory bus, and pushes nothing there. -/
theorem mainAir_countP_row_memory {prog : Program}
    (hc : (mainAir N).ConstraintsHold publics inst) {i : ℕ}
    (hi : i < N) (hr : RowReads prog inst i) (m : Array (ZMod p)) :
    ((mainAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) =
      (rowMsgs N inst i).count m ∧
    ((mainAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  have one_ne := one_ne_neg_one (p := p) (by omega)
  have bA := eval_bool hc (x := aSrcMem) (by simp [mainAir]) hi
  simp only [aSrcMem, Air.eval_witness_cur _ _ hi'] at bA
  obtain ⟨bB, bC⟩ := sel_bits hr
  have eA : (loadA N).eval ((mainAir N).env publics inst) i = ⟨MEMORY_BUS_ID, -aSrcMemVal inst i,
      accessMsgW ⟨false, (aOffsetVal inst i).val, memStepVal N inst i 0,
        (aVal inst i 0, aVal inst i 1)⟩ 8⟩ := by
    simp [BusTerm.eval, loadA, BusKind.sign, accessMsgW, eval_memStep hi, aSrcMem, aImm, Main.a,
      aSrcMemVal, aOffsetVal, aVal, Air.eval_witness_cur _ _ hi']
  have eB : (loadB N).eval ((mainAir N).env publics inst) i =
      ⟨MEMORY_BUS_ID, -(bSrcMemVal inst i + bSrcIndVal inst i),
        accessMsgW ⟨false, (addr1Val inst i).val, memStepVal N inst i 1,
          (bVal inst i 0, bVal inst i 1)⟩ (bytesBVal inst i)⟩ := by
    simp [BusTerm.eval, loadB, BusKind.sign, accessMsgW, eval_memStep hi, bSrcMem, bSrcInd, bImm,
      Main.a, Main.b, addr1, bytes, indWidth, bSrcMemVal, bSrcIndVal, addr1Val, bOffsetVal, aVal,
      bVal, bytesBVal, indWidthVal, Air.eval_witness_cur _ _ hi']
  have eC : (storeC N).eval ((mainAir N).env publics inst) i =
      ⟨MEMORY_BUS_ID, -(storeMemVal inst i + storeIndVal inst i),
        accessMsgW ⟨true, (addr2Val inst i).val, memStepVal N inst i 2,
          (cVal inst i 0, cVal inst i 1)⟩ (bytesCVal inst i)⟩ := by
    simp [BusTerm.eval, storeC, BusKind.sign, accessMsgW, eval_memStep hi, storeMem, storeInd,
      storeOffset, Main.a, Main.c, addr2, bytes, indWidth, storeMemVal, storeIndVal, addr2Val,
      storeOffsetVal, aVal, cVal, bytesCVal, indWidthVal, Air.eval_witness_cur _ _ hi']
  rw [Air.rowInteractions, mainAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eA, eB, eC]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rcases bA with hA | hA <;> rcases bB with hB | hB <;> rcases bC with hC | hC <;>
    simp [rowMsgs, rowAccessesW, aSrcMemVal, hA, hB, hC, List.countP_cons,
      List.count_cons, BusTerm.eval, assumeOp, readRom, hr, one_ne.symm, MEMORY_BUS_ID,
      OPERATION_BUS_ID, ROM_BUS_ID]

omit [Fact (2 ^ 36 < p)] in
/-- Main's interactions once per instance are on its continuation bus. -/
theorem mainAir_countP_instance_memory (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_BUS_ID) :
    ((mainAir N).instanceInteractions publics inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have := hq x hqx
  simp [Air.instanceInteractions, Air.instanceTerms, mainAir, assumeOp, readRom, loadA, loadB,
    storeC, pullStart, pushEnd] at hx
  rcases hx with rfl | rfl <;> simp [BusTerm.eval, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID] at this

/-- An instance of Main pulls its accesses from the memory bus, and pushes nothing there. -/
theorem mainAir_countP_memory {prog : Program} (hc : (mainAir N).ConstraintsHold publics inst)
    (hr : ∀ i < N, RowReads prog inst i) (m : Array (ZMod p)) :
    ((mainAir N).interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) =
      (msgs N inst).count m ∧
    ((mainAir N).interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) = 0 := by
  rw [Air.interactions, List.countP_append, List.countP_append,
    mainAir_countP_instance_memory _ (by simp_all), mainAir_countP_instance_memory _ (by simp_all),
    List.countP_flatMap, List.countP_flatMap, msgs, List.count_flatMap]
  constructor
  · simp only [add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (mainAir_countP_row_memory hc (List.mem_range.1 hi) (hr _ (List.mem_range.1 hi)) m).1
  · simp only [add_zero]
    apply List.sum_eq_zero
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact (mainAir_countP_row_memory hc (List.mem_range.1 hi) (hr _ (List.mem_range.1 hi)) m).2

end

section
open Main

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A Main instance adds two interactions to the continuation bus: its start pull and its end
push. -/
theorem mainAir_countP_continuation (N : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MAIN_CONTINUATION_BUS_ID) :
    ((mainAir N).interactions publics inst).countP q =
      (if q (pullStart.eval ((mainAir N).env publics inst) 0) then 1 else 0) +
        (if q (pushEnd.eval ((mainAir N).env publics inst) 0) then 1 else 0) := by
  have hterms : (mainAir N).instanceTerms = [pullStart, pushEnd] := by
    simp [Air.instanceTerms, mainAir, pullStart, pushEnd, assumeOp, readRom, loadA, loadB, storeC]
  have hrows : ((List.range (mainAir N).N).flatMap
    ((mainAir N).rowInteractions publics inst)).countP q =
      0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have hbus := hq x hqx
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, Air.rowTerms,
      List.mem_map, List.mem_filter] at hx
    obtain ⟨_, _, t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    all_goals first
      | (simp [assumeOp, readRom, loadA, loadB, storeC, OPERATION_BUS_ID, ROM_BUS_ID, MEMORY_BUS_ID,
          MAIN_CONTINUATION_BUS_ID] at hbus; done)
      | simp_all [pullStart, pushEnd]
  rw [Air.interactions, List.countP_append, hrows, Air.instanceInteractions, hterms]
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  omega

end

namespace Main

/-- What a Main instance pushes on its counted buses: where its segment ends, on its continuation
bus. -/
def pushes (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MAIN_CONTINUATION_BUS_ID then
    [(pushEnd.eval ((mainAir N).env publics inst) 0).msg] else []

/-- What a Main instance pulls from its counted buses: where its segment starts, on its
continuation bus, and its accesses, on the memory bus. -/
def pulls (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MAIN_CONTINUATION_BUS_ID then [(pullStart.eval ((mainAir N).env publics inst) 0).msg]
  else if bus = MEMORY_BUS_ID then msgs N inst
  else []

end Main

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
open Main

/-- On its continuation bus and the memory bus, a Main instance whose constraints hold, and whose
rows read the ROM, has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what
`Main.pushes` and `Main.pulls` say. It needs the ROM: that `b` is not loaded both directly and
indirectly, nor `c` stored both ways, is the program's. -/
theorem mainAir_ledger {prog : Program} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw) (hprog : prog.Valid p) {bus : ℕ}
    (hbus : bus ∈ [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID])
    (hc : (mainAir N).ConstraintsHold publics inst)
    (hg : (mainAir N).Guarantees channels [ROM_BUS_ID] publics inst) :
    UnitMultsOn bus ((mainAir N).interactions publics inst) ∧
    (pushesOn bus ((mainAir N).interactions publics inst)).Perm (Main.pushes N bus publics inst) ∧
    (pullsOn bus ((mainAir N).interactions publics inst)).Perm (Main.pulls N bus publics inst) := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  rcases hbus with rfl | rfl
  · -- the continuation bus: the start pull and the end push
    have mult_pull : (pullStart.eval ((mainAir N).env publics inst) 0).mult = -1 := by
      simp [BusTerm.eval, BusKind.sign, pullStart]
    have mult_push : (pushEnd.eval ((mainAir N).env publics inst) 0).mult = 1 := by
      simp [BusTerm.eval, BusKind.sign, pushEnd]
    have b1 : pullStart.busId = MAIN_CONTINUATION_BUS_ID := rfl
    have b2 : pushEnd.busId = MAIN_CONTINUATION_BUS_ID := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      rcases mainAir_mem_continuation hx hxb with rfl | rfl
      · exact .inr (.inr mult_pull)
      · exact .inr (.inl mult_push)
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, mainAir_countP_continuation N publics inst _ fun x h => by simp_all]
      simp [Main.pushes, b1, b2, mult_pull, mult_push, one_ne.symm, List.count_singleton]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, mainAir_countP_continuation N publics inst _ fun x h => by simp_all]
      simp [Main.pulls, b1, b2, mult_pull, mult_push, one_ne, List.count_singleton]
  · -- the memory bus: the loads and stores of the rows that make them, pulled
    have hr : ∀ i < N, RowReads prog inst i :=
      fun i hi => mainAir_reads N prog channels h_rom hprog publics inst hc hg hi
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      obtain ⟨j, hj, h | h | h⟩ := mainAir_mem_memory hx hxb <;> subst h
      · rcases eval_bool hc (x := aSrcMem) (by simp [mainAir]) hj with h | h <;>
          simp [BusTerm.eval, loadA, BusKind.sign, h]
      · have hj' : j < (mainAir N).N := hj
        rcases (sel_bits (hr j hj)).1 with h | h <;>
          simp only [bSrcMemVal, bSrcIndVal] at h <;>
          simp [BusTerm.eval, loadB, BusKind.sign, bSrcMem, bSrcInd, Air.eval_witness_cur _ _ hj', h]
      · have hj' : j < (mainAir N).N := hj
        rcases (sel_bits (hr j hj)).2 with h | h <;>
          simp only [storeMemVal, storeIndVal] at h <;>
          simp [BusTerm.eval, storeC, BusKind.sign, storeMem, storeInd, Air.eval_witness_cur _ _ hj', h]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, (mainAir_countP_memory hc hr m).2]
      simp [Main.pushes, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, (mainAir_countP_memory hc hr m).1]
      simp [Main.pulls, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID]

end

open Main in
/-- Main relies on the range, operation and ROM buses, adds no requirement that needs a guarantee,
and counts its continuation bus and the memory bus: what it pushes and pulls there is justified by
counting, over the whole system. Its ledger needs the ROM, a grounded table. -/
def mainFormal (N : ℕ) (prog : Program) (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_seg : channels (rangeBusId 0 (MAX_STEPS / N - 1)) =
      (rangeChannel 0 (MAX_STEPS / N - 1)).toRaw)
    (h_rom : channels ROM_BUS_ID = (romChannel prog).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MAIN_CONTINUATION_BUS_ID = mainContinuation.toRaw)
    (hprog : prog.Valid p) : FormalAir (ZMod p) channels where
  air := mainAir N
  Spec := MainSpec N prog
  guaranteeBuses := [rangeBusId 0 (MAX_STEPS / N - 1), OPERATION_BUS_ID, ROM_BUS_ID]
  soundness := mainAir_soundness N prog channels h_op h_seg h_rom h_mem h_cont hprog
  requirementBuses := []
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht _ publics inst hc i hr
    exact mainAir_requirements N prog channels h_op h_seg h_rom h_mem h_cont publics inst hc ht hr)
  groundBuses := [ROM_BUS_ID]
  countedBuses := [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID]
  pushes := Main.pushes N
  pulls := Main.pulls N
  ledger _ hbus _ _ hc hg := mainAir_ledger h_rom hprog hbus hc hg

end Zisk
