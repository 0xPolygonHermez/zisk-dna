import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Permutation
import PilLean.Std.Direct
import PilLean.Std.Fixed
import PilLean.Arguments.Memory
import PilLean.Utils.ZMod
import Zisk.Operations

/-!
# Mem

A cut-down `state-machines/mem/pil/mem.pil`: one mutable region of 64-bit words, at word addresses.
The memory holds every access of the run as a log sorted by address, then by step; each read
returns the value of the access before it at the same address, or 0 at an address's first access.

```
airtemplate Mem(const int N, const int RC = 2) {
    const expr SEGMENT_L1 = get_L1();
    const expr SEGMENT_LAST = SEGMENT_L1';

    airval segment_number;
    airval is_first_segment;
    airval is_last_segment;
    is_first_segment * (1 - is_first_segment) === 0;
    is_last_segment * (1 - is_last_segment) === 0;

    // The segment_number must start at 0
    is_first_segment * segment_number === 0;

    col witness addr, step;
    col witness addr_changes;
    col witness value[RC];
    col witness wr;
    col witness is_access; // 1 on a row that holds a memory access, 0 on a padding row
    const expr rd = 1 - wr;
    addr_changes * (1 - addr_changes) === 0;
    wr * (1 - wr) === 0;
    is_access * (1 - is_access) === 0;
    // No silent writes: every row reaches the bus, so a write that main did not assume has
    // nothing to match and the bus does not balance.


    // CONTINUATIONS

    // We assume the previous segment's last memory access is available for the continuation
    airval segment_previous_value[RC];
    airval segment_previous_addr, segment_previous_step;
    direct_update_assumes(MEMORY_CONTINUATION_ID, [segment_number, is_first_segment,
        segment_previous_addr, segment_previous_step, ...segment_previous_value]);

    // We prove the last access of the current segment is available for the continuation
    airval segment_last_value[RC];
    airval segment_last_addr, segment_last_step;
    for (int i = 0; i < RC; ++i) {
        SEGMENT_LAST * (value[i] - segment_last_value[i]) === 0;
    }
    SEGMENT_LAST * (addr - segment_last_addr) === 0;
    SEGMENT_LAST * (step - segment_last_step) === 0;
    direct_update_proves(MEMORY_CONTINUATION_ID, [segment_number + 1, 0,
        segment_last_addr, segment_last_step, ...segment_last_value], sel: 1 - is_last_segment);

    // Open the cycle of segments, once. The log starts empty.
    direct_global_update_proves(MEMORY_CONTINUATION_ID, [0, 1, 0, 0, 0, 0]);


    // ORDER OF THE ACCESSES

    // The address of the access before this row's: the previous row's, or, on the first row, the
    // last of the previous segment. On the very first row of the first segment there is none: the
    // global start gives address 0, so it is -1, below every address, and the first access counts
    // as a new address, even at address 0.
    const expr previous_addr = SEGMENT_L1 * (segment_previous_addr - is_first_segment - 'addr) + 'addr;

    // The step of the access before this row's: the previous row's, or, on the first row, the last
    // of the previous segment.
    const expr previous_step = SEGMENT_L1 * (segment_previous_step - 'step) + 'step;

    col witness l_increment;
    col witness h_increment;
    range_check(l_increment, 0, 2**22 - 1);
    range_check(h_increment, 0, 2**16 - 1);

    // The log is sorted: a new address is higher, the same address at a later step
    const expr delta_addr = addr - previous_addr;
    const expr delta_step = step - previous_step;
    is_access * (addr_changes * (delta_addr - delta_step) + delta_step
           - (l_increment + 2**22 * h_increment + 1)) === 0;

    // If the address does not change, the current address and previous must be the same.
    (1 - addr_changes) * (addr - previous_addr) === 0;

    // At the very first row of the first segment, the address must be considered new.
    is_first_segment * SEGMENT_L1 * (1 - addr_changes) === 0;


    // VALUES

    // The value of the access before this row's, chunk by chunk: the previous row's, or, on the
    // first row, the last of the previous segment.
    const expr previous_value[RC];
    for (int i = 0; i < RC; ++i) {
        previous_value[i] =
            SEGMENT_L1 * (segment_previous_value[i] - 'value[i]) + 'value[i];
    }

    // A read returns the access before at the same address, or 0 at a new address
    for (int i = 0; i < RC; ++i) {
        is_access * rd * (value[i] - (1 - addr_changes) * previous_value[i]) === 0;
    }


    // PADDING

    const expr is_padding = 1 - is_access;
    // Once a row is padding, so is every row after it, and it repeats the row before
    (1 - SEGMENT_LAST) * is_padding * is_access' === 0;

    // We set the previou
    const expr padding_addr = SEGMENT_L1 * (segment_previous_addr - 'addr) + 'addr;
    is_padding * (addr - padding_addr) === 0;
    is_padding * (step - previous_step) === 0;
    for (int i = 0; i < RC; ++i) {
        is_padding * (value[i] - previous_value[i]) === 0;
    }

    const expr mem_op = wr * (MEMORY_STORE_OP - MEMORY_LOAD_OP) + MEMORY_LOAD_OP;
    permutation_proves(MEMORY_ID, [mem_op, addr, step, ...value], sel: is_access);
}

// Helpers for main

const int RESERVED_MEM_STEPS = 1;
const int MAX_MEM_STEPS_PER_MAIN_STEP = 4;

// The memory step of the `step_offset`-th access of a main step: 0, 1 for its reads, 2 for its
// write.
function main_step_to_mem_step(const expr step, int step_offset = 0): expr {
    return RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * step + step_offset;
}

// A memory load, assumed on the memory bus.
function mem_load(expr addr, expr mem_step, expr value[], expr sel = 1) {
    permutation_assumes(MEMORY_ID, [MEMORY_LOAD_OP, addr, mem_step, ...value], sel: sel);
}

// A memory store, assumed on the memory bus.
function mem_store(expr addr, expr mem_step, expr value[], expr sel = 1) {
    permutation_assumes(MEMORY_ID, [MEMORY_STORE_OP, addr, mem_step, ...value], sel: sel);
}
```

Where it deviates from ZisK:

1. Our model is narrower, so some fields carry no information

  - No `base_address` in the continuation messages, and word addresses from 0. We have
    one region. `base_address` exists in ZisK to keep several regions apart on the same bus.
    It comes back when we add regions.
  - No `bytes` field, and `addr` instead of `addr * bytes`. Our Main only makes aligned 8-byte
    word accesses. ZisK's `bytes` field and byte addresses are there for MemAlign, which handles
    accesses of 1, 2 or 4 bytes. With a single width, the field would always be 8.
  - No region checks (`distance_base`, `distance_end`). In ZisK they confine each segment to its
    region. With one region, the bus already bounds every address in the log, since each is a Main
    address, a 32-bit offset.

2. Choices made to keep the proof simpler

  - Padding.
    - In ZisK: every row is emitted on the bus. Padding rows are real reads of the region's last word,
      and a lookup with multiplicity `-padding_size` takes them back.
    - In ours: padding rows have `is_access = 0`. They aren't emitted, and they must repeat the row before
      them; after the first padding row, every later row is padding too.
    - Why: our counting lemma (`countP_push_eq_countP_pull`) assumes every multiplicity is 0, 1 or −1.
      ZisK's `-padding_size` is an arbitrary multiplicity, and its safety argument (that the cancelled
      read states something true about the memory) would need a more general counting lemma.
    - Is ours safe? ZisK's source warns that "a lane the bus never sees is a lane whose step nobody
      bounds", which is how its step-wrapping attack works. That doesn't apply to ours: a padding row
      must have the same step as the row before it, so it can't move the step forward.
    - What it costs: the `is_access` column and its constraints. It's also why our increment constraint has
      `is_access *` in front, since on a padding row the increment would be −1.
  - Reads at the same step. ZisK has `delta_step = step − previous_step + (1 − wr)`, so a read can share
    its step with the access before it. We require a strictly later step. Every access in our Main has
    its own step (1 + 4·STEP + k), so we lose nothing, and the proof's order on the log (MemAccess.Before)
    stays strict. Adopting ZisK's version would let reads tie in the order, which I expect still works,
    but it's an extra case to prove.
  - No `segment_last_step` range check. ZisK keeps two independent reasons the step can't wrap around,
    and its source says "either fact suffices". The first is that every emitted row's step is a step Main
    used. The second is the 38-bit check on `segment_last_step` together with the segment-length bound.
    Our proof uses only the first, which we prove anyway (`ziskSystem_mem_accessBounds`), so the second
    would be extra. We could add it as defence in depth, but the proof wouldn't use it.
  - The no-wrap argument. ZisK bounds each segment's increments by its length: `N ≤ 2²⁴`, so they add up
    to less than `2⁶²`. We bound both ends of every comparison through the bus, which needs only `p > 2³⁹`
    and no assumption on `N`.
-/

namespace Zisk

open PilLean

open PilLean.Std

open PilLean.Utils

/-! ## Constants -/

/-- A memory read. -/
def MEMORY_LOAD_OP : ℕ := 1

/-- A memory write. -/
def MEMORY_STORE_OP : ℕ := 2

/-- The memory steps before the first main step's. -/
def RESERVED_MEM_STEPS : ℕ := 1

/-- The memory steps of a main step: its loads of `a` and `b`, its store of `c`, and one more. -/
def MAX_MEM_STEPS_PER_MAIN_STEP : ℕ := 4

namespace Mem

/-! AIR elements -/
def addr : Expr := .witness 0 0
def step : Expr := .witness 1 0
def addrChanges : Expr := .witness 2 0
def value (k : ℕ) : Expr := .witness (3 + k) 0
def wr : Expr := .witness 5 0
def isAccess : Expr := .witness 6 0
def lInc : Expr := .witness 7 0
def hInc : Expr := .witness 8 0

/-- `'addr`: the previous row's address. -/
def addrPrevRow : Expr := .witness 0 (-1)
/-- `'step` -/
def stepPrevRow : Expr := .witness 1 (-1)
/-- `'value[k]` -/
def valuePrevRow (k : ℕ) : Expr := .witness (3 + k) (-1)
/-- `is_access'`: whether the next row holds an access. -/
def isAccessNext : Expr := .witness 6 1

/-- `SEGMENT_L1` -/
def L1 : Expr := .fixed 0 0
/-- `SEGMENT_LAST = SEGMENT_L1'` -/
def LN : Expr := .fixed 0 1

def segmentNumber : Expr := .airval 0
def isFirst : Expr := .airval 1
def isLast : Expr := .airval 2
def segmentPreviousAddr : Expr := .airval 5
def segmentPreviousStep : Expr := .airval 6
def segmentPreviousValue (k : ℕ) : Expr := .airval (3 + k)
def segmentLastAddr : Expr := .airval 9
def segmentLastStep : Expr := .airval 10
def segmentLastValue (k : ℕ) : Expr := .airval (7 + k)

/-- `previous_addr = SEGMENT_L1 * (segment_previous_addr - is_first_segment - 'addr) + 'addr` -/
def previousAddr : Expr :=
  .add (.mul L1 (.sub (.sub segmentPreviousAddr isFirst) addrPrevRow)) addrPrevRow
/-- `padding_addr = SEGMENT_L1 * (segment_previous_addr - 'addr) + 'addr` -/
def paddingAddr : Expr := .add (.mul L1 (.sub segmentPreviousAddr addrPrevRow)) addrPrevRow
/-- `previous_step = SEGMENT_L1 * (segment_previous_step - 'step) + 'step` -/
def previousStep : Expr := .add (.mul L1 (.sub segmentPreviousStep stepPrevRow)) stepPrevRow
/-- `previous_value[k] = SEGMENT_L1 * (segment_previous_value[k] - 'value[k]) + 'value[k]` -/
def previousValue (k : ℕ) : Expr :=
  .add (.mul L1 (.sub (segmentPreviousValue k) (valuePrevRow k))) (valuePrevRow k)

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)
/-- `is_first_segment * segment_number === 0` -/
def firstIsZero : Expr := .sub (.mul isFirst segmentNumber) (.const 0)
/-- `is_access * (addr_changes * (delta_addr - delta_step) + delta_step
- (l_increment + 2**22 * h_increment + 1)) === 0` -/
def increment : Expr :=
  .sub (.mul isAccess (.sub
    (.add (.mul addrChanges (.sub (.sub addr previousAddr) (.sub step previousStep)))
      (.sub step previousStep))
    (.add (.add lInc (.mul (.const (2 ^ 22)) hInc)) (.const 1)))) (.const 0)
/-- `(1 - addr_changes) * (addr - previous_addr) === 0` -/
def sameAddr : Expr := .sub (.mul (.sub (.const 1) addrChanges) (.sub addr previousAddr)) (.const 0)
/-- `is_first_segment * SEGMENT_L1 * (1 - addr_changes) === 0` -/
def firstChanges : Expr :=
  .sub (.mul (.mul isFirst L1) (.sub (.const 1) addrChanges)) (.const 0)
/-- `rd = 1 - wr`: the access is a read. -/
def rd : Expr := .sub (.const 1) wr
/-- `is_access * rd * (value[k] - (1 - addr_changes) * previous_value[k]) === 0`: a read returns
the value of the access before at the same address, or 0 at a new address. -/
def read (k : ℕ) : Expr :=
  .sub (.mul (.mul isAccess rd)
    (.sub (value k) (.mul (.sub (.const 1) addrChanges) (previousValue k)))) (.const 0)
/-- `is_padding = 1 - is_access` -/
def isPadding : Expr := .sub (.const 1) isAccess
/-- `(1 - SEGMENT_LAST) * is_padding * is_access' === 0` -/
def padEnd : Expr := .sub (.mul (.mul (.sub (.const 1) LN) isPadding) isAccessNext) (.const 0)
/-- `is_padding * (addr - padding_addr) === 0` -/
def padAddr : Expr := .sub (.mul isPadding (.sub addr paddingAddr)) (.const 0)
/-- `is_padding * (step - previous_step) === 0` -/
def padStep : Expr := .sub (.mul isPadding (.sub step previousStep)) (.const 0)
/-- `is_padding * (value[k] - previous_value[k]) === 0` -/
def padValue (k : ℕ) : Expr := .sub (.mul isPadding (.sub (value k) (previousValue k))) (.const 0)
/-- `SEGMENT_LAST * (addr - segment_last_addr) === 0` -/
def lastAddrEq : Expr := .sub (.mul LN (.sub addr segmentLastAddr)) (.const 0)
/-- `SEGMENT_LAST * (step - segment_last_step) === 0` -/
def lastStepEq : Expr := .sub (.mul LN (.sub step segmentLastStep)) (.const 0)
/-- `SEGMENT_LAST * (value[k] - segment_last_value[k]) === 0` -/
def lastValueEq (k : ℕ) : Expr := .sub (.mul LN (.sub (value k) (segmentLastValue k))) (.const 0)

/-- `mem_op = wr * (MEMORY_STORE_OP - MEMORY_LOAD_OP) + MEMORY_LOAD_OP` -/
def memOp : Expr :=
  .add (.mul wr (.const ((MEMORY_STORE_OP : ℤ) - MEMORY_LOAD_OP))) (.const MEMORY_LOAD_OP)

/-- `permutation_proves(MEMORY_ID, [mem_op, addr, step, ...value], sel: is_access)` -/
def proveAccess : BusTerm :=
  permutationProves MEMORY_BUS_ID [memOp, addr, step, value 0, value 1] isAccess

/-- `direct_update_assumes(MEMORY_CONTINUATION_ID, [segment_number, is_first_segment,
segment_previous_addr, segment_previous_step, ...segment_previous_value])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MEMORY_CONTINUATION_BUS_ID
    [segmentNumber, isFirst, segmentPreviousAddr, segmentPreviousStep, segmentPreviousValue 0,
      segmentPreviousValue 1]

/-- `direct_update_proves(MEMORY_CONTINUATION_ID, [segment_number + 1, 0, segment_last_addr,
segment_last_step, ...segment_last_value], sel: 1 - is_last_segment)` -/
def pushEnd : BusTerm :=
  directUpdateProves MEMORY_CONTINUATION_BUS_ID
    [.add segmentNumber (.const 1), .const 0, segmentLastAddr, segmentLastStep, segmentLastValue 0,
      segmentLastValue 1]
    (.sub (.const 1) isLast)

/-- `direct_global_update_proves(MEMORY_CONTINUATION_ID, [0, 1, 0, 0, 0, 0])`: the log starts
empty, in segment 0, the first; a global term of the system. -/
def memoryStart : BusTerm :=
  { kind := .proves, busId := MEMORY_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 1, .const 0, .const 0, .const 0, .const 0] }

/-! Helpers for Main -/

/-- `main_step_to_mem_step(step, k) = RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * step + k`:
the memory step of the `k`-th access of a main step. -/
def mainStepToMemStep (mainStep : Expr) (k : ℕ) : Expr :=
  .add (.add (.const RESERVED_MEM_STEPS) (.mul (.const MAX_MEM_STEPS_PER_MAIN_STEP) mainStep))
    (.const k)

/-- `mem_load(addr, mem_step, value, sel)`: a load, assumed on the memory bus. -/
@[simp] def memLoad (address memStep : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID ([.const MEMORY_LOAD_OP, address, memStep] ++ v) s

/-- `mem_store(addr, mem_step, value, sel)`: a store, assumed on the memory bus. -/
@[simp] def memStore (address memStep : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID ([.const MEMORY_STORE_OP, address, memStep] ++ v) s

end Mem

open Mem in
def memAir (N : ℕ) : Air where
  name := "Mem"
  N := N
  witness := ["addr", "step", "addr_changes", "value[0]", "value[1]", "wr", "is_access",
    "l_increment", "h_increment"]
  fixed := [firstRow]
  airvals := ["segment_number", "is_first_segment", "is_last_segment",
    "segment_previous_value[0]", "segment_previous_value[1]", "segment_previous_addr",
    "segment_previous_step", "segment_last_value[0]", "segment_last_value[1]", "segment_last_addr",
    "segment_last_step"]
  constraints := [boolean isFirst, boolean isLast, firstIsZero, boolean addrChanges, boolean wr,
    boolean isAccess,
    lastValueEq 0, lastValueEq 1, lastAddrEq, lastStepEq,
    increment, sameAddr, firstChanges,
    read 0, read 1,
    padEnd, padAddr, padStep, padValue 0, padValue 1]
  busTerms := [pullStart, pushEnd,
    rangeCheck lInc 0 (2 ^ 22 - 1), rangeCheck hInc 0 (2 ^ 16 - 1),
    proveAccess]

/-! ## Channels -/

variable {p : ℕ}

/-- The memory bus, `[op, addr, step, value[0], value[1]]`, carries no predicate: that the accesses
Main assumes are those Mem proves comes from counting its messages (`Zisk.MemoryBus`). -/
def memory : Channel (ZMod p) := Channel.counted "memory" 5

/-- Mem's continuation bus, `[segment_number, is_first_segment, addr, step, value[0], value[1]]`,
carries no predicate: that the segments form one log comes from counting its messages
(`Zisk.Segments`). -/
def memoryContinuation : Channel (ZMod p) := Channel.counted "memory continuation" 6

/-! ## Soundness -/

open Mem in
/-- What the range checks of a Mem instance give: every row's increment is made of a 22-bit and a
16-bit chunk. -/
def MemBounds (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  ∀ i < N, (inst.witness 7 i).val < 2 ^ 22 ∧ (inst.witness 8 i).val < 2 ^ 16

open Mem in
/-- Mem is sound in every system that gives its range buses their meanings, and its memory and
continuation buses no predicate: its pushes there carry no requirement, and its spec is the bounds
its range checks give. -/
theorem memAir_soundness (N : ℕ) (channels : Channels (ZMod p))
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h22 : channels (rangeBusId 0 (2 ^ 22 - 1)) = (rangeChannel 0 (2 ^ 22 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID =
      memoryContinuation.toRaw) :
    (memAir N).Soundness channels [rangeBusId 0 (2 ^ 16 - 1), rangeBusId 0 (2 ^ 22 - 1)]
      (MemBounds N) := by
  apply Air.soundness_of_rows
  · intro inst _ _ i _ x hx
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rangeCheck_requirements h16 _ _ _
      | exact rangeCheck_requirements h22 _ _ _
      | exact BusTerm.counted_requirements h_mem
      | simp [pullStart, pushEnd] at hs
  · intro inst _ _ x hx
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact BusTerm.counted_requirements h_cont
      | simp [proveAccess] at hs
  · intro inst _ hg i hi
    · have hi' : i < (memAir N).N := hi
      have range (t : BusTerm) (ht : t ∈ (memAir N).rowTerms) := Air.guarantees_of_rowTerm hg ht
      have g9 := rangeCheck_guarantees h22 (range (rangeCheck lInc 0 (2 ^ 22 - 1))
        (by simp [Air.rowTerms, memAir]) (by simp) hi')
      have g10 := rangeCheck_guarantees h16 (range (rangeCheck hInc 0 (2 ^ 16 - 1))
        (by simp [Air.rowTerms, memAir]) (by simp) hi')
      simp only [lInc, hInc, Air.eval_witness_cur _ _ hi'] at g9 g10
      omega

section
variable [Fact p.Prime]

/-! ## A segment of the log

What one Mem instance establishes about the log, given where it stands when the segment starts: its
selected rows follow on from there (`memAir_segment`), and it passes on where the log stands after
them. Where the log stands is the last access so far, or the start, which Mem carries as address,
step and value 0 (`Mem.Carries`).
-/

namespace Mem

/-- The address on row `i`. -/
def addrVal (inst : Instance (ZMod p)) (i : ℕ) : ℕ := (inst.witness 0 i).val

/-- The step on row `i`. -/
def stepVal (inst : Instance (ZMod p)) (i : ℕ) : ℕ := (inst.witness 1 i).val

/-- The access on row `i`: a write if `wr = 1`, of its value, at its address and step. -/
def access (inst : Instance (ZMod p)) (i : ℕ) : MemAccess (ZMod p × ZMod p) :=
  ⟨decide (inst.witness 5 i = 1), addrVal inst i, stepVal inst i,
    (inst.witness 3 i, inst.witness 4 i)⟩

/-- The accesses of an instance: its selected rows, in order. -/
def accesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  ((List.range N).filter fun i => inst.witness 6 i = 1).map (access inst)

/-- Mem carries where the log stands, `x`, as the address, step and value `a`, `s`, `v0`, `v1`:
the start as 0, and an access as its own, which are below `2³²` and `2³⁸`. -/
def Carries : Option (MemAccess (ZMod p × ZMod p)) → ZMod p → ZMod p → ZMod p → ZMod p → Prop
  | none, a, s, v0, v1 => a = 0 ∧ s = 0 ∧ v0 = 0 ∧ v1 = 0
  | some x, a, s, v0, v1 =>
    x.addr < 2 ^ 32 ∧ x.step < 2 ^ 38 ∧ a = x.addr ∧ s = x.step ∧ (v0, v1) = x.value

variable {N : ℕ} {inst : Instance (ZMod p)}

theorem hL1 : (memAir N).fixed[0]? = some firstRow := rfl

/-- `previous_addr` is `padding_addr`, less `is_first_segment` on the first row. -/
theorem eval_previousAddr {i : ℕ} (hi : i < N) :
    previousAddr.eval ((memAir N).env inst) i =
      paddingAddr.eval ((memAir N).env inst) i - if i = 0 then inst.airval 1 else 0 := by
  have hi' : i < (memAir N).N := hi
  simp only [previousAddr, paddingAddr, L1, isFirst, segmentPreviousAddr, Expr.eval_add',
    Expr.eval_mul',
    Expr.eval_sub', Expr.eval_airval, Air.env_airval, eval_firstRow hL1 hi']
  split_ifs <;> ring

/-- On the row after `i`, the previous address, step and value are row `i`'s. -/
theorem eval_prev_succ {i : ℕ} (hi : i + 1 < N) :
    paddingAddr.eval ((memAir N).env inst) (i + 1) = addr.eval ((memAir N).env inst) i ∧
      previousStep.eval ((memAir N).env inst) (i + 1) = step.eval ((memAir N).env inst) i ∧
      ∀ k, (previousValue k).eval ((memAir N).env inst) (i + 1) =
        (value k).eval ((memAir N).env inst) i := by
  have hi' : i + 1 < (memAir N).N := hi
  have hi'' : i < (memAir N).N := by simp [memAir]; omega
  refine ⟨?_, ?_, fun k => ?_⟩ <;>
    simp [paddingAddr, previousStep, previousValue, addrPrevRow, stepPrevRow, valuePrevRow, addr,
      step, value, L1, eval_firstRow hL1 hi',
      Air.eval_witness_prev _ _ hi', Air.eval_witness_cur _ _ hi'']

/-- On the first row, the previous address, step and value are the segment's. -/
theorem eval_prev_zero (hN : 0 < N) :
    paddingAddr.eval ((memAir N).env inst) 0 = inst.airval 5 ∧
      previousStep.eval ((memAir N).env inst) 0 = inst.airval 6 ∧
      ∀ k, (previousValue k).eval ((memAir N).env inst) 0 = inst.airval (3 + k) := by
  have h0 : 0 < (memAir N).N := hN
  refine ⟨?_, ?_, fun k => ?_⟩ <;>
    simp [paddingAddr, previousStep, previousValue, segmentPreviousAddr, segmentPreviousStep,
      segmentPreviousValue, L1,
      eval_firstRow hL1 h0]

/-- What the address reads on row `i`. -/
theorem eval_addr {i : ℕ} (hi : i < N) :
    addr.eval ((memAir N).env inst) i = (addrVal inst i : ZMod p) := by
  have hi' : i < (memAir N).N := hi
  simp [addr, addrVal, Air.eval_witness_cur _ _ hi']

/-- What the step reads on row `i`. -/
theorem eval_stepExpr {i : ℕ} (hi : i < N) :
    step.eval ((memAir N).env inst) i = (stepVal inst i : ZMod p) := by
  have hi' : i < (memAir N).N := hi
  simp [step, stepVal, Air.eval_witness_cur _ _ hi']

/-- One row of the log: if it is selected, its access follows on from where the log stands, `x`;
either way it carries where the log stands after it. A selected row's address and step are below
`2³²` and `2³⁸`, which the memory bus gives. -/
theorem row_follows (hp : 2 ^ 39 < p) (hc : (memAir N).ConstraintsHold inst)
    (hb : MemBounds N inst) {i : ℕ} (hi : i < N)
    (hbound : inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32 ∧ stepVal inst i < 2 ^ 38)
    {x : Option (MemAccess (ZMod p × ZMod p))}
    (hx : Carries x (paddingAddr.eval ((memAir N).env inst) i)
      (previousStep.eval ((memAir N).env inst) i) ((previousValue 0).eval ((memAir N).env inst) i)
      ((previousValue 1).eval ((memAir N).env inst) i))
    (hf : i = 0 → inst.airval 1 = 1 → x = none) :
    (inst.witness 6 i = 1 → MemAccess.Follows (0, 0) x (access inst i)) ∧
      Carries (if inst.witness 6 i = 1 then some (access inst i) else x)
        (addr.eval ((memAir N).env inst) i) (step.eval ((memAir N).env inst) i)
        (inst.witness 3 i) (inst.witness 4 i) := by
  have hi' : i < (memAir N).N := hi
  have holds (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env inst) i = 0 := hc e he i hi'
  have bool (x : Expr) (hx : boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env inst) i = 0 ∨ x.eval ((memAir N).env inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hsel := bool isAccess (by simp [memAir])
  have hac := bool addrChanges (by simp [memAir])
  have hwr := bool wr (by simp [memAir])
  simp only [isAccess, addrChanges, wr, Air.eval_witness_cur _ _ hi'] at hsel hac hwr
  -- the row's address and step, below `2³²` and `2³⁸`
  obtain ⟨b9, b10⟩ := hb i hi
  have eA := eval_addr (inst := inst) hi
  have eS := eval_stepExpr (inst := inst) hi
  have ePA := eval_previousAddr (inst := inst) hi
  -- the constraints of the row
  have inc := holds increment (by simp [memAir])
  have same := holds sameAddr (by simp [memAir])
  have first := holds firstChanges (by simp [memAir])
  have rd0 := holds (read 0) (by simp [memAir])
  have rd1 := holds (read 1) (by simp [memAir])
  have pa := holds padAddr (by simp [memAir])
  have ps := holds padStep (by simp [memAir])
  have pv0 := holds (padValue 0) (by simp [memAir])
  have pv1 := holds (padValue 1) (by simp [memAir])
  simp only [increment, sameAddr, firstChanges, read, rd, isPadding, padAddr, padStep, padValue,
    isAccess, addrChanges, wr, value, lInc, hInc, isFirst, L1, Expr.eval_sub', Expr.eval_mul',
    Expr.eval_add', Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_one, Int.cast_zero,
    sub_zero, Air.eval_witness_cur _ _ hi', eval_firstRow hL1 hi']
    at inc same first rd0 rd1 pa ps pv0 pv1
  -- the increment, below `2³⁸`
  set d := (inst.witness 7 i).val + 2 ^ 22 * (inst.witness 8 i).val with hd
  have hD : d < 2 ^ 38 := by omega
  have eD : inst.witness 7 i + ((2 ^ 22 : ℤ) : ZMod p) * inst.witness 8 i = (d : ZMod p) := by
    simp [hd]
  rw [eD] at inc
  -- a sum below `p` is read back from the field
  have back {m n : ℕ} (hm : m < 2 ^ 38) (hn : n < 2 ^ 38) (h : (m : ZMod p) = n + d + 1) :
      m = n + d + 1 :=
    natCast_inj (p := p) (by omega) (by omega) (by push_cast; exact h)
  rcases hsel with h0 | h1
  · -- padding: the row repeats where the log stands
    simp only [h0, sub_zero, one_mul, sub_eq_zero, zero_ne_one, ite_false, false_imp_iff,
      true_and] at pa ps pv0 pv1 ⊢
    rw [pa, ps, pv0, pv1]
    exact hx
  · simp only [h1, ite_true, forall_const]
    obtain ⟨hA, hS⟩ := hbound h1
    have hacc : Carries (some (access inst i)) (addr.eval ((memAir N).env inst) i)
        (step.eval ((memAir N).env inst) i) (inst.witness 3 i) (inst.witness 4 i) :=
      ⟨hA, hS, eA, eS, rfl⟩
    refine ⟨?_, hacc⟩
    cases x with
    | none =>
      -- the first access: a read returns 0
      obtain ⟨-, -, hv0, hv1⟩ := hx
      intro hr
      have hw : inst.witness 5 i = 0 := by
        rcases hwr with h | h
        · exact h
        · simp [access, h] at hr
      simp only [h1, hw, sub_zero, one_mul, mul_one] at rd0 rd1
      rcases hac with ha | ha
      · simp only [ha, sub_zero, one_mul, hv0, hv1] at rd0 rd1
        simp [access, rd0, rd1]
      · simp only [ha, sub_self, zero_mul, sub_zero] at rd0 rd1
        simp [access, rd0, rd1]
    | some b =>
      obtain ⟨hbA, hbS, ha, hs, hv⟩ := hx
      -- the access before is `b`: on the first row, this is not the first segment
      have hfirst : inst.airval 1 = 0 ∨ inst.airval 1 = 1 := by
        simpa [isFirst] using bool isFirst (by simp [memAir])
      have hpa : previousAddr.eval ((memAir N).env inst) i = (b.addr : ZMod p) := by
        rw [ePA, ha]
        split_ifs with h0
        · rcases hfirst with h | h
          · rw [h, sub_zero]
          · exact absurd (hf h0 h) (by simp)
        · rw [sub_zero]
      rw [eA, eS, hpa, hs] at inc
      rw [eA, hpa] at same
      simp only [h1, one_mul] at inc rd0 rd1
      -- a read: its `wr` is 0
      have hw (hr : (access inst i).write = false) : inst.witness 5 i = 0 := by
        rcases hwr with h | h
        · exact h
        · simp [access, h] at hr
      rcases hac with hac | hac
      · -- the same address, at a later step: a read returns `b`'s value
        rw [hac] at inc same rd0 rd1
        have eaddr : addrVal inst i = b.addr :=
          natCast_inj (p := p) (by omega) (by omega) (by linear_combination same)
        have estep : stepVal inst i = b.step + d + 1 := back hS hbS (by linear_combination inc)
        refine ⟨.inr ⟨eaddr.symm, (by simp [access]; omega)⟩,
          fun hr => ⟨fun _ => ?_, fun hne => ?_⟩⟩
        · rw [hw hr] at rd0 rd1
          simp only [sub_zero, one_mul, sub_eq_zero] at rd0 rd1
          rw [← hv]
          simp [access, rd0, rd1]
        · exact absurd eaddr (by simpa [access] using hne)
      · -- a higher address: a read returns 0
        rw [hac] at inc rd0 rd1
        have eaddr : addrVal inst i = b.addr + d + 1 := back (by omega) (by omega)
          (by linear_combination inc)
        refine ⟨.inl (by simp [access]; omega), fun hr => ⟨fun h => ?_, fun _ => ?_⟩⟩
        · simp [access] at h; omega
        · rw [hw hr] at rd0 rd1
          simp only [sub_self, zero_mul, sub_zero, one_mul] at rd0 rd1
          simp [access, rd0, rd1]

/-- The accesses of the first `j + 1` rows: those of the first `j`, and row `j`'s if it is
selected. -/
theorem accesses_succ (inst : Instance (ZMod p)) (j : ℕ) :
    accesses (j + 1) inst =
      accesses j inst ++ if inst.witness 6 j = 1 then [access inst j] else [] := by
  simp only [accesses, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : inst.witness 6 j = 1 <;> simp [h]

/-- **A segment of the log.** If a Mem instance starts where the log stands, `x`, and at the start
if it is the first segment, then its accesses follow on from `x`, and it ends carrying where the log
stands after them. Its selected rows' addresses and steps are below `2³²` and `2³⁸`, which the
memory bus gives. -/
theorem memAir_segment (hp : 2 ^ 39 < p) (hN : 0 < N) (hc : (memAir N).ConstraintsHold inst)
    (hb : MemBounds N inst)
    (hbound : ∀ i < N, inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32 ∧ stepVal inst i < 2 ^ 38)
    {x : Option (MemAccess (ZMod p × ZMod p))}
    (hx : Carries x (inst.airval 5) (inst.airval 6) (inst.airval 3) (inst.airval 4))
    (hf : inst.airval 1 = 1 → x = none) :
    LogFrom (0, 0) x (accesses N inst) ∧
      Carries ((accesses N inst).getLast?.or x) (inst.airval 9) (inst.airval 10) (inst.airval 7)
        (inst.airval 8) := by
  -- one more row: its access, if selected, follows on, and it carries where the log stands
  have extend (j : ℕ) (hj : j < N) (ih : LogFrom (0, 0) x (accesses j inst) ∧
      Carries ((accesses j inst).getLast?.or x) (paddingAddr.eval ((memAir N).env inst) j)
        (previousStep.eval ((memAir N).env inst) j)
        ((previousValue 0).eval ((memAir N).env inst) j)
        ((previousValue 1).eval ((memAir N).env inst) j)) :
      LogFrom (0, 0) x (accesses (j + 1) inst) ∧
        Carries ((accesses (j + 1) inst).getLast?.or x) (addr.eval ((memAir N).env inst) j)
          (step.eval ((memAir N).env inst) j) (inst.witness 3 j) (inst.witness 4 j) := by
    obtain ⟨hlog, hcar⟩ := ih
    have hf' : j = 0 → inst.airval 1 = 1 → (accesses j inst).getLast?.or x = none := by
      rintro rfl h
      simp [accesses, hf h]
    obtain ⟨hfol, hcar'⟩ := row_follows hp hc hb hj (hbound j hj) hcar hf'
    rw [accesses_succ, logFrom_append]
    by_cases hs : inst.witness 6 j = 1
    · simp only [hs, ite_true] at hcar' ⊢
      exact ⟨⟨hlog, hfol hs, trivial⟩, by simpa using hcar'⟩
    · simp only [hs, ite_false, List.append_nil] at hcar' ⊢
      exact ⟨⟨hlog, trivial⟩, hcar'⟩
  -- row by row, from where the segment starts
  have key : ∀ j < N, LogFrom (0, 0) x (accesses j inst) ∧
      Carries ((accesses j inst).getLast?.or x) (paddingAddr.eval ((memAir N).env inst) j)
        (previousStep.eval ((memAir N).env inst) j)
        ((previousValue 0).eval ((memAir N).env inst) j)
        ((previousValue 1).eval ((memAir N).env inst) j) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨e1, e2, e3⟩ := eval_prev_zero (inst := inst) hN
      rw [e1, e2, e3 0, e3 1]
      exact ⟨trivial, by simpa [accesses] using hx⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2, e3⟩ := eval_prev_succ (inst := inst) hj
      rw [e1, e2, e3 0, e3 1]
      simpa [value, Air.eval_witness_cur _ _ (show j < (memAir N).N by simp [memAir]; omega)]
        using extend j (by omega) (ih (by omega))
  -- the last row carries it out of the segment
  obtain ⟨hlog, hcar⟩ := extend (N - 1) (by omega) (key (N - 1) (by omega))
  rw [Nat.sub_add_cancel hN] at hlog hcar
  have hl : N - 1 < (memAir N).N := by simp [memAir]; omega
  have hLN : LN.eval ((memAir N).env inst) (N - 1) = 1 := by
    rw [LN, eval_firstRow_next hL1 hl]
    simp [memAir]
  have last (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env inst) (N - 1) = 0 := hc e he (N - 1) hl
  have la := last lastAddrEq (by simp [memAir])
  have ls := last lastStepEq (by simp [memAir])
  have lv0 := last (lastValueEq 0) (by simp [memAir])
  have lv1 := last (lastValueEq 1) (by simp [memAir])
  simp only [lastAddrEq, lastStepEq, lastValueEq, segmentLastAddr, segmentLastStep,
    segmentLastValue, value, hLN,
    Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval,
    Int.cast_zero, sub_zero, one_mul, sub_eq_zero, Air.eval_witness_cur _ _ hl] at la ls lv0 lv1
  rw [la, ls, lv0, lv1] at hcar
  exact ⟨hlog, hcar⟩

end Mem

end


/-! ## What Mem counts

The memory bus and Mem's continuation bus carry no predicate: the system counts their messages
(`FormalSystem.matched`). On the memory bus, a Mem instance pushes its accesses, one per selected
row. On its continuation bus, it pulls where its segment starts and, unless it is the last segment,
pushes where it ends. Its multiplicities there are its selectors, `0` or `1`, and `-1` for its pull.
-/

/-- The message of an access on the memory bus: `[op, addr, step, ...value]`. -/
def accessMsg (x : MemAccess (ZMod p × ZMod p)) : Array (ZMod p) :=
  #[if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p), (x.addr : ZMod p),
    (x.step : ZMod p), x.value.1, x.value.2]

/-- A sum of ones, one for each element with a property, is how many elements have it. -/
theorem sum_map_ite_eq_countP {α : Type} (l : List α) (q : α → Bool) :
    (l.map fun x => if q x then 1 else 0).sum = l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    omega

section
variable {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}

/-- The row terms of Mem. -/
theorem memAir_rowTerms :
    (memAir N).rowTerms = [rangeCheck Mem.lInc 0 (2 ^ 22 - 1), rangeCheck Mem.hInc 0 (2 ^ 16 - 1),
      Mem.proveAccess] := by
  simp [Air.rowTerms, memAir, Mem.proveAccess, Mem.pullStart, Mem.pushEnd]

/-- Every interaction of Mem on the memory bus is the access of a row. -/
theorem memAir_mem_memory (hx : x ∈ (memAir N).interactions inst) (h_bus : x.busId = MEMORY_BUS_ID) :
    ∃ i < N, x = Mem.proveAccess.eval ((memAir N).env inst) i := by
  obtain ⟨t, ht, ⟨hscope, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨i, hi, ?_⟩
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd h_bus (rangeBusId_ne_of_lt (busId := MEMORY_BUS_ID) (by decide) _ _)
      | rfl
      | simp [Mem.pullStart, Mem.pushEnd] at hscope
  · exfalso
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals simp [Mem.proveAccess, Mem.pullStart, Mem.pushEnd, MEMORY_BUS_ID,
      MEMORY_CONTINUATION_BUS_ID] at h_bus hscope

/-- Every interaction of Mem on its continuation bus is its start pull or its end push. -/
theorem memAir_mem_continuation (hx : x ∈ (memAir N).interactions inst)
    (h_bus : x.busId = MEMORY_CONTINUATION_BUS_ID) :
    x = Mem.pullStart.eval ((memAir N).env inst) 0 ∨ x = Mem.pushEnd.eval ((memAir N).env inst) 0 := by
  obtain ⟨t, ht, ⟨hscope, _, _, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · exfalso
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    any_goals exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
    all_goals first
      | (simp [Mem.proveAccess, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at h_bus; done)
      | simp [Mem.pullStart, Mem.pushEnd] at hscope
  · simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inl rfl | exact .inr rfl | simp [Mem.proveAccess] at hscope

/-- A Mem instance adds two interactions to the memory continuation bus: its start pull and its
end push. -/
theorem memAir_countP_continuation (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_BUS_ID) :
    ((memAir N).interactions inst).countP q =
      (if q (Mem.pullStart.eval ((memAir N).env inst) 0) then 1 else 0) +
        (if q (Mem.pushEnd.eval ((memAir N).env inst) 0) then 1 else 0) := by
  have hterms : (memAir N).instanceTerms = [Mem.pullStart, Mem.pushEnd] := by
    simp [Air.instanceTerms, memAir, Mem.pullStart, Mem.pushEnd, Mem.proveAccess]
  have hrows : ((List.range (memAir N).N).flatMap ((memAir N).rowInteractions inst)).countP q =
      0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have hbus := hq x hqx
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, Air.rowTerms,
      List.mem_map, List.mem_filter] at hx
    obtain ⟨_, _, t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    any_goals exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    all_goals first
      | (simp [Mem.proveAccess, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at hbus; done)
      | simp_all [Mem.pullStart, Mem.pushEnd]
  rw [Air.interactions, List.countP_append, hrows, Air.instanceInteractions, hterms]
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  omega

/-- Mem's interactions once per instance are on its continuation bus. -/
theorem memAir_countP_instance_memory (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_BUS_ID) :
    ((memAir N).instanceInteractions inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have := hq x hqx
  simp [Air.instanceInteractions, Air.instanceTerms, memAir, Mem.proveAccess, Mem.pullStart,
    Mem.pushEnd] at hx
  rcases hx with rfl | rfl <;> simp [BusTerm.eval, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at this

variable [Fact p.Prime]

/-- On one row, Mem pushes its access, if it is selected, to the memory bus, and pulls nothing
there. -/
theorem memAir_countP_row_memory (hp : 2 < p) (hc : (memAir N).ConstraintsHold inst) {i : ℕ}
    (hi : i < N) (m : Array (ZMod p)) :
    ((memAir N).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      (if inst.witness 6 i = 1 ∧ accessMsg (Mem.access inst i) = m then 1 else 0) ∧
    ((memAir N).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  have hi' : i < (memAir N).N := hi
  have one_ne := one_ne_neg_one (p := p) hp
  have bool (x : Expr) (hx : Mem.boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env inst) i = 0 ∨ x.eval ((memAir N).env inst) i = 1 := by
    have e := hc _ hx i hi'
    simp only [Mem.boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bS := bool Mem.isAccess (by simp [memAir])
  have bW := bool Mem.wr (by simp [memAir])
  simp only [Mem.isAccess, Mem.wr, Air.eval_witness_cur _ _ hi'] at bS bW
  have eP : Mem.proveAccess.eval ((memAir N).env inst) i =
      ⟨MEMORY_BUS_ID, inst.witness 6 i, accessMsg (Mem.access inst i)⟩ := by
    rcases bW with hw | hw <;>
      simp [BusTerm.eval, Mem.proveAccess, BusKind.sign, accessMsg, Mem.access, Mem.memOp, Mem.wr,
        Mem.isAccess, Mem.value, Mem.eval_addr hi, Mem.eval_stepExpr hi, hw,
        Air.eval_witness_cur _ _ hi', MEMORY_STORE_OP, MEMORY_LOAD_OP, one_add_one_eq_two]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rw [Air.rowInteractions, memAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eP]
  rcases bS with hs | hs <;> simp [List.countP_cons, BusTerm.eval, hr, hs, one_ne, MEMORY_BUS_ID]

/-- An instance of Mem pushes its accesses to the memory bus, and pulls nothing there. -/
theorem memAir_countP_memory (hp : 2 < p) (hc : (memAir N).ConstraintsHold inst)
    (m : Array (ZMod p)) :
    ((memAir N).interactions inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      ((Mem.accesses N inst).map accessMsg).count m ∧
    ((memAir N).interactions inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  rw [Air.interactions, List.countP_append, List.countP_append,
    memAir_countP_instance_memory _ (by simp_all), memAir_countP_instance_memory _ (by simp_all),
    List.countP_flatMap, List.countP_flatMap]
  constructor
  · rw [Mem.accesses, List.map_map, List.count_eq_countP, List.countP_map, List.countP_filter,
      ← sum_map_ite_eq_countP]
    simp only [add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [Function.comp_apply, (memAir_countP_row_memory hp hc (List.mem_range.1 hi) m).1]
    simp [and_comm]
  · simp only [add_zero]
    apply List.sum_eq_zero
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact (memAir_countP_row_memory hp hc (List.mem_range.1 hi) m).2

end

section
variable [Fact p.Prime]

namespace Mem

/-- What a Mem instance pushes on its counted buses: its accesses on the memory bus, and where its
log ends on the continuation bus, unless it is the last segment. -/
def pushes (N : ℕ) (bus : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (accesses N inst).map accessMsg
  else if bus = MEMORY_CONTINUATION_BUS_ID ∧ inst.airval 2 ≠ 1 then
    [(pushEnd.eval ((memAir N).env inst) 0).msg]
  else []

/-- What a Mem instance pulls from its counted buses: where its log starts, on the continuation
bus. -/
def pulls (N : ℕ) (bus : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_CONTINUATION_BUS_ID then [(pullStart.eval ((memAir N).env inst) 0).msg] else []

end Mem

variable {N : ℕ} {inst : Instance (ZMod p)}

/-- On the memory bus and its continuation bus, a Mem instance whose constraints hold, with rows,
has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what `Mem.pushes` and
`Mem.pulls` say. -/
theorem memAir_ledger (hp : 2 < p) (hN : 0 < N) {bus : ℕ}
    (hbus : bus ∈ [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]) (hc : (memAir N).ConstraintsHold inst) :
    UnitMultsOn bus ((memAir N).interactions inst) ∧
    (pushesOn bus ((memAir N).interactions inst)).Perm (Mem.pushes N bus inst) ∧
    (pullsOn bus ((memAir N).interactions inst)).Perm (Mem.pulls N bus inst) := by
  have one_ne := one_ne_neg_one (p := p) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  rcases hbus with rfl | rfl
  · -- the memory bus: the accesses of the selected rows, pushed
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      obtain ⟨i, hi, rfl⟩ := memAir_mem_memory hx hxb
      have hi' : i < (memAir N).N := hi
      have e := hc (Mem.boolean Mem.isAccess) (by simp [memAir]) i hi'
      simp only [Mem.boolean, Mem.isAccess, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
        Int.cast_one, Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi'] at e
      simp only [BusTerm.eval, Mem.proveAccess, Std.permutationProves, BusKind.sign,
        Int.cast_one, one_mul, Mem.isAccess, Air.eval_witness_cur _ _ hi']
      rcases mul_eq_zero.1 e with h | h
      · exact .inl h
      · exact .inr (.inl (sub_eq_zero.1 h).symm)
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, (memAir_countP_memory hp hc m).1]
      simp [Mem.pushes]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, (memAir_countP_memory hp hc m).2]
      simp [Mem.pulls, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
  · -- the continuation bus: the start pull, and the end push unless the segment is the last
    have hlast : inst.airval 2 = 0 ∨ inst.airval 2 = 1 := by
      have e := hc (Mem.boolean Mem.isLast) (by simp [memAir]) 0 hN
      simp only [Mem.boolean, Mem.isLast, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
        Expr.eval_airval, Air.env_airval, Int.cast_one, Int.cast_zero, sub_zero] at e
      rcases mul_eq_zero.1 e with h | h
      · exact .inl h
      · exact .inr (sub_eq_zero.1 h).symm
    have mult_pull : (Mem.pullStart.eval ((memAir N).env inst) 0).mult = -1 := by
      simp [BusTerm.eval, BusKind.sign, Mem.pullStart]
    have mult_push : (Mem.pushEnd.eval ((memAir N).env inst) 0).mult = 1 - inst.airval 2 := by
      simp [BusTerm.eval, BusKind.sign, Mem.pushEnd, Mem.isLast]
    have b3 : Mem.pullStart.busId = MEMORY_CONTINUATION_BUS_ID := rfl
    have b4 : Mem.pushEnd.busId = MEMORY_CONTINUATION_BUS_ID := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      rcases memAir_mem_continuation hx hxb with rfl | rfl
      · exact .inr (.inr mult_pull)
      · rw [mult_push]
        rcases hlast with h | h <;> simp [h]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, memAir_countP_continuation _ fun x h => by simp_all]
      rcases hlast with h | h <;>
        simp [Mem.pushes, b3, b4, mult_pull, mult_push, h, one_ne.symm, List.count_singleton,
          MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, memAir_countP_continuation _ fun x h => by simp_all]
      rcases hlast with h | h <;>
        simp [Mem.pulls, b3, b4, mult_pull, mult_push, h, one_ne, List.count_singleton]

open Mem in
/-- Mem as a formal AIR, with `N > 0` rows: it relies on the range buses only, adds no requirement
that needs a guarantee, and counts the memory bus and its continuation bus. It needs rows: that
the flag of the last segment is a boolean, and so the multiplicity of its end push `0` or `1`, is
a constraint on rows. -/
def memFormal (N : ℕ) (hN : 0 < N) (channels : Channels (ZMod p))
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h22 : channels (rangeBusId 0 (2 ^ 22 - 1)) = (rangeChannel 0 (2 ^ 22 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID =
      memoryContinuation.toRaw) (hp : 2 < p) :
    FormalAir (ZMod p) channels where
  air := memAir N
  Spec := MemBounds N
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), rangeBusId 0 (2 ^ 22 - 1)]
  soundness := memAir_soundness N channels h16 h22 h_mem h_cont
  requirementBuses := []
  requirementBuses_complete := Air.requirements_of_terms (by
    intro t ht _ inst _ i _
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rangeCheck_requirements h16 _ _ _
      | exact rangeCheck_requirements h22 _ _ _
      | exact BusTerm.counted_requirements h_mem
      | exact BusTerm.counted_requirements h_cont)
  countedBuses := [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
  pushes := Mem.pushes N
  pulls := Mem.pulls N
  ledger _ hbus _ hc := memAir_ledger hp hN hbus hc

end

end Zisk
