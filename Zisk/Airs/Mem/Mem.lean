import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import PilLean.Std.Permutation
import PilLean.Std.Direct
import PilLean.Std.Fixed
import PilLean.Arguments.Memory
import PilLean.Arguments.Clock
import PilLean.Utils.ZMod
import Zisk.OperationBus
import Zisk.ISA.Machine

/-!
# Mem

A cut-down `state-machines/mem/pil/mem.pil`: one mutable region of 64-bit words, at word addresses;
on the memory bus, as in ZisK, an access is at the byte address of its word, `addr * 8`, and of 8
bytes.
The memory holds every access of the run as a log sorted by address, then by step; each read
returns the value of the access before it at the same address, or 0 at an address's first access.

Where it deviates from ZisK:

1. Our model is narrower, so some fields carry no information

  - One region, ZisK's RAM: `base_address = 0xC000_0000` and `size_mb = 2048`,
    so word addresses from `0x1800_0000` to `0x27FF_FFFF`. The
    continuation messages carry `base_address` to keep the regions' chains apart,
    and the chain starts at the region's first word.
  - One access per row, and no dual mode: ZisK's RAM is `Mem(…, dual_mem: 1, lanes_x_row: 4)`, four
    accesses per row, each of which may also hold a second read (`step_dual`, `sel_dual`).
  - The region checks (`distance_base`, `distance_end`) are ZisK's for a large region (`large_mem`,
    two 16-bit chunks each): each segment starts at most `2³²` words above the region's first word
    and ends at most at its last. As the addresses only go up within a segment, by at most `2³⁸`
    per row, every address of a segment is in the region when its rows' increments cannot wrap
    around the field: `M · 2³⁸ + 2³⁴ < p` for `M` rows per instance (`Mem.addr_le`). This is
    ZisK's own argument, which bounds `N ≤ 2²⁴`. Our PIL asserts the same bound; the proof takes
    the weaker `M · 2³⁸ + 2³⁴ < p` as a hypothesis, which `N ≤ 2²⁴` gives over Goldilocks.

2. Choices made to keep the proof simpler

  - Padding.
    - In ZisK: every row is emitted on the bus. Padding rows are real reads of the region's last word,
      and a lookup with multiplicity `-padding_size` takes them back.
    - In ours: padding rows have `is_access = 0`. They aren't emitted, and they must repeat the row before
      them; after the first padding row, every later row is padding too.
    - Why: our counting theorem (`pushesOn_perm_pullsOn`) assumes every multiplicity is 0, 1 or −1.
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
  - The no-wrap argument. Addresses are bounded by the region checks, as in ZisK. Steps are bounded
    by ZisK's check on `segment_last_step` (`MemLastStep`): every segment starts below `2³⁸`, and its
    `M` rows climb less than `p` from there when `M · 2³⁸ + 2⁴⁰ < p`. ZisK's source gives a second
    reason, that every emitted row's step is a step Main used, and says either suffices. That one
    does not hold: MemAlign's reads that only feed each other (`PilLean.resolve`) pull words at any
    step. So the log keeps only the accesses below `2³⁹` (`Mem.keptAccesses`): every write is one
    (the memory bus gives it), and a run of reads past `2³⁹` at one address is either at its start,
    reading 0, or after the accesses kept there, with none kept after it (`Mem.Mode`). It cannot
    reach the next segment, which starts below `2³⁸`.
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

/-- An access to a register held in Main. -/
def MEMORY_REG_OP : ℕ := 3

/-- An initialization of a word of the ROM's data, by the ROM. -/
def MEMORY_ROM_INIT_OP : ℕ := 4

/-- The memory step of the initializations of the program's data: the store of the first step. -/
def MEMORY_INIT_STEP : ℕ := 3

/-- The memory steps before the first main step's. -/
def RESERVED_MEM_STEPS : ℕ := 1

/-- The memory steps of a main step: its loads of `a` and `b`, its store of `c`, and one more. -/
def MAX_MEM_STEPS_PER_MAIN_STEP : ℕ := 4

/-- `bytes`: the bytes of a word. -/
def MEM_BYTES : ℕ := 8

/-- `base_address`: the byte address the region starts at. -/
def BASE_ADDRESS : ℕ := RAM_ADDR

/-- `size_mb`: the size of the region, in MB -/
def SIZE_MB : ℕ := RAM_WINDOW_SIZE / (1024 * 1024)

/-- `internal_base_address = base_address / bytes`: the first word address of the region. -/
def INTERNAL_BASE_ADDR : ℕ := BASE_ADDRESS / MEM_BYTES

/-- `internal_end_address = (base_address + mem_size - 1) / bytes`: the last word address of the
region. -/
def INTERNAL_END_ADDR : ℕ := (BASE_ADDRESS + SIZE_MB * 1024 * 1024 - 1) / MEM_BYTES

/-- The region is the RAM. -/
lemma internal_addrs : INTERNAL_BASE_ADDR = 0x1800_0000 ∧ INTERNAL_END_ADDR = 0x27FF_FFFF := by
  decide

namespace Mem

/-! AIR elements -/
/-- Witness column `addr`: the word address of the access. -/
def addr : Expr := .witness 0 0
/-- Witness column `step`: the memory step of the access. -/
def step : Expr := .witness 1 0
/-- Witness column `addr_changes`: `1` when the access is at a new address, higher than that of the
access before it; `0` when it is at the same address. -/
def addrChanges : Expr := .witness 2 0
/-- Witness column `value[k]`: the `k`-th limb of the word the access writes or reads. -/
def value (k : ℕ) : Expr := .witness (3 + k) 0
/-- Witness column `wr`: `1` when the access is a write, `0` when it is a read. -/
def wr : Expr := .witness 5 0
/-- Witness column `is_access`: `1` on a row that holds a memory access, `0` on a padding row. -/
def isAccess : Expr := .witness 6 0
/-- Witness column `l_increment`: the low 22-bit chunk of the increment from the access before, less
one: of the address on a new address, of the step otherwise. -/
def lInc : Expr := .witness 7 0
/-- Witness column `h_increment`: the high 16-bit chunk of the same increment. -/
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

/-- Air value `segment_number`: the number of this segment. -/
def segmentNumber : Expr := .airval 0
/-- Air value `is_first_segment`: `1` on the first segment. -/
def isFirst : Expr := .airval 1
/-- Air value `is_last_segment`: `1` on the last segment. -/
def isLast : Expr := .airval 2
/-- Air value `segment_previous_addr`: the address of the last access of the previous segment. -/
def segmentPreviousAddr : Expr := .airval 5
/-- Air value `segment_previous_step`: the step of the last access of the previous segment. -/
def segmentPreviousStep : Expr := .airval 6
/-- Air value `segment_previous_value[k]`: the `k`-th limb of the value of the last access of the
previous segment. -/
def segmentPreviousValue (k : ℕ) : Expr := .airval (3 + k)
/-- Air value `segment_last_addr`: the address of the last access of this segment. -/
def segmentLastAddr : Expr := .airval 9
/-- Air value `segment_last_step`: the step of the last access of this segment. -/
def segmentLastStep : Expr := .airval 10
/-- Air value `segment_last_value[k]`: the `k`-th limb of the value of the last access of this
segment. -/
def segmentLastValue (k : ℕ) : Expr := .airval (7 + k)
/-- Air value `distance_base[k]`: the `k`-th 16-bit chunk of the distance from the first word of the
region to `segment_previous_addr`. -/
def distanceBase (k : ℕ) : Expr := .airval (11 + k)
/-- Air value `distance_end[k]`: the `k`-th 16-bit chunk of the distance from `segment_last_addr` to
the last word of the region. -/
def distanceEnd (k : ℕ) : Expr := .airval (13 + k)
/-- Air value `last_step_chunks[k]`: `segment_last_step` in a 22-bit chunk (`k = 0`) and a 16-bit
chunk (`k = 1`). -/
def lastStepChunk (k : ℕ) : Expr := .airval (15 + k)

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

/-- `previous_segment_addr - internal_base_address === distance_base[0] + 0x10000 * distance_base[1]`:
the segment starts in the region. -/
def regionBase : Expr :=
  .sub (.sub segmentPreviousAddr (.const INTERNAL_BASE_ADDR))
    (.add (distanceBase 0) (.mul (.const 65536) (distanceBase 1)))
/-- `internal_end_address - segment_last_addr === distance_end[0] + 0x10000 * distance_end[1]`:
the segment ends in the region. -/
def regionEnd : Expr :=
  .sub (.sub (.const INTERNAL_END_ADDR) segmentLastAddr)
    (.add (distanceEnd 0) (.mul (.const 65536) (distanceEnd 1)))

/-- `segment_last_step === last_step_chunks[0] + 2**22 * last_step_chunks[1]`: the step the
segment hands on, in a 22-bit and a 16-bit chunk. -/
def lastStepBound : Expr :=
  .sub segmentLastStep (.add (lastStepChunk 0) (.mul (.const (2 ^ 22)) (lastStepChunk 1)))

/-- `mem_op = wr * (MEMORY_STORE_OP - MEMORY_LOAD_OP) + MEMORY_LOAD_OP` -/
def memOp : Expr :=
  .add (.mul wr (.const ((MEMORY_STORE_OP : ℤ) - MEMORY_LOAD_OP))) (.const MEMORY_LOAD_OP)

/-- `permutation_proves(MEMORY_ID, [mem_op, addr * 8, step, 8, ...value], sel: is_access)`: on the
bus, the address is a byte address, and the access is of the 8 bytes of a word. -/
def proveAccess : BusTerm :=
  permutationProves MEMORY_BUS_ID [memOp, .mul addr (.const 8), step, .const 8, value 0, value 1]
    isAccess

/-- `direct_update_assumes(MEMORY_CONTINUATION_ID, [base_address, segment_number, is_first_segment,
segment_previous_addr, segment_previous_step, ...segment_previous_value])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MEMORY_CONTINUATION_BUS_ID
    [.const BASE_ADDRESS, segmentNumber, isFirst, segmentPreviousAddr, segmentPreviousStep,
      segmentPreviousValue 0, segmentPreviousValue 1]

/-- `direct_update_proves(MEMORY_CONTINUATION_ID, [base_address, segment_number + 1, 0,
segment_last_addr, segment_last_step, ...segment_last_value], sel: 1 - is_last_segment)` -/
def pushEnd : BusTerm :=
  directUpdateProves MEMORY_CONTINUATION_BUS_ID
    [.const BASE_ADDRESS, .add segmentNumber (.const 1), .const 0, segmentLastAddr,
      segmentLastStep, segmentLastValue 0, segmentLastValue 1]
    (.sub (.const 1) isLast)

/-- `direct_global_update_proves(MEMORY_CONTINUATION_ID, [base_address, 0, 1,
internal_base_address, 0, 0, 0])`: the log starts empty, at the region's first word, in segment 0,
the first; a global term of the system. -/
def memoryStart : BusTerm :=
  { kind := .proves, busId := MEMORY_CONTINUATION_BUS_ID,
    msg := [.const BASE_ADDRESS, .const 0, .const 1, .const INTERNAL_BASE_ADDR, .const 0, .const 0,
      .const 0] }

/-! Helpers for Main -/

/-- `main_step_to_mem_step(step, k) = RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * step + k`:
the memory step of the `k`-th access of a main step. -/
def mainStepToMemStep (mainStep : Expr) (k : ℕ) : Expr :=
  .add (.add (.const RESERVED_MEM_STEPS) (.mul (.const MAX_MEM_STEPS_PER_MAIN_STEP) mainStep))
    (.const k)

/-- `mem_load(addr, mem_step, bytes, value, sel)`: a load of `bytes` bytes at the byte address
`addr`, assumed on the memory bus. -/
@[simp] def memLoad (address memStep bytes : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID ([.const MEMORY_LOAD_OP, address, memStep, bytes] ++ v) s

/-- `mem_store(addr, mem_step, bytes, value, sel)`: a store of `bytes` bytes at the byte address
`addr`, assumed on the memory bus. -/
@[simp] def memStore (address memStep bytes : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID ([.const MEMORY_STORE_OP, address, memStep, bytes] ++ v) s

/-- `mem_op_assumes(op, addr, mem_step, bytes, value, sel)`: the access
`[op, addr, mem_step, bytes, ...value]`, pulled from the memory bus. -/
@[simp] def memOpAssumes (op address memStep bytes : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationAssumes MEMORY_BUS_ID ([op, address, memStep, bytes] ++ v) s

/-- `mem_op_proves(op, addr, mem_step, bytes, value, sel)`: the access
`[op, addr, mem_step, bytes, ...value]`, pushed on the memory bus. -/
@[simp] def memOpProves (op address memStep bytes : Expr) (v : List Expr) (s : Expr) : BusTerm :=
  permutationProves MEMORY_BUS_ID ([op, address, memStep, bytes] ++ v) s

end Mem

open Mem in
/-- Mem on `N` rows, as data: its 9 witness columns, its fixed column `SEGMENT_L1`, its 17 air
values, its constraints and its bus terms, transcribed from the PIL in `pil/mem.pil`. -/
def memAir (N : ℕ) : Air where
  name := "Mem"
  N := N
  witness := ["addr", "step", "addr_changes", "value[0]", "value[1]", "wr", "is_access",
    "l_increment", "h_increment"]
  fixed := [firstRow]
  airvals := ["segment_number", "is_first_segment", "is_last_segment",
    "segment_previous_value[0]", "segment_previous_value[1]", "segment_previous_addr",
    "segment_previous_step", "segment_last_value[0]", "segment_last_value[1]", "segment_last_addr",
    "segment_last_step", "distance_base[0]", "distance_base[1]", "distance_end[0]",
    "distance_end[1]", "last_step_chunks[0]", "last_step_chunks[1]"]
  constraints := [boolean isFirst, boolean isLast, firstIsZero, boolean addrChanges, boolean wr,
    boolean isAccess,
    lastValueEq 0, lastValueEq 1, lastAddrEq, lastStepEq,
    increment, sameAddr, firstChanges,
    read 0, read 1,
    padEnd, padAddr, padStep, padValue 0, padValue 1,
    regionBase, regionEnd, lastStepBound]
  busTerms := [pullStart, pushEnd,
    rangeCheck lInc 0 (2 ^ 22 - 1), rangeCheck hInc 0 (2 ^ 16 - 1),
    proveAccess,
    rangeCheck (distanceBase 0) 0 (2 ^ 16 - 1), rangeCheck (distanceBase 1) 0 (2 ^ 16 - 1),
    rangeCheck (distanceEnd 0) 0 (2 ^ 16 - 1), rangeCheck (distanceEnd 1) 0 (2 ^ 16 - 1),
    rangeCheck (lastStepChunk 0) 0 (2 ^ 22 - 1), rangeCheck (lastStepChunk 1) 0 (2 ^ 16 - 1)]

/-! ## Channels -/

variable {p : ℕ}

/-- The memory bus, `[op, addr, step, bytes, value[0], value[1]]`, with `addr` a byte address,
carries no predicate: that the accesses Main assumes are those Mem proves comes from counting its
messages (`Zisk.MemoryBus`). -/
def memory : Channel (ZMod p) := Channel.counted "memory" 6

/-- Mem's continuation bus, `[segment_number, is_first_segment, addr, step, value[0], value[1]]`,
carries no predicate: that the segments form one log comes from counting its messages
(`Zisk.Segments`). -/
def memoryContinuation : Channel (ZMod p) := Channel.counted "memory continuation" 7

/-! ## Soundness -/

open Mem in
/-- What the range checks of a Mem instance give: every row's increment is made of a 22-bit and a
16-bit chunk. -/
def MemBounds (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  ∀ i < N, (inst.witness 7 i).val < 2 ^ 22 ∧ (inst.witness 8 i).val < 2 ^ 16

/-- What the region checks of a Mem instance with rows give. -/
def MemRegion (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  0 < N → ∃ b e : ℕ, b < 2 ^ 32 ∧ e < 2 ^ 32 ∧
    inst.airval 5 = ((INTERNAL_BASE_ADDR + b : ℕ) : ZMod p) ∧
    (INTERNAL_END_ADDR : ZMod p) - inst.airval 9 = (e : ZMod p)

/-- What the last-step check of a Mem instance with rows gives: the step it hands on to the next
segment is below `2³⁸`. -/
def MemLastStep (N : ℕ) (inst : Instance (ZMod p)) : Prop := 0 < N → (inst.airval 10).val < 2 ^ 38

open Mem in
/-- Mem is sound in every system that gives its range buses their meanings, and its memory and
continuation buses no predicate: its pushes there carry no requirement, and its spec is the bounds
its range checks give. -/
theorem memAir_soundness [NeZero p] (N : ℕ) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p))
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h22 : channels (rangeBusId 0 (2 ^ 22 - 1)) = (rangeChannel 0 (2 ^ 22 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID =
      memoryContinuation.toRaw) :
    (memAir N).Soundness channels rank
      (fun _ inst => MemBounds N inst ∧ MemRegion N inst ∧ MemLastStep N inst) := by
  apply Air.soundness_of_rows
  · intro _ inst _ i _ x hx _
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rangeCheck_requirements h16 _ _ _
      | exact rangeCheck_requirements h22 _ _ _
      | exact BusTerm.counted_requirements h_mem
      | simp [pullStart, pushEnd] at hs
  · intro _ inst _ x hx _
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact BusTerm.counted_requirements h_cont
      | simp [proveAccess] at hs
  · intro _ inst hc hg
    have range (t : BusTerm) (ht : t ∈ (memAir N).rowTerms) {i : ℕ} (hi : i < (memAir N).N) :=
      Air.guarantees_of_rowTerm hg ht hi trivial
    refine ⟨fun i hi => ?_, fun hN => ?_, fun hN => ?_⟩
    · have hi' : i < (memAir N).N := hi
      have g9 := rangeCheck_guarantees h22 (range (rangeCheck lInc 0 (2 ^ 22 - 1))
        (by simp [Air.rowTerms, memAir]) hi')
      have g10 := rangeCheck_guarantees h16 (range (rangeCheck hInc 0 (2 ^ 16 - 1))
        (by simp [Air.rowTerms, memAir]) hi')
      simp only [lInc, hInc, Air.eval_witness_cur _ _ hi'] at g9 g10
      omega
    · -- the four 16-bit chunks of the distances, on the first row
      have h0 : 0 < (memAir N).N := hN
      have chunk (e : Expr) (ht : rangeCheck e 0 (2 ^ 16 - 1) ∈ (memAir N).rowTerms) :=
        rangeCheck_guarantees h16 (range _ ht h0)
      have b0 := chunk (distanceBase 0) (by simp [Air.rowTerms, memAir])
      have b1 := chunk (distanceBase 1) (by simp [Air.rowTerms, memAir])
      have e0 := chunk (distanceEnd 0) (by simp [Air.rowTerms, memAir])
      have e1 := chunk (distanceEnd 1) (by simp [Air.rowTerms, memAir])
      simp only [distanceBase, distanceEnd, Expr.eval_airval, Air.env_airval, Nat.reduceAdd]
        at b0 b1 e0 e1
      have rb := hc regionBase (by simp [memAir]) 0 h0
      have re := hc regionEnd (by simp [memAir]) 0 h0
      simp only [regionBase, regionEnd, segmentPreviousAddr, segmentLastAddr, distanceBase,
        distanceEnd, Expr.eval_sub', Expr.eval_add', Expr.eval_mul', Expr.eval_const,
        Expr.eval_airval, Air.env_airval, Nat.reduceAdd, Int.cast_natCast, sub_eq_zero] at rb re
      -- a sum of two 16-bit chunks is a 32-bit number
      have sum (a b : ZMod p) (ha : a.val ≤ 2 ^ 16 - 1) (hb : b.val ≤ 2 ^ 16 - 1) :
          a + ((65536 : ℤ) : ZMod p) * b = ((a.val + 65536 * b.val : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        norm_num
      rw [sum _ _ b0.2 b1.2] at rb
      rw [sum _ _ e0.2 e1.2] at re
      refine ⟨(inst.airval 11).val + 65536 * (inst.airval 12).val,
        (inst.airval 13).val + 65536 * (inst.airval 14).val, by omega, by omega, ?_, re⟩
      rw [Nat.cast_add, ← rb]
      ring
    · -- the two chunks of the last step, on the first row
      have h0 : 0 < (memAir N).N := hN
      have c0 := rangeCheck_guarantees h22 (range (rangeCheck (lastStepChunk 0) 0 (2 ^ 22 - 1))
        (by simp [Air.rowTerms, memAir]) h0)
      have c1 := rangeCheck_guarantees h16 (range (rangeCheck (lastStepChunk 1) 0 (2 ^ 16 - 1))
        (by simp [Air.rowTerms, memAir]) h0)
      simp only [lastStepChunk, Expr.eval_airval, Air.env_airval, Nat.reduceAdd] at c0 c1
      have e := hc lastStepBound (by simp [memAir]) 0 h0
      simp only [lastStepBound, segmentLastStep, lastStepChunk, Expr.eval_sub', Expr.eval_add',
        Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval, Nat.reduceAdd,
        sub_eq_zero] at e
      have : inst.airval 10 = (((inst.airval 15).val + 2 ^ 22 * (inst.airval 16).val : ℕ) : ZMod p) := by
        rw [e]; push_cast; simp
      rw [this, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by omega)

section
variable [Fact p.Prime]

/-! ## A Segment of the Log

What one Mem instance establishes about the log, given where it stands when the segment starts: its
selected rows follow on from there (`memAir_segment`), and it passes on where the log stands after
them. Where the log stands is the last access so far, or the start, which Mem carries as the
region's first word, step 0 and value 0 (`Mem.Carries`).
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
the start as the region's first word, step 0 and value 0, and an access as its own, which are
below `2³²` and `2³⁹`. -/
def Carries : Option (MemAccess (ZMod p × ZMod p)) → ZMod p → ZMod p → ZMod p → ZMod p → Prop
  | none, a, s, v0, v1 => a = (INTERNAL_BASE_ADDR : ZMod p) ∧ s = 0 ∧ v0 = 0 ∧ v1 = 0
  | some x, a, s, v0, v1 =>
    x.addr < 2 ^ 32 ∧ x.step < 2 ^ 39 ∧ a = x.addr ∧ s = x.step ∧ (v0, v1) = x.value

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- The first fixed column of Mem is `SEGMENT_L1`, `1` on the first row only. -/
lemma hL1 : (memAir N).fixed[0]? = some firstRow := rfl

/-- `previous_addr` is `padding_addr`, less `is_first_segment` on the first row. -/
lemma eval_previousAddr {i : ℕ} (hi : i < N) :
    previousAddr.eval ((memAir N).env publics inst) i =
      paddingAddr.eval ((memAir N).env publics inst) i - if i = 0 then inst.airval 1 else 0 := by
  have hi' : i < (memAir N).N := hi
  simp only [previousAddr, paddingAddr, L1, isFirst, segmentPreviousAddr, Expr.eval_add',
    Expr.eval_mul',
    Expr.eval_sub', Expr.eval_airval, Air.env_airval, eval_firstRow hL1 hi']
  split_ifs <;> ring

/-- On the row after `i`, the previous address, step and value are row `i`'s. -/
lemma eval_prev_succ {i : ℕ} (hi : i + 1 < N) :
    paddingAddr.eval ((memAir N).env publics inst) (i + 1) =
        addr.eval ((memAir N).env publics inst) i ∧
      previousStep.eval ((memAir N).env publics inst) (i + 1) =
          step.eval ((memAir N).env publics inst) i ∧
      ∀ k, (previousValue k).eval ((memAir N).env publics inst) (i + 1) =
        (value k).eval ((memAir N).env publics inst) i := by
  have hi' : i + 1 < (memAir N).N := hi
  have hi'' : i < (memAir N).N := by simp [memAir]; omega
  refine ⟨?_, ?_, fun k => ?_⟩ <;>
    simp [paddingAddr, previousStep, previousValue, addrPrevRow, stepPrevRow, valuePrevRow, addr,
      step, value, L1, eval_firstRow hL1 hi',
      Air.eval_witness_prev _ _ hi', Air.eval_witness_cur _ _ hi'']

/-- On the first row, the previous address, step and value are the segment's. -/
lemma eval_prev_zero (hN : 0 < N) :
    paddingAddr.eval ((memAir N).env publics inst) 0 = inst.airval 5 ∧
      previousStep.eval ((memAir N).env publics inst) 0 = inst.airval 6 ∧
      ∀ k, (previousValue k).eval ((memAir N).env publics inst) 0 = inst.airval (3 + k) := by
  have h0 : 0 < (memAir N).N := hN
  refine ⟨?_, ?_, fun k => ?_⟩ <;>
    simp [paddingAddr, previousStep, previousValue, segmentPreviousAddr, segmentPreviousStep,
      segmentPreviousValue, L1,
      eval_firstRow hL1 h0]

/-- What the address reads on row `i`. -/
lemma eval_addr {i : ℕ} (hi : i < N) :
    addr.eval ((memAir N).env publics inst) i = (addrVal inst i : ZMod p) := by
  have hi' : i < (memAir N).N := hi
  simp [addr, addrVal, Air.eval_witness_cur _ _ hi']

/-- What the step reads on row `i`. -/
lemma eval_stepExpr {i : ℕ} (hi : i < N) :
    step.eval ((memAir N).env publics inst) i = (stepVal inst i : ZMod p) := by
  have hi' : i < (memAir N).N := hi
  simp [step, stepVal, Air.eval_witness_cur _ _ hi']

/-- A row whose access the log keeps: a selected row at a step below `2³⁹`. Reads at higher steps
are dropped: no access of the run is there. -/
def Kept (inst : Instance (ZMod p)) (i : ℕ) : Prop := inst.witness 6 i = 1 ∧ stepVal inst i < 2 ^ 39

/-- Whether the log keeps the access of a row is decidable. -/
instance (inst : Instance (ZMod p)) (i : ℕ) : Decidable (Kept inst i) := by
  unfold Kept; infer_instance

/-- The accesses of an instance the log keeps, in order. -/
def keptAccesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  ((List.range N).filter fun i => decide (Kept inst i)).map (access inst)

/-- Where the log stands after a row, `a`, `s`, `v0`, `v1`, with `x` the last access it keeps:
either the row is `x` (`Carries`); or it is a read past `2³⁹` at the address of `x`, which the
steps reach going up from `x` and cannot pass `bound` within the segment; or it is a read of 0 past
`2³⁹`, at an address above every access kept so far, which no access kept so far shares. -/
def Mode (x : Option (MemAccess (ZMod p × ZMod p))) (a s v0 v1 : ZMod p) (bound : ℕ) : Prop :=
  Carries x a s v0 v1 ∨
  (∃ y, x = some y ∧ y.addr < 2 ^ 32 ∧ a = y.addr ∧ 2 ^ 39 ≤ s.val ∧ s.val < bound) ∨
  (2 ^ 39 ≤ s.val ∧ v0 = 0 ∧ v1 = 0 ∧ ∃ n : ℕ, n < 2 ^ 32 ∧ a = n ∧ ∀ y, x = some y → y.addr < n)

/-- Where the log stands under a bound stands under a larger one. -/
lemma Mode.mono {x : Option (MemAccess (ZMod p × ZMod p))} {a s v0 v1 : ZMod p} {b b' : ℕ}
    (h : Mode x a s v0 v1 b) (hb : b ≤ b') : Mode x a s v0 v1 b' := by
  rcases h with h | ⟨y, h1, h2, h3, h4, h5⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨y, h1, h2, h3, h4, by omega⟩)
  · exact .inr (.inr h)

/-- One row of the log: if the log keeps it, its access follows on from `x`, the last access kept;
either way it carries where the log stands after it. A selected row's address is below `2³²`, and
a write's step below `2³⁹`, which the region checks and the memory bus give. -/
lemma row_follows (hpN : N * 2 ^ 38 + 2 ^ 40 < p) (hc : (memAir N).ConstraintsHold publics inst)
    (hb : MemBounds N inst) {i : ℕ} (hi : i < N)
    (haddr : inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32)
    (hwrite : inst.witness 6 i = 1 → inst.witness 5 i = 1 → stepVal inst i < 2 ^ 39)
    {x : Option (MemAccess (ZMod p × ZMod p))}
    (hx : Mode x (paddingAddr.eval ((memAir N).env publics inst) i)
      (previousStep.eval ((memAir N).env publics inst) i)
          ((previousValue 0).eval ((memAir N).env publics inst) i)
      ((previousValue 1).eval ((memAir N).env publics inst) i) (2 ^ 39 + i * 2 ^ 38))
    (hf : i = 0 → inst.airval 1 = 1 → x = none) :
    (Kept inst i → MemAccess.Follows (fun _ => (0, 0)) x (access inst i)) ∧
      Mode (if Kept inst i then some (access inst i) else x)
        (addr.eval ((memAir N).env publics inst) i) (step.eval ((memAir N).env publics inst) i)
        (inst.witness 3 i) (inst.witness 4 i) (2 ^ 39 + (i + 1) * 2 ^ 38) := by
  have hi' : i < (memAir N).N := hi
  have holds (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env publics inst) i = 0 := hc e he i hi'
  have bool (x : Expr) (hx : boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env publics inst) i = 0 ∨ x.eval ((memAir N).env publics inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hsel := bool isAccess (by simp [memAir])
  have hac := bool addrChanges (by simp [memAir])
  have hwr := bool wr (by simp [memAir])
  have hfirst : inst.airval 1 = 0 ∨ inst.airval 1 = 1 := by
    simpa [isFirst] using bool isFirst (by simp [memAir])
  simp only [isAccess, addrChanges, wr, Air.eval_witness_cur _ _ hi'] at hsel hac hwr
  obtain ⟨b9, b10⟩ := hb i hi
  have eA := eval_addr (publics := publics) (inst := inst) hi
  have eS := eval_stepExpr (publics := publics) (inst := inst) hi
  have ePA := eval_previousAddr (publics := publics) (inst := inst) hi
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
  set pA := paddingAddr.eval ((memAir N).env publics inst) i
  set pS := previousStep.eval ((memAir N).env publics inst) i
  set pV0 := (previousValue 0).eval ((memAir N).env publics inst) i
  set pV1 := (previousValue 1).eval ((memAir N).env publics inst) i
  rcases hsel with h0 | h1
  · -- padding: the row repeats where the log stands
    have hk : ¬ Kept inst i := fun h => by rw [h.1] at h0; exact one_ne_zero h0
    simp only [h0, sub_zero, one_mul, sub_eq_zero] at pa ps pv0 pv1
    simp only [hk, ite_false, false_imp_iff, true_and]
    rw [pa, ps, pv0, pv1]
    exact Mode.mono hx (by nlinarith)
  -- a selected row
  simp only [h1, one_mul] at inc rd0 rd1
  have hA := haddr h1
  have hSp : stepVal inst i < p := ZMod.val_lt _
  have hkept : Kept inst i ↔ stepVal inst i < 2 ^ 39 := ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
  -- a row past `2³⁹` is a read
  have hread (hs : ¬ stepVal inst i < 2 ^ 39) : inst.witness 5 i = 0 := by
    rcases hwr with h | h
    · exact h
    · exact absurd (hwrite h1 h) hs
  have hw_of (hr : (access inst i).write = false) : inst.witness 5 i = 0 := by
    rcases hwr with h | h
    · exact h
    · simp [access, h] at hr
  -- a read returns the value before at the same address, and 0 at a new one
  have hval (hw : inst.witness 5 i = 0) :
      inst.witness 3 i = (1 - inst.witness 2 i) * pV0 ∧
        inst.witness 4 i = (1 - inst.witness 2 i) * pV1 := by
    simp only [hw, sub_zero, one_mul] at rd0 rd1
    exact ⟨sub_eq_zero.1 rd0, sub_eq_zero.1 rd1⟩
  -- the previous address, unless this is the very first row
  have hprevA (hx' : x ≠ none) : previousAddr.eval ((memAir N).env publics inst) i = pA := by
    rw [ePA]
    split_ifs with hi0
    · rcases hfirst with h | h
      · rw [h, sub_zero]
      · exact absurd (hf hi0 h) hx'
    · rw [sub_zero]
  -- the row, if kept, carries itself
  have carry (hs : stepVal inst i < 2 ^ 39) : Mode (some (access inst i))
      (addr.eval ((memAir N).env publics inst) i) (step.eval ((memAir N).env publics inst) i)
      (inst.witness 3 i) (inst.witness 4 i) (2 ^ 39 + (i + 1) * 2 ^ 38) :=
    .inl ⟨by simpa [access] using hA, by simpa [access] using hs, eA, eS, rfl⟩
  -- the row, if dropped, is a read of 0 at a new address above the log
  have fresh (hs : ¬ stepVal inst i < 2 ^ 39) (e3 : inst.witness 3 i = 0)
      (e4 : inst.witness 4 i = 0) (hlow : ∀ y, x = some y → y.addr < addrVal inst i) :
      Mode x (addr.eval ((memAir N).env publics inst) i) (step.eval ((memAir N).env publics inst) i)
        (inst.witness 3 i) (inst.witness 4 i) (2 ^ 39 + (i + 1) * 2 ^ 38) :=
    .inr (.inr ⟨by rw [eS, ZMod.val_natCast_of_lt hSp]; omega, e3, e4, addrVal inst i, hA, eA,
      hlow⟩)
  rcases hac with ha0 | ha1
  · -- the same address: a step later
    have hf0 : i = 0 → inst.airval 1 = 0 := by
      intro hi0
      subst hi0
      have := first
      simp only [↓reduceIte, mul_one, ha0, sub_zero] at this
      exact this
    have hpa : previousAddr.eval ((memAir N).env publics inst) i = pA := by
      rw [ePA]
      split_ifs with hi0
      · rw [hf0 hi0, sub_zero]
      · rw [sub_zero]
    simp only [ha0, sub_zero, one_mul, hpa, eA] at same
    simp only [ha0, zero_mul, zero_add, eS] at inc
    have ea : (addrVal inst i : ZMod p) = pA := sub_eq_zero.1 same
    have es : (stepVal inst i : ZMod p) = pS + d + 1 := by linear_combination inc
    have hv (hw : inst.witness 5 i = 0) : inst.witness 3 i = pV0 ∧ inst.witness 4 i = pV1 := by
      simpa [ha0] using hval hw
    rcases hx with hcar | ⟨y, rfl, hy, eya, hs1, hs2⟩ | ⟨hs1, ev0, ev1, n, hn, ena, hlow⟩
    · cases x with
      | none =>
        obtain ⟨-, es0, ev0, ev1⟩ := hcar
        rw [es0, zero_add] at es
        have : stepVal inst i = d + 1 :=
          natCast_inj (p := p) hSp (by omega) (by push_cast; exact es)
        have hk : Kept inst i := hkept.2 (by omega)
        refine ⟨fun _ hr => ?_, by simp only [hk, ↓reduceIte]; exact carry hk.2⟩
        obtain ⟨e3, e4⟩ := hv (hw_of hr)
        simp [access, e3, e4, ev0, ev1]
      | some y =>
        obtain ⟨hyA, hyS, eya, es0, ev⟩ := hcar
        rw [es0] at es
        have estep : stepVal inst i = y.step + d + 1 :=
          natCast_inj (p := p) hSp (by omega) (by push_cast; exact es)
        have eaddr : addrVal inst i = y.addr :=
          natCast_inj (p := p) (by omega) (by omega) (ea.trans eya)
        by_cases hs : stepVal inst i < 2 ^ 39
        · have hk : Kept inst i := hkept.2 hs
          refine ⟨fun _ => ⟨.inr ⟨by simp [access, eaddr], by simp [access]; omega⟩,
            fun hr => ⟨fun _ => ?_, fun hne => absurd eaddr (by simpa [access] using hne)⟩⟩,
            by simp only [hk, ↓reduceIte]; exact carry hs⟩
          obtain ⟨e3, e4⟩ := hv (hw_of hr)
          rw [← ev]; simp [access, e3, e4]
        · refine ⟨fun h => absurd (hkept.1 h) hs, ?_⟩
          simp only [show ¬ Kept inst i from fun h => hs (hkept.1 h), ite_false]
          refine .inr (.inl ⟨y, rfl, hyA, by rw [eA, eaddr], ?_, ?_⟩) <;>
            rw [eS, ZMod.val_natCast_of_lt hSp] <;> nlinarith
    · -- climbing past `2³⁹` from `y`: still past it, below the bound
      have hpS : (pS.val : ZMod p) = pS := ZMod.natCast_zmod_val pS
      have estep : stepVal inst i = pS.val + d + 1 :=
        natCast_inj (p := p) hSp (by nlinarith) (by push_cast; rw [hpS]; exact es)
      have hs : ¬ stepVal inst i < 2 ^ 39 := by omega
      refine ⟨fun h => absurd (hkept.1 h) hs, ?_⟩
      simp only [show ¬ Kept inst i from fun h => hs (hkept.1 h), ite_false]
      refine .inr (.inl ⟨y, rfl, hy, by rw [eA, ea, eya], ?_, ?_⟩) <;>
        rw [eS, ZMod.val_natCast_of_lt hSp] <;> nlinarith
    · -- after reads of 0 at a new address
      have eaddr : addrVal inst i = n := natCast_inj (p := p) (by omega) (by omega) (ea.trans ena)
      have hlow' : ∀ y, x = some y → y.addr < addrVal inst i := fun y hy => eaddr ▸ hlow y hy
      by_cases hs : stepVal inst i < 2 ^ 39
      · have hk : Kept inst i := hkept.2 hs
        refine ⟨fun _ => ?_, by simp only [hk, ↓reduceIte]; exact carry hs⟩
        cases x with
        | none =>
          intro hr
          obtain ⟨e3, e4⟩ := hv (hw_of hr)
          simp [access, e3, e4, ev0, ev1]
        | some y =>
          have := hlow' y rfl
          refine ⟨.inl (by simp [access]; omega), fun hr => ⟨fun h => by simp [access] at h; omega,
            fun _ => ?_⟩⟩
          obtain ⟨e3, e4⟩ := hv (hw_of hr)
          simp [access, e3, e4, ev0, ev1]
      · refine ⟨fun h => absurd (hkept.1 h) hs, ?_⟩
        simp only [show ¬ Kept inst i from fun h => hs (hkept.1 h), ite_false]
        obtain ⟨e3, e4⟩ := hv (hread hs)
        exact fresh hs (e3.trans ev0) (e4.trans ev1) hlow'
  · -- a higher address
    have hv (hw : inst.witness 5 i = 0) : inst.witness 3 i = 0 ∧ inst.witness 4 i = 0 := by
      simpa [ha1] using hval hw
    simp only [ha1, one_mul, eA] at inc
    -- every access kept so far is below
    have hlow : ∀ y, x = some y → y.addr < addrVal inst i := by
      intro y hy
      have hpa := hprevA (by rw [hy]; simp)
      rw [hpa] at inc
      -- the address before, as a number at least `y`'s
      obtain ⟨m, hm, hym, em⟩ : ∃ m : ℕ, m < 2 ^ 32 ∧ y.addr ≤ m ∧ pA = (m : ZMod p) := by
        rcases hx with ⟨⟩ | ⟨y', hy', hyA, eya, -⟩ | ⟨-, -, -, n, hn, ena, hl⟩
        · subst hy
          obtain ⟨hyA, -, eya, -⟩ := ‹Carries (some y) pA pS pV0 pV1›
          exact ⟨y.addr, hyA, le_rfl, eya⟩
        · rw [hy] at hy'; cases hy'
          exact ⟨y.addr, hyA, le_rfl, eya⟩
        · exact ⟨n, hn, (hl y hy).le, ena⟩
      rw [em] at inc
      have : addrVal inst i = m + d + 1 :=
        natCast_inj (p := p) (by omega) (by omega) (by push_cast; linear_combination inc)
      omega
    by_cases hs : stepVal inst i < 2 ^ 39
    · have hk : Kept inst i := hkept.2 hs
      refine ⟨fun _ => ?_, by simp only [hk, ↓reduceIte]; exact carry hs⟩
      cases x with
      | none =>
        intro hr
        obtain ⟨e3, e4⟩ := hv (hw_of hr)
        simp [access, e3, e4]
      | some y =>
        have := hlow y rfl
        refine ⟨.inl (by simp [access]; omega), fun hr => ⟨fun h => by simp [access] at h; omega,
          fun _ => ?_⟩⟩
        obtain ⟨e3, e4⟩ := hv (hw_of hr)
        simp [access, e3, e4]
    · refine ⟨fun h => absurd (hkept.1 h) hs, ?_⟩
      simp only [show ¬ Kept inst i from fun h => hs (hkept.1 h), ite_false]
      obtain ⟨e3, e4⟩ := hv (hread hs)
      exact fresh hs e3 e4 hlow

/-- The accesses the log keeps of the first `j + 1` rows: those of the first `j`, and row `j`'s if
the log keeps it. -/
lemma keptAccesses_succ (inst : Instance (ZMod p)) (j : ℕ) :
    keptAccesses (j + 1) inst =
      keptAccesses j inst ++ if Kept inst j then [access inst j] else [] := by
  simp only [keptAccesses, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : Kept inst j <;> simp [h]

/-- If every selected row's step is below `2³⁹`, the log keeps every access. -/
lemma keptAccesses_eq (h : ∀ i < N, inst.witness 6 i = 1 → stepVal inst i < 2 ^ 39) :
    keptAccesses N inst = accesses N inst := by
  simp only [keptAccesses, accesses]
  congr 1
  refine List.filter_congr fun i hi => ?_
  have := h i (List.mem_range.1 hi)
  by_cases hs : inst.witness 6 i = 1
  · have := this hs; simp [Kept, hs]; omega
  · simp [Kept, hs]

/-- **A segment of the log.** If a Mem instance starts where the log stands, `x`, and at the start
if it is the first segment, then the accesses it keeps follow on from `x`, and it ends carrying
where the log stands after them. Its selected rows' addresses are below `2³²`, its writes' steps
below `2³⁹`, and the step it hands on below `2³⁸`: so a run of reads it drops ends within it. -/
theorem memAir_segment (hpN : N * 2 ^ 38 + 2 ^ 40 < p) (hN : 0 < N)
    (hc : (memAir N).ConstraintsHold publics inst) (hb : MemBounds N inst)
    (hlast : MemLastStep N inst)
    (haddr : ∀ i < N, inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32)
    (hwrite : ∀ i < N, inst.witness 6 i = 1 → inst.witness 5 i = 1 → stepVal inst i < 2 ^ 39)
    {x : Option (MemAccess (ZMod p × ZMod p))}
    (hx : Carries x (inst.airval 5) (inst.airval 6) (inst.airval 3) (inst.airval 4))
    (hf : inst.airval 1 = 1 → x = none) :
    LogFrom (fun _ => (0, 0)) x (keptAccesses N inst) ∧
      Carries ((keptAccesses N inst).getLast?.or x) (inst.airval 9) (inst.airval 10)
        (inst.airval 7) (inst.airval 8) := by
  -- one more row: its access, if kept, follows on, and it carries where the log stands
  have extend (j : ℕ) (hj : j < N) (ih : LogFrom (fun _ => (0, 0)) x (keptAccesses j inst) ∧
      Mode ((keptAccesses j inst).getLast?.or x) (paddingAddr.eval ((memAir N).env publics inst) j)
        (previousStep.eval ((memAir N).env publics inst) j)
        ((previousValue 0).eval ((memAir N).env publics inst) j)
        ((previousValue 1).eval ((memAir N).env publics inst) j) (2 ^ 39 + j * 2 ^ 38)) :
      LogFrom (fun _ => (0, 0)) x (keptAccesses (j + 1) inst) ∧
        Mode ((keptAccesses (j + 1) inst).getLast?.or x) (addr.eval ((memAir N).env publics inst) j)
          (step.eval ((memAir N).env publics inst) j) (inst.witness 3 j) (inst.witness 4 j)
          (2 ^ 39 + (j + 1) * 2 ^ 38) := by
    obtain ⟨hlog, hmode⟩ := ih
    have hf' : j = 0 → inst.airval 1 = 1 → (keptAccesses j inst).getLast?.or x = none := by
      rintro rfl h
      simp [keptAccesses, hf h]
    obtain ⟨hfol, hmode'⟩ := row_follows hpN hc hb hj (haddr j hj) (hwrite j hj) hmode hf'
    rw [keptAccesses_succ, logFrom_append]
    by_cases hs : Kept inst j
    · simp only [hs, ite_true] at hmode' ⊢
      exact ⟨⟨hlog, hfol hs, trivial⟩, by simpa using hmode'⟩
    · simp only [hs, ite_false, List.append_nil] at hmode' ⊢
      exact ⟨⟨hlog, trivial⟩, hmode'⟩
  -- row by row, from where the segment starts
  have key : ∀ j < N, LogFrom (fun _ => (0, 0)) x (keptAccesses j inst) ∧
      Mode ((keptAccesses j inst).getLast?.or x) (paddingAddr.eval ((memAir N).env publics inst) j)
        (previousStep.eval ((memAir N).env publics inst) j)
        ((previousValue 0).eval ((memAir N).env publics inst) j)
        ((previousValue 1).eval ((memAir N).env publics inst) j) (2 ^ 39 + j * 2 ^ 38) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨e1, e2, e3⟩ := eval_prev_zero (publics := publics) (inst := inst) hN
      rw [e1, e2, e3 0, e3 1]
      exact ⟨trivial, .inl (by simpa [keptAccesses] using hx)⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2, e3⟩ := eval_prev_succ (publics := publics) (inst := inst) hj
      rw [e1, e2, e3 0, e3 1]
      simpa [value, Air.eval_witness_cur _ _ (show j < (memAir N).N by simp [memAir]; omega)]
        using extend j (by omega) (ih (by omega))
  -- the last row carries it out of the segment
  obtain ⟨hlog, hmode⟩ := extend (N - 1) (by omega) (key (N - 1) (by omega))
  rw [Nat.sub_add_cancel hN] at hlog hmode
  have hl : N - 1 < (memAir N).N := by simp [memAir]; omega
  have hLN : LN.eval ((memAir N).env publics inst) (N - 1) = 1 := by
    rw [LN, eval_firstRow_next hL1 hl]
    simp [memAir]
  have last (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env publics inst) (N - 1) = 0 := hc e he (N - 1) hl
  have la := last lastAddrEq (by simp [memAir])
  have ls := last lastStepEq (by simp [memAir])
  have lv0 := last (lastValueEq 0) (by simp [memAir])
  have lv1 := last (lastValueEq 1) (by simp [memAir])
  simp only [lastAddrEq, lastStepEq, lastValueEq, segmentLastAddr, segmentLastStep,
    segmentLastValue, value, hLN,
    Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval,
    Int.cast_zero, sub_zero, one_mul, sub_eq_zero, Air.eval_witness_cur _ _ hl] at la ls lv0 lv1
  rw [la, ls, lv0, lv1] at hmode
  refine ⟨hlog, ?_⟩
  -- the step it hands on is below `2³⁸`, so no run of dropped reads is under way
  have h38 := hlast hN
  rcases hmode with h | ⟨-, -, -, -, h, -⟩ | ⟨h, -⟩
  · exact h
  · omega
  · omega

/-! ## The Clock of the Log

Every access of the log, kept or not, by address and step: each may follow the one before it
(`PilLean.StepFollows`), within a segment and across segments, and each segment ends at a step
below `2³⁸`. So no address repeats a step (`PilLean.steps_distinct`).
-/

/-- The address and step of an access. -/
def entry (x : MemAccess (ZMod p × ZMod p)) : ℕ × ZMod p := (x.addr, (x.step : ZMod p))

/-- The address and step of the accesses of an instance, in order. -/
def entries (N : ℕ) (inst : Instance (ZMod p)) : List (ℕ × ZMod p) := (accesses N inst).map entry

/-- One row of the clock: a selected row may follow the access before it, `(a, s)`; a padding row
repeats it. -/
lemma row_entry (hc : (memAir N).ConstraintsHold publics inst) (hb : MemBounds N inst) {i : ℕ}
    (hi : i < N) (haddr : inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32) {a : ℕ} {s : ZMod p}
    (ha : a < 2 ^ 32) (hpa : paddingAddr.eval ((memAir N).env publics inst) i = (a : ZMod p))
    (hps : previousStep.eval ((memAir N).env publics inst) i = s) (hf : i = 0 → inst.airval 1 = 0)
    (hp : 2 ^ 40 < p) :
    (inst.witness 6 i = 1 → StepFollows (a, s) (addrVal inst i, inst.witness 1 i)) ∧
      (inst.witness 6 i = 0 → addr.eval ((memAir N).env publics inst) i = (a : ZMod p) ∧
        step.eval ((memAir N).env publics inst) i = s) := by
  have hi' : i < (memAir N).N := hi
  have holds (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env publics inst) i = 0 := hc e he i hi'
  have bool (x : Expr) (hx : boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env publics inst) i = 0 ∨ x.eval ((memAir N).env publics inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hac := bool addrChanges (by simp [memAir])
  simp only [addrChanges, Air.eval_witness_cur _ _ hi'] at hac
  obtain ⟨b9, b10⟩ := hb i hi
  have eA := eval_addr (publics := publics) (inst := inst) hi
  have ePA := eval_previousAddr (publics := publics) (inst := inst) hi
  have inc := holds increment (by simp [memAir])
  have same := holds sameAddr (by simp [memAir])
  have pa := holds padAddr (by simp [memAir])
  have ps := holds padStep (by simp [memAir])
  simp only [increment, sameAddr, isPadding, padAddr, padStep, isAccess, addrChanges, lInc, hInc,
    Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_const, Int.cast_one, Int.cast_zero,
    sub_zero, Air.eval_witness_cur _ _ hi'] at inc same pa ps
  set d := (inst.witness 7 i).val + 2 ^ 22 * (inst.witness 8 i).val with hd
  have hD : d < 2 ^ 38 := by omega
  have eD : inst.witness 7 i + ((2 ^ 22 : ℤ) : ZMod p) * inst.witness 8 i = (d : ZMod p) := by
    simp [hd]
  rw [eD] at inc
  have hpA : previousAddr.eval ((memAir N).env publics inst) i = (a : ZMod p) := by
    rw [ePA, hpa]
    split_ifs with hi0
    · rw [hf hi0, sub_zero]
    · rw [sub_zero]
  have eS : step.eval ((memAir N).env publics inst) i = inst.witness 1 i := by
    simp [step, Air.eval_witness_cur _ _ hi']
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · have hA := haddr h1
    simp only [h1, one_mul] at inc
    rw [hpA, eA, hps, eS] at inc
    rw [hpA, eA] at same
    rcases hac with h | h
    · simp only [h, sub_zero, one_mul, zero_mul, zero_add] at inc same
      refine .inr ⟨natCast_inj (p := p) (by omega) (by omega) (sub_eq_zero.1 same).symm,
        d, hD, by linear_combination inc⟩
    · simp only [h, one_mul] at inc
      have : addrVal inst i = a + d + 1 :=
        natCast_inj (p := p) (by omega) (by omega) (by push_cast; linear_combination inc)
      exact .inl (by simp; omega)
  · simp only [h0, sub_zero, one_mul, sub_eq_zero] at pa ps
    exact ⟨pa.trans hpa, ps.trans hps⟩

/-- The accesses of the first `j + 1` rows: those of the first `j`, and row `j`'s if it is
selected. -/
lemma accesses_succ (inst : Instance (ZMod p)) (j : ℕ) :
    accesses (j + 1) inst =
      accesses j inst ++ if inst.witness 6 j = 1 then [access inst j] else [] := by
  simp only [accesses, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : inst.witness 6 j = 1 <;> simp [h]

/-- **A segment of the clock.** If a Mem instance starts after the access `prev`, or at the start
of the log if `prev = none`, its accesses may each follow the one before, and it hands on the last
of them, at an address below `2³²`. -/
lemma memAir_entries (hp : 2 ^ 40 < p) (hN : 0 < N) (hc : (memAir N).ConstraintsHold publics inst)
    (hb : MemBounds N inst) (haddr : ∀ i < N, inst.witness 6 i = 1 → addrVal inst i < 2 ^ 32)
    {prev : Option (ℕ × ZMod p)}
    (hprev : ∀ e, prev = some e →
      e.1 < 2 ^ 32 ∧ inst.airval 5 = (e.1 : ZMod p) ∧ inst.airval 6 = e.2 ∧ inst.airval 1 = 0) :
    (prev.toList ++ entries N inst).IsChain StepFollows ∧
      ∀ e, (prev.toList ++ entries N inst).getLast? = some e →
        inst.airval 9 = (e.1 : ZMod p) ∧ inst.airval 10 = e.2 ∧ e.1 < 2 ^ 32 := by
  have hentry (j : ℕ) : entry (access inst j) = (addrVal inst j, inst.witness 1 j) := by
    simp [entry, access, stepVal]
  have hentries (j : ℕ) : entries (j + 1) inst =
      entries j inst ++ if inst.witness 6 j = 1 then [(addrVal inst j, inst.witness 1 j)] else [] := by
    rw [entries, accesses_succ, List.map_append]
    split_ifs <;> simp [entries, hentry]
  -- one more row
  have extend (j : ℕ) (hj : j < N)
      (ih : (prev.toList ++ entries j inst).IsChain StepFollows ∧
        ∀ e, (prev.toList ++ entries j inst).getLast? = some e →
          paddingAddr.eval ((memAir N).env publics inst) j = (e.1 : ZMod p) ∧
            previousStep.eval ((memAir N).env publics inst) j = e.2 ∧ e.1 < 2 ^ 32 ∧
            (j = 0 → inst.airval 1 = 0)) :
      (prev.toList ++ entries (j + 1) inst).IsChain StepFollows ∧
        ∀ e, (prev.toList ++ entries (j + 1) inst).getLast? = some e →
          addr.eval ((memAir N).env publics inst) j = (e.1 : ZMod p) ∧
            step.eval ((memAir N).env publics inst) j = e.2 ∧ e.1 < 2 ^ 32 := by
    obtain ⟨hch, hlast⟩ := ih
    have eA := eval_addr (publics := publics) (inst := inst) hj
    have eS : step.eval ((memAir N).env publics inst) j = inst.witness 1 j := by
      simp [step, Air.eval_witness_cur _ _ (show j < (memAir N).N from hj)]
    have hsel : inst.witness 6 j = 0 ∨ inst.witness 6 j = 1 := by
      have e := hc (boolean isAccess) (by simp [memAir]) j hj
      simp only [boolean, isAccess, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
        Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ (show j < (memAir N).N from hj)] at e
      rcases mul_eq_zero.1 e with h | h
      · exact .inl h
      · exact .inr (sub_eq_zero.1 h).symm
    rw [hentries]
    rcases hsel with h0 | h1
    · -- padding: the row repeats the last access
      simp only [h0, zero_ne_one, ite_false, List.append_nil]
      refine ⟨hch, fun e he => ?_⟩
      obtain ⟨hpa, hps, hea, hf⟩ := hlast e he
      obtain ⟨-, h⟩ := row_entry hc hb hj (haddr j hj) hea hpa hps hf hp
      obtain ⟨h1, h2⟩ := h h0
      exact ⟨h1, h2, hea⟩
    · simp only [h1, ite_true, ← List.append_assoc]
      refine ⟨?_, fun e he => ?_⟩
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton _, fun e he y hy => ?_⟩
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        obtain ⟨hpa, hps, hea, hf⟩ := hlast e he
        exact (row_entry hc hb hj (haddr j hj) hea hpa hps hf hp).1 h1
      · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq] at he
        subst he
        exact ⟨eA, eS, haddr j hj h1⟩
  -- row by row
  have key : ∀ j < N, (prev.toList ++ entries j inst).IsChain StepFollows ∧
      ∀ e, (prev.toList ++ entries j inst).getLast? = some e →
        paddingAddr.eval ((memAir N).env publics inst) j = (e.1 : ZMod p) ∧
          previousStep.eval ((memAir N).env publics inst) j = e.2 ∧ e.1 < 2 ^ 32 ∧
          (j = 0 → inst.airval 1 = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨e1, e2, -⟩ := eval_prev_zero (publics := publics) (inst := inst) hN
      refine ⟨by cases prev <;> simp [entries, accesses], fun e he => ?_⟩
      cases hpr : prev with
      | none => simp [hpr, entries, accesses] at he
      | some e' =>
        simp [hpr, entries, accesses] at he
        subst he
        obtain ⟨h1, h5, h6, hf⟩ := hprev e' hpr
        exact ⟨e1.trans h5, e2.trans h6, h1, fun _ => hf⟩
    | succ j ih =>
      intro hj
      obtain ⟨e1, e2, -⟩ := eval_prev_succ (publics := publics) (inst := inst) hj
      obtain ⟨hch, hl⟩ := extend j (by omega) (ih (by omega))
      refine ⟨hch, fun e he => ?_⟩
      obtain ⟨a1, a2, a3⟩ := hl e he
      exact ⟨e1.trans a1, e2.trans a2, a3, fun h => absurd h (by omega)⟩
  obtain ⟨hch, hl⟩ := extend (N - 1) (by omega) (key (N - 1) (by omega))
  rw [Nat.sub_add_cancel hN] at hch hl
  refine ⟨hch, fun e he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hl e he
  have hl' : N - 1 < (memAir N).N := by simp [memAir]; omega
  have hLN : LN.eval ((memAir N).env publics inst) (N - 1) = 1 := by
    rw [LN, eval_firstRow_next hL1 hl']
    simp [memAir]
  have la := hc lastAddrEq (by simp [memAir]) (N - 1) hl'
  have ls := hc lastStepEq (by simp [memAir]) (N - 1) hl'
  simp only [lastAddrEq, lastStepEq, segmentLastAddr, segmentLastStep, hLN, Expr.eval_sub',
    Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero,
    one_mul, sub_eq_zero] at la ls
  exact ⟨la.symm.trans a1, ls.symm.trans a2, a3⟩

/-- **One row of addresses.** Each row's address is the address before it, the segment's on the
first row, plus at most `2³⁸`: the log only goes up, by bounded increments. -/
lemma addr_step (hc : (memAir N).ConstraintsHold publics inst) (hb : MemBounds N inst) {i : ℕ}
    (hi : i < N) : ∃ δ : ℕ, δ ≤ 2 ^ 38 ∧
      inst.witness 0 i = (if i = 0 then inst.airval 5 else inst.witness 0 (i - 1)) + δ := by
  have hi' : i < (memAir N).N := hi
  have holds (e : Expr) (he : e ∈ (memAir N).constraints) :
      e.eval ((memAir N).env publics inst) i = 0 := hc e he i hi'
  have bool (x : Expr) (hx : boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env publics inst) i = 0 ∨ x.eval ((memAir N).env publics inst) i = 1 := by
    have e := holds _ hx
    simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have hsel := bool isAccess (by simp [memAir])
  have hac := bool addrChanges (by simp [memAir])
  have hfirst : inst.airval 1 = 0 ∨ inst.airval 1 = 1 := by
    have h0 := hc (boolean isFirst) (by simp [memAir]) i hi'
    simp only [boolean, isFirst, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero, Expr.eval_airval, Air.env_airval] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  simp only [isAccess, addrChanges, Air.eval_witness_cur _ _ hi'] at hsel hac
  -- the address before: the previous row's, or the segment's
  have hpad : paddingAddr.eval ((memAir N).env publics inst) i =
      if i = 0 then inst.airval 5 else inst.witness 0 (i - 1) := by
    split_ifs with h0
    · subst h0; exact (eval_prev_zero hi).1
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [(eval_prev_succ hi).1]
      simp [addr, Air.eval_witness_cur _ _ (show j < (memAir N).N by simp [memAir]; omega)]
  have ePA := eval_previousAddr (publics := publics) (inst := inst) hi
  rw [hpad] at ePA
  have inc := holds increment (by simp [memAir])
  have same := holds sameAddr (by simp [memAir])
  have first := holds firstChanges (by simp [memAir])
  have pa := holds padAddr (by simp [memAir])
  simp only [increment, sameAddr, firstChanges, isPadding, padAddr, isAccess, addrChanges, addr,
    lInc, hInc, isFirst, L1, Expr.eval_sub', Expr.eval_mul', Expr.eval_add', Expr.eval_const,
    Expr.eval_airval, Air.env_airval, Int.cast_one, Int.cast_zero, sub_zero,
    Air.eval_witness_cur _ _ hi', eval_firstRow hL1 hi'] at inc same first pa
  rw [hpad] at pa
  rw [ePA] at inc same
  -- the increment, below `2³⁸`
  obtain ⟨b7, b8⟩ := hb i hi
  set d := (inst.witness 7 i).val + 2 ^ 22 * (inst.witness 8 i).val with hd
  have eD : inst.witness 7 i + ((2 ^ 22 : ℤ) : ZMod p) * inst.witness 8 i = (d : ZMod p) := by
    simp [hd]
  rw [eD] at inc
  rcases hsel with h0 | h1
  · -- padding: the address repeats
    simp only [h0, sub_zero, one_mul, sub_eq_zero] at pa
    exact ⟨0, by norm_num, by rw [pa, Nat.cast_zero, add_zero]⟩
  · simp only [h1, one_mul] at inc
    rcases hac with ha0 | ha1
    · -- the same address: on the first row of the first segment it must change
      simp only [ha0, sub_zero, one_mul, mul_one, sub_eq_zero] at same first
      refine ⟨0, by norm_num, ?_⟩
      rw [same, Nat.cast_zero, add_zero]
      split_ifs with hi0
      · simp only [hi0, ite_true, mul_one] at first
        rw [first, sub_zero]
      · rw [sub_zero]
    · -- a new address, `d + 1` above, or `d` above the start of the first segment
      simp only [ha1, one_mul, sub_add_cancel] at inc
      have e : inst.witness 0 i = (if i = 0 then inst.airval 5 else inst.witness 0 (i - 1)) -
          (if i = 0 then inst.airval 1 else 0) + (d + 1 : ℕ) := by
        push_cast; linear_combination inc
      split_ifs at e with hi0
      · rcases hfirst with hf | hf
        · rw [hf, sub_zero] at e
          exact ⟨d + 1, by omega, by simpa [hi0] using e⟩
        · rw [hf] at e
          refine ⟨d, by omega, ?_⟩
          rw [e, hi0]; push_cast; ring
      · rw [sub_zero] at e
        exact ⟨d + 1, by omega, by simpa [hi0] using e⟩

/-- **The addresses stay in the region.** With fewer than `(p - 2³⁴) / 2³⁸` rows, every row's
address is a word of the region, from `INTERNAL_BASE_ADDR` to `INTERNAL_END_ADDR`: it is the
segment's start, in the region by the region check, plus the increments so far, and the last
row's, `segment_last_addr`, is at most the region's last word by the region check, without
wrapping around the field. -/
theorem addr_le (hpN : N * 2 ^ 38 + 2 ^ 34 < p) (hN : 0 < N)
    (hc : (memAir N).ConstraintsHold publics inst) (hb : MemBounds N inst) (hr : MemRegion N inst) :
    ∀ i < N, INTERNAL_BASE_ADDR ≤ addrVal inst i ∧ addrVal inst i ≤ INTERNAL_END_ADDR := by
  obtain ⟨B, E, hB, hE, eB, eE⟩ := hr hN
  -- row `i` is the start plus `s ≤ (i + 1) · 2³⁸`, and every row before it the start plus less
  have mono : ∀ i < N, ∃ s : ℕ, s ≤ (i + 1) * 2 ^ 38 ∧ inst.witness 0 i = inst.airval 5 + s ∧
      ∀ j ≤ i, ∃ s' ≤ s, inst.witness 0 j = inst.airval 5 + s' := by
    intro i
    induction i with
    | zero =>
      intro h0
      obtain ⟨δ, hδ, e⟩ := addr_step hc hb h0
      simp only [ite_true] at e
      exact ⟨δ, by omega, e, fun j hj => ⟨δ, le_rfl, by rw [Nat.le_zero.1 hj, e]⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨s, hs, e, hall⟩ := ih (by omega)
      obtain ⟨δ, hδ, e'⟩ := addr_step hc hb hi
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, e] at e'
      refine ⟨s + δ, by nlinarith, by rw [e']; push_cast; ring, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
      · obtain ⟨s', hs', e''⟩ := hall j (by omega)
        exact ⟨s', by omega, e''⟩
      · rw [show j = i + 1 by omega, e']
        exact ⟨s + δ, le_rfl, by push_cast; ring⟩
  obtain ⟨s, hs, e, hall⟩ := mono (N - 1) (by omega)
  -- the last row is `segment_last_addr`
  have hl : N - 1 < (memAir N).N := by simp [memAir]; omega
  have hLN : LN.eval ((memAir N).env publics inst) (N - 1) = 1 := by
    rw [LN, eval_firstRow_next hL1 hl]
    simp [memAir]
  have la := hc lastAddrEq (by simp [memAir]) (N - 1) hl
  simp only [lastAddrEq, segmentLastAddr, addr, hLN, Expr.eval_sub', Expr.eval_mul',
    Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_zero, sub_zero, one_mul,
    sub_eq_zero, Air.eval_witness_cur _ _ hl] at la
  -- so the region's first word + start + s + distance_end = its last word, as numbers
  rw [← la, e, eB] at eE
  have hs' : s ≤ N * 2 ^ 38 := by
    calc s ≤ (N - 1 + 1) * 2 ^ 38 := hs
      _ = N * 2 ^ 38 := by rw [Nat.sub_add_cancel hN]
  have key : INTERNAL_BASE_ADDR + B + s + E = INTERNAL_END_ADDR := by
    refine natCast_inj (p := p) (by rw [internal_addrs.1]; omega)
      (by rw [internal_addrs.2]; omega) ?_
    push_cast at eE ⊢
    linear_combination -eE
  intro i hi
  obtain ⟨s', hs'', e'⟩ := hall i (by omega)
  have : addrVal inst i = INTERNAL_BASE_ADDR + B + s' := by
    rw [addrVal, e', eB, ← Nat.cast_add, ZMod.val_natCast_of_lt (by rw [internal_addrs.1]; omega)]
  omega

end Mem

end


/-! ## What Mem Counts

The memory bus and Mem's continuation bus carry no predicate: the system counts their messages
(`FormalSystem.matched`). On the memory bus, a Mem instance pushes its accesses, one per selected
row. On its continuation bus, it pulls where its segment starts and, unless it is the last segment,
pushes where it ends. Its multiplicities there are its selectors, `0` or `1`, and `-1` for its pull.
-/

/-- The message of an access of 8 bytes on the memory bus, at its byte address:
`[op, addr, step, 8, ...value]`. -/
def accessMsg (x : MemAccess (ZMod p × ZMod p)) : Array (ZMod p) :=
  #[if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p), (x.addr : ZMod p),
    (x.step : ZMod p), 8, x.value.1, x.value.2]

/-- An access of `w` bytes as its message on the memory bus: `[op, addr, step, w, ...value]`. -/
def accessMsgW (x : MemAccess (ZMod p × ZMod p)) (w : ZMod p) : Array (ZMod p) :=
  #[if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p), (x.addr : ZMod p),
    (x.step : ZMod p), w, x.value.1, x.value.2]

/-- An access of 8 bytes is the message of a word access. -/
@[simp] lemma accessMsgW_eight (x : MemAccess (ZMod p × ZMod p)) : accessMsgW x 8 = accessMsg x :=
  rfl

/-- An access to a word, at the byte address of the word: 8 times its word address. -/
def toBytes {V : Type} (x : MemAccess V) : MemAccess V := { x with addr := 8 * x.addr }

/-- An access at a byte address, at the word address that holds it. -/
def toWords {V : Type} (x : MemAccess V) : MemAccess V := { x with addr := x.addr / 8 }

/-- Back to the word: the byte address of a word holds that word. -/
@[simp] lemma toWords_toBytes {V : Type} (x : MemAccess V) : toWords (toBytes x) = x := by
  simp [toWords, toBytes]

/-- A sum of ones, one for each element with a property, is how many elements have it. -/
lemma sum_map_ite_eq_countP {α : Type} (l : List α) (q : α → Bool) :
    (l.map fun x => if q x then 1 else 0).sum = l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    omega

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}

/-- The row terms of Mem. -/
lemma memAir_rowTerms :
    (memAir N).rowTerms = [rangeCheck Mem.lInc 0 (2 ^ 22 - 1), rangeCheck Mem.hInc 0 (2 ^ 16 - 1),
      Mem.proveAccess, rangeCheck (Mem.distanceBase 0) 0 (2 ^ 16 - 1),
      rangeCheck (Mem.distanceBase 1) 0 (2 ^ 16 - 1), rangeCheck (Mem.distanceEnd 0) 0 (2 ^ 16 - 1),
      rangeCheck (Mem.distanceEnd 1) 0 (2 ^ 16 - 1), rangeCheck (Mem.lastStepChunk 0) 0 (2 ^ 22 - 1),
      rangeCheck (Mem.lastStepChunk 1) 0 (2 ^ 16 - 1)] := by
  simp [Air.rowTerms, memAir, Mem.proveAccess, Mem.pullStart, Mem.pushEnd]

/-- Every interaction of Mem on the memory bus is the access of a row. -/
lemma memAir_mem_memory (hx : x ∈ (memAir N).interactions publics inst)
    (h_bus : x.busId = MEMORY_BUS_ID) :
    ∃ i < N, x = Mem.proveAccess.eval ((memAir N).env publics inst) i := by
  obtain ⟨t, ht, ⟨hscope, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨i, hi, ?_⟩
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd h_bus (rangeBusId_ne_of_lt (busId := MEMORY_BUS_ID) (by decide) _ _)
      | rfl
      | simp [Mem.pullStart, Mem.pushEnd] at hscope
  · exfalso
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [Mem.proveAccess, Mem.pullStart, Mem.pushEnd, MEMORY_BUS_ID,
      MEMORY_CONTINUATION_BUS_ID] at h_bus hscope

/-- Every interaction of Mem on its continuation bus is its start pull or its end push. -/
lemma memAir_mem_continuation (hx : x ∈ (memAir N).interactions publics inst)
    (h_bus : x.busId = MEMORY_CONTINUATION_BUS_ID) :
    x = Mem.pullStart.eval ((memAir N).env publics inst) 0 ∨ x =
        Mem.pushEnd.eval ((memAir N).env publics inst) 0 := by
  obtain ⟨t, ht, ⟨hscope, _, _, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · exfalso
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
    all_goals first
      | (simp [Mem.proveAccess, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at h_bus; done)
      | simp [Mem.pullStart, Mem.pushEnd] at hscope
  · simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inl rfl | exact .inr rfl | simp [Mem.proveAccess] at hscope

/-- A Mem instance adds two interactions to the memory continuation bus: its start pull and its
end push. -/
lemma memAir_countP_continuation (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_BUS_ID) :
    ((memAir N).interactions publics inst).countP q =
      (if q (Mem.pullStart.eval ((memAir N).env publics inst) 0) then 1 else 0) +
        (if q (Mem.pushEnd.eval ((memAir N).env publics inst) 0) then 1 else 0) := by
  have hterms : (memAir N).instanceTerms = [Mem.pullStart, Mem.pushEnd] := by
    simp [Air.instanceTerms, memAir, Mem.pullStart, Mem.pushEnd, Mem.proveAccess]
  have hrows : ((List.range (memAir N).N).flatMap
    ((memAir N).rowInteractions publics inst)).countP q =
      0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have hbus := hq x hqx
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, Air.rowTerms,
      List.mem_map, List.mem_filter] at hx
    obtain ⟨_, _, t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    all_goals first
      | (simp [Mem.proveAccess, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at hbus; done)
      | simp_all [Mem.pullStart, Mem.pushEnd]
  rw [Air.interactions, List.countP_append, hrows, Air.instanceInteractions, hterms]
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  omega

/-- Mem's interactions once per instance are on its continuation bus. -/
lemma memAir_countP_instance_memory (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_BUS_ID) :
    ((memAir N).instanceInteractions publics inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have := hq x hqx
  simp [Air.instanceInteractions, Air.instanceTerms, memAir, Mem.proveAccess, Mem.pullStart,
    Mem.pushEnd] at hx
  rcases hx with rfl | rfl <;> simp [BusTerm.eval, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at this

variable [Fact p.Prime]

/-- On one row, Mem pushes its access, if it is selected, to the memory bus, and pulls nothing
there. -/
lemma memAir_countP_row_memory (hp : 2 < p) (hc : (memAir N).ConstraintsHold publics inst) {i : ℕ}
    (hi : i < N) (m : Array (ZMod p)) :
    ((memAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      (if inst.witness 6 i = 1 ∧ accessMsg (toBytes (Mem.access inst i)) = m then 1 else 0) ∧
    ((memAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  have hi' : i < (memAir N).N := hi
  have one_ne := one_ne_neg_one (p := p) hp
  have bool (x : Expr) (hx : Mem.boolean x ∈ (memAir N).constraints) :
      x.eval ((memAir N).env publics inst) i = 0 ∨ x.eval ((memAir N).env publics inst) i = 1 := by
    have e := hc _ hx i hi'
    simp only [Mem.boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bS := bool Mem.isAccess (by simp [memAir])
  have bW := bool Mem.wr (by simp [memAir])
  simp only [Mem.isAccess, Mem.wr, Air.eval_witness_cur _ _ hi'] at bS bW
  have eP : Mem.proveAccess.eval ((memAir N).env publics inst) i =
      ⟨MEMORY_BUS_ID, inst.witness 6 i, accessMsg (toBytes (Mem.access inst i))⟩ := by
    rcases bW with hw | hw <;>
      simp [BusTerm.eval, Mem.proveAccess, BusKind.sign, accessMsg, toBytes, Mem.access, Mem.memOp, Mem.wr,
        Mem.isAccess, Mem.value, Mem.eval_addr hi, Mem.eval_stepExpr hi, hw,
        Air.eval_witness_cur _ _ hi', MEMORY_STORE_OP, MEMORY_LOAD_OP, one_add_one_eq_two, mul_comm]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rw [Air.rowInteractions, memAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eP]
  rcases bS with hs | hs <;> simp [List.countP_cons, BusTerm.eval, hr, hs, one_ne, MEMORY_BUS_ID]

/-- An instance of Mem pushes its accesses to the memory bus, and pulls nothing there. -/
lemma memAir_countP_memory (hp : 2 < p) (hc : (memAir N).ConstraintsHold publics inst)
    (m : Array (ZMod p)) :
    ((memAir N).interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      ((Mem.accesses N inst).map fun x => accessMsg (toBytes x)).count m ∧
    ((memAir N).interactions publics inst).countP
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
def pushes (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (accesses N inst).map fun x => accessMsg (toBytes x)
  else if bus = MEMORY_CONTINUATION_BUS_ID ∧ inst.airval 2 ≠ 1 then
    [(pushEnd.eval ((memAir N).env publics inst) 0).msg]
  else []

/-- What a Mem instance pulls from its counted buses: where its log starts, on the continuation
bus. -/
def pulls (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_CONTINUATION_BUS_ID then
    [(pullStart.eval ((memAir N).env publics inst) 0).msg] else []

end Mem

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- On the memory bus and its continuation bus, a Mem instance whose constraints hold, with rows,
has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what `Mem.pushes` and
`Mem.pulls` say. -/
lemma memAir_ledger (hp : 2 < p) (hN : 0 < N) {bus : ℕ}
    (hbus : bus ∈ [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID])
    (hc : (memAir N).ConstraintsHold publics inst) :
    UnitMultsOn bus ((memAir N).interactions publics inst) ∧
    (pushesOn bus ((memAir N).interactions publics inst)).Perm (Mem.pushes N bus publics inst) ∧
    (pullsOn bus ((memAir N).interactions publics inst)).Perm (Mem.pulls N bus publics inst) := by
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
    have mult_pull : (Mem.pullStart.eval ((memAir N).env publics inst) 0).mult = -1 := by
      simp [BusTerm.eval, BusKind.sign, Mem.pullStart]
    have mult_push : (Mem.pushEnd.eval ((memAir N).env publics inst) 0).mult =
      1 - inst.airval 2 := by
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
def memFormal (N : ℕ) (hN : 0 < N) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h22 : channels (rangeBusId 0 (2 ^ 22 - 1)) = (rangeChannel 0 (2 ^ 22 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID =
      memoryContinuation.toRaw) (hp : 2 < p) :
    FormalAir (ZMod p) channels commitment where
  air := memAir N
  Spec _ inst := MemBounds N inst ∧ MemRegion N inst ∧ MemLastStep N inst
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    memAir_soundness N channels rank h16 h22 h_mem h_cont
  ledger := {
    buses := [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
    pushes := Mem.pushes N
    pulls := Mem.pulls N
    holds _ hbus _ _ hc _ _ := memAir_ledger hp hN hbus hc }

end

end Zisk
