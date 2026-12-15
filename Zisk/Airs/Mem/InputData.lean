import Zisk.Airs.Mem.Mem

/-!
# InputData

ZisK's `InputData`: the read-only region of 64-bit words from `INPUT_ADDR`, `INPUT_WINDOW_SIZE`
bytes long, at word addresses; on the memory bus, as in Mem, an access is at the byte address of its
word, `addr * 8`, and of 8 bytes.

The inputs are free: the prover chooses them, and the verifier never sees them. The region holds
every read of the run there as a list sorted by address: the first read of an address returns any
64-bit value, and every other returns the value before it. So all the reads of an address return
the same value, the input there (`inputDataAir_segment`, `Zisk.ziskSystem_inputs`). Unlike the
RAM's, the steps are not ordered, and no read is ever a write.

The region's first word, at `FREE_INPUT_ADDR`, is the free input: a read of it marked
`is_free_read` returns any 64-bit value, whatever the reads before it returned, such as the results
of free-input calls.

Where it deviates from ZisK:

- No `enable_input_data`: the chain of segments is always opened, so every proof has an InputData
  instance, even a program that reads no input. ZisK's flag is a proof value, which the model does
  not have yet.
- No lanes (`lanes_x_row = 1`, as in ZisK's InputData), and no `continuous_addresses`.
-/

namespace Zisk

open PilLean

open PilLean.Std

open PilLean.Utils

/-! ## Constants -/

/-- `base_address`: the byte address the inputs start at. -/
def INPUT_BASE_ADDRESS : ℕ := INPUT_ADDR

/-- `size_mb`: the size of the inputs' region, in MB. -/
def INPUT_SIZE_MB : ℕ := INPUT_WINDOW_SIZE / (1024 * 1024)

/-- `internal_base_address = base_address / bytes`: the first word address of the inputs. -/
def INPUT_INTERNAL_BASE_ADDR : ℕ := INPUT_BASE_ADDRESS / MEM_BYTES

/-- `internal_end_address = (base_address + mem_size - 1) / bytes`: the last word address of the
inputs. -/
def INPUT_INTERNAL_END_ADDR : ℕ := (INPUT_BASE_ADDRESS + INPUT_SIZE_MB * 1024 * 1024 - 1) / MEM_BYTES

/-- The inputs' region. -/
lemma input_internal_addrs :
    INPUT_INTERNAL_BASE_ADDR = 0x0400_0000 ∧ INPUT_INTERNAL_END_ADDR = 0x13FF_FFFF := by
  decide

/-- The inputs' region lies below the RAM. -/
lemma input_end_lt_base : INPUT_INTERNAL_END_ADDR < INTERNAL_BASE_ADDR := by
  rw [input_internal_addrs.2, internal_addrs.1]; decide

namespace InputData

/-! AIR elements -/
/-- Witness column `addr`: the word address of the read. -/
def addr : Expr := .witness 0 0
/-- Witness column `step`: the memory step of the read. -/
def step : Expr := .witness 1 0
/-- Witness column `addr_changes`: `1` when the read is at a new address, higher than that of the
row before it; `0` when it is at the same address. -/
def addrChanges : Expr := .witness 2 0
/-- Witness column `sel`: `1` on a row whose read reaches the bus. -/
def sel : Expr := .witness 3 0
/-- Witness column `value_word[k]`: the `k`-th 16-bit chunk of the word read. -/
def valueWord (k : ℕ) : Expr := .witness (4 + k) 0
/-- `value[k] = value_word[2k] + 2**16 * value_word[2k + 1]`: the `k`-th limb of the word read. -/
def value (k : ℕ) : Expr := .add (valueWord (2 * k)) (.mul (.const 65536) (valueWord (2 * k + 1)))

/-- Witness column `is_free_read`: `1` on a free read, of the region's first word, which returns any
value. -/
def isFreeRead : Expr := .witness 8 0

/-- Witness column `delta_addr_hi`: the high 16 bits of `delta_addr - 1`, on a row at a new
address. -/
def deltaAddrHi : Expr := .witness 9 0

/-- `'addr`: the previous row's address. -/
def addrPrevRow : Expr := .witness 0 (-1)
/-- `'value[k]` -/
def valuePrevRow (k : ℕ) : Expr :=
  .add (.witness (4 + 2 * k) (-1)) (.mul (.const 65536) (.witness (4 + (2 * k + 1)) (-1)))

/-- `SEGMENT_L1` -/
def L1 : Expr := .fixed 0 0
/-- `SEGMENT_LAST = SEGMENT_L1'` -/
def LN : Expr := .fixed 0 1

/-- Air value `segment_id`: the number of this segment. -/
def segmentId : Expr := .airval 0
/-- Air value `is_first_segment`: `1` on the first segment. -/
def isFirst : Expr := .airval 1
/-- Air value `is_last_segment`: `1` on the last segment. -/
def isLast : Expr := .airval 2
/-- Air value `previous_segment_value[k]`: the `k`-th limb of the value of the last row of the
previous segment. -/
def previousSegmentValue (k : ℕ) : Expr := .airval (3 + k)
/-- Air value `previous_segment_addr`: the address of the last row of the previous segment. -/
def previousSegmentAddr : Expr := .airval 5
/-- Air value `previous_segment_step`: the step of the last row of the previous segment. -/
def previousSegmentStep : Expr := .airval 6
/-- Air value `segment_last_value[k]`: the `k`-th limb of the value of the last row of this
segment. -/
def segmentLastValue (k : ℕ) : Expr := .airval (7 + k)
/-- Air value `segment_last_addr`: the address of the last row of this segment. -/
def segmentLastAddr : Expr := .airval 9
/-- Air value `segment_last_step`: the step of the last row of this segment. -/
def segmentLastStep : Expr := .airval 10
/-- Air value `distance_base[k]`: the `k`-th 16-bit chunk of the distance from the first word of the
inputs to `previous_segment_addr`. -/
def distanceBase (k : ℕ) : Expr := .airval (11 + k)
/-- Air value `distance_end[k]`: the `k`-th 16-bit chunk of the distance from `segment_last_addr` to
the last word of the inputs. -/
def distanceEnd (k : ℕ) : Expr := .airval (13 + k)

/-- `previous_addr = SEGMENT_L1 * (previous_segment_addr - 'addr) + 'addr` -/
def previousAddr : Expr := .add (.mul L1 (.sub previousSegmentAddr addrPrevRow)) addrPrevRow
/-- `previous_value[k] = SEGMENT_L1 * (previous_segment_value[k] - 'value[k]) + 'value[k]` -/
def previousValue (k : ℕ) : Expr :=
  .add (.mul L1 (.sub (previousSegmentValue k) (valuePrevRow k))) (valuePrevRow k)
/-- `delta_addr = addr - previous_addr` -/
def deltaAddr : Expr := .sub addr previousAddr

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)
/-- `is_first_segment * segment_id === 0` -/
def firstIsZero : Expr := .sub (.mul isFirst segmentId) (.const 0)
/-- `(1 - addr_changes) * (addr - previous_addr) === 0` -/
def sameAddr : Expr := .sub (.mul (.sub (.const 1) addrChanges) (.sub addr previousAddr)) (.const 0)
/-- `is_free_read * (internal_base_address - addr) === 0`: a free read is of the region's first
word. -/
def freeAtBase : Expr :=
  .sub (.mul isFreeRead (.sub (.const INPUT_INTERNAL_BASE_ADDR) addr)) (.const 0)
/-- `(1 - addr_changes) * (1 - is_free_read) * (value[k] - previous_value[k]) === 0`: at the same
address, the same value, unless the read is free. -/
def sameValue (k : ℕ) : Expr :=
  .sub (.mul (.mul (.sub (.const 1) addrChanges) (.sub (.const 1) isFreeRead))
    (.sub (value k) (previousValue k))) (.const 0)
/-- `SEGMENT_LAST * (addr - segment_last_addr) === 0` -/
def lastAddrEq : Expr := .sub (.mul LN (.sub addr segmentLastAddr)) (.const 0)
/-- `SEGMENT_LAST * (step - segment_last_step) === 0` -/
def lastStepEq : Expr := .sub (.mul LN (.sub step segmentLastStep)) (.const 0)
/-- `SEGMENT_LAST * (value[k] - segment_last_value[k]) === 0` -/
def lastValueEq (k : ℕ) : Expr := .sub (.mul LN (.sub (value k) (segmentLastValue k))) (.const 0)

/-- `previous_segment_addr - internal_base_address === distance_base[0] + 0x10000 *
distance_base[1]`: the segment starts in the inputs. -/
def regionBase : Expr :=
  .sub (.sub previousSegmentAddr (.const INPUT_INTERNAL_BASE_ADDR))
    (.add (distanceBase 0) (.mul (.const 65536) (distanceBase 1)))
/-- `internal_end_address - segment_last_addr === distance_end[0] + 0x10000 * distance_end[1]`:
the segment ends in the inputs. -/
def regionEnd : Expr :=
  .sub (.sub (.const INPUT_INTERNAL_END_ADDR) segmentLastAddr)
    (.add (distanceEnd 0) (.mul (.const 65536) (distanceEnd 1)))

/-- `range_check(delta_addr - 1 - 2**16 * delta_addr_hi, 0, 2**16 - 1, sel: addr_changes)`: the low
16 bits of the distance of a new address. -/
def rangeDeltaLo : BusTerm :=
  rangeCheck (.sub (.sub deltaAddr (.const 1)) (.mul (.const 65536) deltaAddrHi)) 0 (2 ^ 16 - 1)
    addrChanges

/-- `range_check(delta_addr_hi, 0, 2**16 - 1, sel: addr_changes)`: its high 16 bits. With the low
ones, a new address is higher, by at most `2³²`. -/
def rangeDeltaHi : BusTerm := rangeCheck deltaAddrHi 0 (2 ^ 16 - 1) addrChanges

/-- `permutation_proves(MEMORY_ID, [MEMORY_LOAD_OP, addr * 8, step, 8, ...value], sel: sel)`: on the
bus, the address is a byte address, and the read is of the 8 bytes of a word. -/
def proveRead : BusTerm :=
  permutationProves MEMORY_BUS_ID
    [.const MEMORY_LOAD_OP, .mul addr (.const 8), step, .const 8, value 0, value 1] sel

/-- `direct_update_assumes(MEMORY_CONTINUATION_ID, [base_address, segment_id, is_first_segment,
previous_segment_addr, previous_segment_step, ...previous_segment_value])` -/
def pullStart : BusTerm :=
  directUpdateAssumes MEMORY_CONTINUATION_BUS_ID
    [.const INPUT_BASE_ADDRESS, segmentId, isFirst, previousSegmentAddr, previousSegmentStep,
      previousSegmentValue 0, previousSegmentValue 1]

/-- `direct_update_proves(MEMORY_CONTINUATION_ID, [base_address, segment_id + 1, 0,
segment_last_addr, segment_last_step, ...segment_last_value], sel: 1 - is_last_segment)` -/
def pushEnd : BusTerm :=
  directUpdateProves MEMORY_CONTINUATION_BUS_ID
    [.const INPUT_BASE_ADDRESS, .add segmentId (.const 1), .const 0, segmentLastAddr,
      segmentLastStep, segmentLastValue 0, segmentLastValue 1]
    (.sub (.const 1) isLast)

/-- `direct_global_update_proves(MEMORY_CONTINUATION_ID, [base_address, 0, 1,
internal_base_address, 0, 0, 0])`: the reads start at the inputs' first word, whose value is 0, in
segment 0, the first; a global term of the system. -/
def inputStart : BusTerm :=
  { kind := .proves, busId := MEMORY_CONTINUATION_BUS_ID,
    msg := [.const INPUT_BASE_ADDRESS, .const 0, .const 1, .const INPUT_INTERNAL_BASE_ADDR,
      .const 0, .const 0, .const 0] }

end InputData

open InputData in
/-- InputData on `N` rows, as data: its 10 witness columns, its fixed column `SEGMENT_L1`, its 15 air
values, its constraints and its bus terms, transcribed from the PIL in `pil/input_data.pil`. -/
def inputDataAir (N : ℕ) : Air where
  name := "InputData"
  N := N
  witness := ["addr", "step", "addr_changes", "sel", "value_word[0]", "value_word[1]",
    "value_word[2]", "value_word[3]", "is_free_read", "delta_addr_hi"]
  fixed := [firstRow]
  airvals := ["segment_id", "is_first_segment", "is_last_segment", "previous_segment_value[0]",
    "previous_segment_value[1]", "previous_segment_addr", "previous_segment_step",
    "segment_last_value[0]", "segment_last_value[1]", "segment_last_addr", "segment_last_step",
    "distance_base[0]", "distance_base[1]", "distance_end[0]", "distance_end[1]"]
  constraints := [boolean isFirst, boolean isLast, firstIsZero, boolean addrChanges, boolean sel,
    boolean isFreeRead, freeAtBase,
    lastValueEq 0, lastValueEq 1, lastAddrEq, lastStepEq,
    sameAddr, sameValue 0, sameValue 1,
    regionBase, regionEnd]
  busTerms := [pullStart, pushEnd,
    rangeCheck (valueWord 0) 0 (2 ^ 16 - 1), rangeCheck (valueWord 1) 0 (2 ^ 16 - 1),
    rangeCheck (valueWord 2) 0 (2 ^ 16 - 1), rangeCheck (valueWord 3) 0 (2 ^ 16 - 1),
    rangeDeltaLo, rangeDeltaHi, proveRead,
    rangeCheck (distanceBase 0) 0 (2 ^ 16 - 1), rangeCheck (distanceBase 1) 0 (2 ^ 16 - 1),
    rangeCheck (distanceEnd 0) 0 (2 ^ 16 - 1), rangeCheck (distanceEnd 1) 0 (2 ^ 16 - 1)]

/-! ## Soundness -/

variable {p : ℕ}

/-- What the range checks of an InputData instance give: every chunk of a value is 16-bit, and a
new address is above the address before it, the segment's on the first row, by at most `2³²`. -/
def InputBounds (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  (∀ i < N, ∀ k < 4, (inst.witness (4 + k) i).val < 2 ^ 16) ∧
  ∀ i < N, inst.witness 2 i = 1 → ∃ d : ℕ, d < 2 ^ 32 ∧
    inst.witness 0 i = (if i = 0 then inst.airval 5 else inst.witness 0 (i - 1)) + d + 1

/-- What the region checks of an InputData instance with rows give. -/
def InputRegion (N : ℕ) (inst : Instance (ZMod p)) : Prop :=
  0 < N → ∃ b e : ℕ, b < 2 ^ 32 ∧ e < 2 ^ 32 ∧
    inst.airval 5 = ((INPUT_INTERNAL_BASE_ADDR + b : ℕ) : ZMod p) ∧
    (INPUT_INTERNAL_END_ADDR : ZMod p) - inst.airval 9 = (e : ZMod p)

namespace InputData

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- The first fixed column of InputData is `SEGMENT_L1`, `1` on the first row only. -/
lemma hL1 : (inputDataAir N).fixed[0]? = some firstRow := rfl

/-- On row `i`, the address before is the previous row's, or the segment's on the first row. -/
lemma eval_previousAddr {i : ℕ} (hi : i < N) :
    previousAddr.eval ((inputDataAir N).env publics inst) i =
      if i = 0 then inst.airval 5 else inst.witness 0 (i - 1) := by
  have hi' : i < (inputDataAir N).N := hi
  split_ifs with h0
  · subst h0
    simp [previousAddr, L1, previousSegmentAddr, eval_firstRow hL1 hi']
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [previousAddr, L1, addrPrevRow, eval_firstRow hL1 hi', Air.eval_witness_prev _ _ hi']

/-- On row `i`, the value before is the previous row's, or the segment's on the first row. -/
lemma eval_previousValue {i : ℕ} (hi : i < N) (k : ℕ) :
    (previousValue k).eval ((inputDataAir N).env publics inst) i =
      if i = 0 then inst.airval (3 + k)
      else inst.witness (4 + 2 * k) (i - 1) + 65536 * inst.witness (4 + (2 * k + 1)) (i - 1) := by
  have hi' : i < (inputDataAir N).N := hi
  split_ifs with h0
  · subst h0
    simp [previousValue, L1, previousSegmentValue, eval_firstRow hL1 hi']
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [previousValue, L1, valuePrevRow, eval_firstRow hL1 hi', Air.eval_witness_prev _ _ hi']

/-- A boolean column, on a row where the constraints hold, is `0` or `1`. -/
lemma eval_bool [Fact p.Prime] (hc : (inputDataAir N).ConstraintsHold publics inst) {x : Expr}
    (hx : boolean x ∈ (inputDataAir N).constraints) {i : ℕ} (hi : i < N) :
    x.eval ((inputDataAir N).env publics inst) i = 0 ∨
      x.eval ((inputDataAir N).env publics inst) i = 1 := by
  have e := hc _ hx i hi
  simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_zero, sub_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

end InputData

open InputData in
/-- InputData is sound in every system that gives its range buses their meanings, and its memory
and continuation buses no predicate: its pushes there carry no requirement, and its spec is the
bounds its range checks give. -/
theorem inputDataAir_soundness [Fact p.Prime] (N : ℕ) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p))
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID = memoryContinuation.toRaw) :
    (inputDataAir N).Soundness channels rank
      (fun _ inst => InputBounds N inst ∧ InputRegion N inst) := by
  apply Air.soundness_of_rows
  · intro _ inst hc i hi x hx _
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [inputDataAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rangeCheck_requirements h16 _ _ _
      | exact BusTerm.counted_requirements h_mem
      | exact rangeCheck_requirements_sel h16 _ _ _ _
          (eval_bool hc (x := addrChanges) (by simp [inputDataAir]) hi)
      | simp [pullStart, pushEnd] at hs
  · intro _ inst _ x hx _
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [inputDataAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact BusTerm.counted_requirements h_cont
      | simp [proveRead, rangeDeltaLo, rangeDeltaHi] at hs
  · intro publics inst hc hg
    have range (t : BusTerm) (ht : t ∈ (inputDataAir N).rowTerms) {i : ℕ}
        (hi : i < (inputDataAir N).N) :=
      Air.guarantees_of_rowTerm hg ht hi trivial
    refine ⟨⟨fun i hi k hk => ?_, fun i hi h1 => ?_⟩, fun hN => ?_⟩
    · -- the four chunks of the value
      have hi' : i < (inputDataAir N).N := hi
      have chunk (k : ℕ) (ht : rangeCheck (valueWord k) 0 (2 ^ 16 - 1) ∈ (inputDataAir N).rowTerms) :=
        rangeCheck_guarantees h16 (range _ ht hi')
      have c0 := chunk 0 (by simp [Air.rowTerms, inputDataAir])
      have c1 := chunk 1 (by simp [Air.rowTerms, inputDataAir])
      have c2 := chunk 2 (by simp [Air.rowTerms, inputDataAir])
      have c3 := chunk 3 (by simp [Air.rowTerms, inputDataAir])
      simp only [valueWord, Air.eval_witness_cur _ _ hi'] at c0 c1 c2 c3
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
    · -- a new address: the range checks of the two 16-bit halves of its distance from the one before
      have hi' : i < (inputDataAir N).N := hi
      have hs : addrChanges.eval ((inputDataAir N).env publics inst) i = 1 := by
        simpa [addrChanges, Air.eval_witness_cur _ _ hi'] using h1
      have lo := rangeCheck_guarantees_sel h16
        (e := .sub (.sub deltaAddr (.const 1)) (.mul (.const 65536) deltaAddrHi)) hs
        (range rangeDeltaLo (by simp [Air.rowTerms, inputDataAir, rangeDeltaLo]) hi')
      have hi16 := rangeCheck_guarantees_sel h16 (e := deltaAddrHi) hs
        (range rangeDeltaHi (by simp [Air.rowTerms, inputDataAir, rangeDeltaHi]) hi')
      simp only [deltaAddr, deltaAddrHi, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
        Int.cast_one, addr, Air.eval_witness_cur _ _ hi', eval_previousAddr hi] at lo hi16
      set l := inst.witness 0 i - (if i = 0 then inst.airval 5 else inst.witness 0 (i - 1)) - 1 -
        ((65536 : ℤ) : ZMod p) * inst.witness 9 i with hl
      refine ⟨l.val + 65536 * (inst.witness 9 i).val, by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hl]
      push_cast
      ring
    · -- the four 16-bit chunks of the distances, on the first row
      have h0 : 0 < (inputDataAir N).N := hN
      have chunk (e : Expr) (ht : rangeCheck e 0 (2 ^ 16 - 1) ∈ (inputDataAir N).rowTerms) :=
        rangeCheck_guarantees h16 (range _ ht h0)
      have b0 := chunk (distanceBase 0) (by simp [Air.rowTerms, inputDataAir])
      have b1 := chunk (distanceBase 1) (by simp [Air.rowTerms, inputDataAir])
      have e0 := chunk (distanceEnd 0) (by simp [Air.rowTerms, inputDataAir])
      have e1 := chunk (distanceEnd 1) (by simp [Air.rowTerms, inputDataAir])
      simp only [distanceBase, distanceEnd, Expr.eval_airval, Air.env_airval, Nat.reduceAdd]
        at b0 b1 e0 e1
      have rb := hc regionBase (by simp [inputDataAir]) 0 h0
      have re := hc regionEnd (by simp [inputDataAir]) 0 h0
      simp only [regionBase, regionEnd, previousSegmentAddr, segmentLastAddr, distanceBase,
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

/-! ## A Segment of the Inputs

What one InputData instance establishes, given where the reads stand when its segment starts: each
row either repeats the row before it, address and value, or is at a higher address
(`inputDataAir_segment`). Rows not selected count too: they are reads that do not reach the bus,
but the next row still follows on from them.
-/

namespace InputData

/-- The address on row `i`. -/
def addrVal (inst : Instance (ZMod p)) (i : ℕ) : ℕ := (inst.witness 0 i).val

/-- The value on row `i`, in its two limbs. -/
def valueOf (inst : Instance (ZMod p)) (i : ℕ) : ZMod p × ZMod p :=
  (inst.witness 4 i + 65536 * inst.witness 5 i, inst.witness 6 i + 65536 * inst.witness 7 i)

/-- The address and value on row `i`. -/
def entry (inst : Instance (ZMod p)) (i : ℕ) : ℕ × (ZMod p × ZMod p) :=
  (addrVal inst i, valueOf inst i)

/-- The addresses and values of the first `N` rows of an instance, in order. -/
def entries (N : ℕ) (inst : Instance (ZMod p)) : List (ℕ × (ZMod p × ZMod p)) :=
  (List.range N).map (entry inst)

/-- Where the reads stand when the segment starts: `previous_segment_addr` and
`previous_segment_value`. -/
def start (inst : Instance (ZMod p)) : ℕ × (ZMod p × ZMod p) :=
  ((inst.airval 5).val, (inst.airval 3, inst.airval 4))

/-- Where the reads stand before row `i`: the row before it, or the start of the segment. -/
def before (inst : Instance (ZMod p)) (i : ℕ) : ℕ × (ZMod p × ZMod p) :=
  if i = 0 then start inst else entry inst (i - 1)

/-- `y` may come right after `x` among the inputs: at a higher address, at the same address with
the same value, or at the region's first word, a free read. -/
def Next (x y : ℕ × (ZMod p × ZMod p)) : Prop :=
  x.1 < y.1 ∨ x = y ∨ (x.1 = y.1 ∧ y.1 = INPUT_INTERNAL_BASE_ADDR)

/-- The read on row `i`: of its value, at its address and step. -/
def access (inst : Instance (ZMod p)) (i : ℕ) : MemAccess (ZMod p × ZMod p) :=
  ⟨false, addrVal inst i, (inst.witness 1 i).val, valueOf inst i⟩

/-- The reads of an instance that reach the bus: its selected rows, in order. -/
def accesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  ((List.range N).filter fun i => inst.witness 3 i = 1).map (access inst)

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- What the value reads on row `i`. -/
lemma eval_value {i : ℕ} (hi : i < N) :
    (value 0).eval ((inputDataAir N).env publics inst) i = (valueOf inst i).1 ∧
      (value 1).eval ((inputDataAir N).env publics inst) i = (valueOf inst i).2 := by
  have hi' : i < (inputDataAir N).N := hi
  constructor <;> simp [value, valueWord, valueOf, Air.eval_witness_cur _ _ hi']

variable [Fact p.Prime]

/-- On row `i`, the address and value before are where the reads stand before it. -/
lemma eval_before {i : ℕ} (hi : i < N) :
    previousAddr.eval ((inputDataAir N).env publics inst) i = (((before inst i).1 : ℕ) : ZMod p) ∧
      (previousValue 0).eval ((inputDataAir N).env publics inst) i = (before inst i).2.1 ∧
      (previousValue 1).eval ((inputDataAir N).env publics inst) i = (before inst i).2.2 := by
  rw [eval_previousAddr hi, eval_previousValue hi, eval_previousValue hi]
  unfold before
  split_ifs <;> simp [start, entry, addrVal, valueOf]

/-- **One row.** A row follows on from where the reads stand before it, at most `2³²` higher. -/
lemma row_next (hc : (inputDataAir N).ConstraintsHold publics inst) (hb : InputBounds N inst)
    {i : ℕ} (hi : i < N) (hp : (before inst i).1 + 2 ^ 32 < p) (hp34 : 2 ^ 34 < p) :
    Next (before inst i) (entry inst i) ∧ (entry inst i).1 ≤ (before inst i).1 + 2 ^ 32 := by
  have hi' : i < (inputDataAir N).N := hi
  obtain ⟨eA, eV0, eV1⟩ := eval_before (publics := publics) (inst := inst) hi
  obtain ⟨ev0, ev1⟩ := eval_value (publics := publics) (inst := inst) hi
  have hac := eval_bool hc (x := addrChanges) (by simp [inputDataAir]) hi
  simp only [addrChanges, Air.eval_witness_cur _ _ hi'] at hac
  rcases hac with h0 | h1
  · -- the same address: the same value, unless the read is free
    have same := hc sameAddr (by simp [inputDataAir]) i hi
    simp only [sameAddr, addr, addrChanges, Expr.eval_sub', Expr.eval_mul',
      Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero, one_mul, h0,
      Air.eval_witness_cur _ _ hi', eA, sub_eq_zero] at same
    have ea : (entry inst i).1 = (before inst i).1 := by
      simp only [entry, addrVal, same]
      exact ZMod.val_natCast_of_lt (by omega)
    have hfr := eval_bool hc (x := isFreeRead) (by simp [inputDataAir]) hi
    simp only [isFreeRead, Air.eval_witness_cur _ _ hi'] at hfr
    rcases hfr with f0 | f1
    · have v0 := hc (sameValue 0) (by simp [inputDataAir]) i hi
      have v1 := hc (sameValue 1) (by simp [inputDataAir]) i hi
      simp only [sameValue, addrChanges, isFreeRead, Expr.eval_sub', Expr.eval_mul',
        Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero, one_mul, h0, f0,
        Air.eval_witness_cur _ _ hi', eV0, eV1, ev0, ev1, sub_eq_zero] at v0 v1
      have e : entry inst i = before inst i := Prod.ext ea (Prod.ext v0 v1)
      exact ⟨.inr (.inl e.symm), by rw [e]; omega⟩
    · -- a free read: of the region's first word
      have fb := hc freeAtBase (by simp [inputDataAir]) i hi
      simp only [freeAtBase, isFreeRead, addr, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
        Int.cast_natCast, Int.cast_zero, sub_zero, one_mul, f1, Air.eval_witness_cur _ _ hi',
        sub_eq_zero] at fb
      have hb : (entry inst i).1 = INPUT_INTERNAL_BASE_ADDR := by
        simp only [entry, addrVal, ← fb]
        exact ZMod.val_natCast_of_lt (by rw [input_internal_addrs.1]; omega)
      exact ⟨.inr (.inr ⟨ea.symm, hb⟩), by omega⟩
  · -- a new address, higher by at most `2³²`
    obtain ⟨d, hd, e⟩ := hb.2 i hi h1
    have eA' := eval_previousAddr (publics := publics) (inst := inst) hi
    rw [← eA', eA] at e
    have hv : addrVal inst i = (before inst i).1 + d + 1 := by
      simp only [addrVal, e]
      rw [show (((before inst i).1 : ℕ) : ZMod p) + (d : ZMod p) + 1 =
        (((before inst i).1 + d + 1 : ℕ) : ZMod p) by push_cast; ring]
      exact ZMod.val_natCast_of_lt (by omega)
    exact ⟨.inl (by simp only [entry]; omega), by simp only [entry]; omega⟩

omit [Fact p.Prime] in
/-- The rows of an instance up to `j + 1`: those up to `j`, then row `j`. -/
lemma entries_succ (j : ℕ) : entries (j + 1) inst = entries j inst ++ [entry inst j] := by
  simp [entries, List.range_succ]

/-- **A segment of the inputs.** In an InputData instance with fewer than `(p - 2³⁴) / 2³²` rows,
its rows, after where the reads stand at its start, each follow on from the one before; the last
is the one it hands on; and every row's address is a word of the inputs. -/
theorem _root_.Zisk.inputDataAir_segment (hpN : N * 2 ^ 32 + 2 ^ 34 < p) (hN : 0 < N)
    (hc : (inputDataAir N).ConstraintsHold publics inst) (hb : InputBounds N inst)
    (hr : InputRegion N inst) :
    (start inst :: entries N inst).IsChain Next ∧
      (entries N inst).getLast? = some ((inst.airval 9).val, (inst.airval 7, inst.airval 8)) ∧
      INPUT_INTERNAL_BASE_ADDR ≤ (start inst).1 ∧
      ∀ i < N, INPUT_INTERNAL_BASE_ADDR ≤ addrVal inst i ∧ addrVal inst i ≤ INPUT_INTERNAL_END_ADDR := by
  obtain ⟨B, E, hB, hE, eB, eE⟩ := hr hN
  have hbase := input_internal_addrs
  have hBp : INPUT_INTERNAL_BASE_ADDR + B < p := by omega
  have ha0 : (start inst).1 = INPUT_INTERNAL_BASE_ADDR + B := by
    simp only [start]; rw [eB, ZMod.val_natCast_of_lt hBp]
  -- row by row, from the start of the segment
  have key : ∀ j ≤ N, (start inst :: entries j inst).IsChain Next ∧
      (start inst :: entries j inst).getLast? = some (before inst j) ∧
      (start inst).1 ≤ (before inst j).1 ∧ (before inst j).1 ≤ (start inst).1 + j * 2 ^ 32 ∧
      ∀ i < j, (start inst).1 ≤ (entry inst i).1 ∧ (entry inst i).1 ≤ (before inst j).1 := by
    intro j
    induction j with
    | zero => intro _; simp [entries, before]
    | succ j ih =>
      intro hj
      obtain ⟨hch, hlast, hlo, hhi, hall⟩ := ih (by omega)
      have hbj : before inst (j + 1) = entry inst j := by simp [before]
      obtain ⟨hnext, hup⟩ := row_next hc hb (show j < N by omega) (by nlinarith) (by omega)
      have hle : (before inst j).1 ≤ (entry inst j).1 := by
        rcases hnext with h | h | ⟨h, -⟩
        · exact h.le
        · rw [h]
        · rw [h]
      rw [entries_succ, ← List.cons_append, hbj]
      refine ⟨List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩,
        by simp [List.getLast?_cons], by omega, by nlinarith, fun i hi => ?_⟩
      · rw [hlast, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]; exact hnext
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · obtain ⟨h1, h2⟩ := hall i hi; exact ⟨h1, by omega⟩
        · exact ⟨by omega, le_rfl⟩
  obtain ⟨hch, -, hlo, hhi, hall⟩ := key N le_rfl
  -- the last row is the one the segment hands on
  have hl : N - 1 < (inputDataAir N).N := by simp [inputDataAir]; omega
  have hLN : LN.eval ((inputDataAir N).env publics inst) (N - 1) = 1 := by
    rw [LN, eval_firstRow_next hL1 hl]
    simp [inputDataAir]
  have la := hc lastAddrEq (by simp [inputDataAir]) (N - 1) hl
  have lv0 := hc (lastValueEq 0) (by simp [inputDataAir]) (N - 1) hl
  have lv1 := hc (lastValueEq 1) (by simp [inputDataAir]) (N - 1) hl
  obtain ⟨ev0, ev1⟩ := eval_value (publics := publics) (inst := inst) (show N - 1 < N by omega)
  simp only [lastAddrEq, lastValueEq, segmentLastAddr, segmentLastValue, addr, hLN, ev0, ev1,
    Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval,
    Int.cast_zero, sub_zero, one_mul, sub_eq_zero, Nat.reduceAdd,
    Air.eval_witness_cur _ _ hl] at la lv0 lv1
  have hlast : entry inst (N - 1) = ((inst.airval 9).val, (inst.airval 7, inst.airval 8)) := by
    refine Prod.ext (by simp [entry, addrVal, la]) (Prod.ext ?_ ?_)
    · simpa [entry] using lv0
    · simpa [entry] using lv1
  have hbN : before inst N = entry inst (N - 1) := by simp [before]; omega
  -- the last row is at most the last word of the inputs
  have hend : (before inst N).1 ≤ INPUT_INTERNAL_END_ADDR := by
    rw [hbN, hlast]
    have hv : (inst.airval 9).val + E < p := by
      have := hhi; rw [hbN, hlast] at this; nlinarith
    have : (INPUT_INTERNAL_END_ADDR : ZMod p) = (((inst.airval 9).val + E : ℕ) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ← eE]; ring
    have := natCast_inj (p := p) (by omega) hv this
    simp only at this ⊢
    omega
  refine ⟨hch, ?_, by omega, fun i hi => ?_⟩
  · rw [← hlast, entries]
    rw [List.getLast?_eq_some_getLast (by simp; omega)]
    simp only [List.getLast_map, List.getLast_range]
  · obtain ⟨h1, h2⟩ := hall i hi
    exact ⟨by simp only [entry] at h1; omega, by simp only [entry] at h2; omega⟩

end InputData

/-! ## What InputData Counts

The memory bus and the memory continuation bus carry no predicate: the system counts their
messages (`FormalSystem.matched`). On the memory bus, an InputData instance pushes its reads, one
per selected row. On the continuation bus, it pulls where its segment starts and, unless it is the
last segment, pushes where it ends; its messages there start with the inputs' `base_address`, so
they never meet the RAM's.
-/

section
variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}

/-- The row terms of InputData. -/
lemma inputDataAir_rowTerms :
    (inputDataAir N).rowTerms = [rangeCheck (InputData.valueWord 0) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.valueWord 1) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.valueWord 2) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.valueWord 3) 0 (2 ^ 16 - 1), InputData.rangeDeltaLo,
      InputData.rangeDeltaHi, InputData.proveRead, rangeCheck (InputData.distanceBase 0) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.distanceBase 1) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.distanceEnd 0) 0 (2 ^ 16 - 1),
      rangeCheck (InputData.distanceEnd 1) 0 (2 ^ 16 - 1)] := by
  simp [Air.rowTerms, inputDataAir, InputData.proveRead, InputData.pullStart, InputData.pushEnd,
    InputData.rangeDeltaLo, InputData.rangeDeltaHi]

/-- InputData's interactions once per instance are its start pull and its end push. -/
lemma inputDataAir_instanceTerms :
    (inputDataAir N).instanceTerms = [InputData.pullStart, InputData.pushEnd] := by
  simp [Air.instanceTerms, inputDataAir, InputData.proveRead, InputData.pullStart,
    InputData.pushEnd, InputData.rangeDeltaLo, InputData.rangeDeltaHi]

/-- Every interaction of InputData on the memory bus is the read of a row. -/
lemma inputDataAir_mem_memory (hx : x ∈ (inputDataAir N).interactions publics inst)
    (h_bus : x.busId = MEMORY_BUS_ID) :
    ∃ i < N, x = InputData.proveRead.eval ((inputDataAir N).env publics inst) i := by
  rw [Air.interactions, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, inputDataAir_rowTerms,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨i, hi, ?_⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd h_bus (rangeBusId_ne_of_lt (busId := MEMORY_BUS_ID) (by decide) _ _)
  · simp only [Air.instanceInteractions, inputDataAir_instanceTerms, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      simp [BusTerm.eval, InputData.pullStart, InputData.pushEnd, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID] at h_bus

/-- Every interaction of InputData on the continuation bus is its start pull or its end push. -/
lemma inputDataAir_mem_continuation (hx : x ∈ (inputDataAir N).interactions publics inst)
    (h_bus : x.busId = MEMORY_CONTINUATION_BUS_ID) :
    x = InputData.pullStart.eval ((inputDataAir N).env publics inst) 0 ∨
      x = InputData.pushEnd.eval ((inputDataAir N).env publics inst) 0 := by
  rw [Air.interactions, List.mem_append] at hx
  rcases hx with hx | hx
  · exfalso
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, inputDataAir_rowTerms,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨i, -, hx⟩ := hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
      | simp [BusTerm.eval, InputData.proveRead, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at h_bus
  · simp only [Air.instanceInteractions, inputDataAir_instanceTerms, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx

/-- On a row, InputData pushes nothing to the continuation bus. -/
lemma inputDataAir_countP_rows_continuation (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_BUS_ID) :
    ((List.range (inputDataAir N).N).flatMap
      ((inputDataAir N).rowInteractions publics inst)).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have hbus := hq x hqx
  simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, inputDataAir_rowTerms,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨_, _, hx⟩ := hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    | simp [BusTerm.eval, InputData.proveRead, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at hbus

variable [Fact p.Prime]

/-- On one row, InputData pushes its read, if it is selected, to the memory bus, and pulls nothing
there. -/
lemma inputDataAir_countP_row_memory (hp : 2 < p) (hc : (inputDataAir N).ConstraintsHold publics inst)
    {i : ℕ} (hi : i < N) (m : Array (ZMod p)) :
    ((inputDataAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      (if inst.witness 3 i = 1 ∧ accessMsg (toBytes (InputData.access inst i)) = m then 1 else 0) ∧
    ((inputDataAir N).rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  have hi' : i < (inputDataAir N).N := hi
  have one_ne := one_ne_neg_one (p := p) hp
  have bS := InputData.eval_bool hc (x := InputData.sel) (by simp [inputDataAir]) hi
  simp only [InputData.sel, Air.eval_witness_cur _ _ hi'] at bS
  obtain ⟨ev0, ev1⟩ := InputData.eval_value (publics := publics) (inst := inst) hi
  have eP : InputData.proveRead.eval ((inputDataAir N).env publics inst) i =
      ⟨MEMORY_BUS_ID, inst.witness 3 i, accessMsg (toBytes (InputData.access inst i))⟩ := by
    simp only [BusTerm.eval, InputData.proveRead, permutationProves, BusKind.sign, List.map_cons,
      List.map_nil, ev0, ev1]
    simp [accessMsg, toBytes, InputData.access, InputData.addrVal, InputData.addr,
      InputData.step, InputData.sel, Air.eval_witness_cur _ _ hi', mul_comm]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rw [Air.rowInteractions, inputDataAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eP]
  rcases bS with hs | hs <;>
    simp [List.countP_cons, BusTerm.eval, InputData.rangeDeltaLo, InputData.rangeDeltaHi, hr, hs, one_ne, MEMORY_BUS_ID]

/-- An instance of InputData pushes its reads to the memory bus, and pulls nothing there. -/
lemma inputDataAir_countP_memory (hp : 2 < p) (hc : (inputDataAir N).ConstraintsHold publics inst)
    (m : Array (ZMod p)) :
    ((inputDataAir N).interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = 1) =
      ((InputData.accesses N inst).map fun x => accessMsg (toBytes x)).count m ∧
    ((inputDataAir N).interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  have hinst (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MEMORY_BUS_ID) :
      ((inputDataAir N).instanceInteractions publics inst).countP q = 0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have := hq x hqx
    simp only [Air.instanceInteractions, inputDataAir_instanceTerms, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      simp [BusTerm.eval, InputData.pullStart, InputData.pushEnd, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID] at this
  rw [Air.interactions, List.countP_append, List.countP_append, hinst _ (by simp_all),
    hinst _ (by simp_all), List.countP_flatMap, List.countP_flatMap]
  constructor
  · rw [InputData.accesses, List.map_map, List.count_eq_countP, List.countP_map,
      List.countP_filter, ← sum_map_ite_eq_countP]
    simp only [add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [Function.comp_apply, (inputDataAir_countP_row_memory hp hc (List.mem_range.1 hi) m).1]
    simp [and_comm]
  · simp only [add_zero]
    apply List.sum_eq_zero
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact (inputDataAir_countP_row_memory hp hc (List.mem_range.1 hi) m).2

end

section
variable [Fact p.Prime]

namespace InputData

/-- What an InputData instance pushes on its counted buses: its reads on the memory bus, and where
its reads end on the continuation bus, unless it is the last segment. -/
def pushes (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (accesses N inst).map fun x => accessMsg (toBytes x)
  else if bus = MEMORY_CONTINUATION_BUS_ID ∧ inst.airval 2 ≠ 1 then
    [(pushEnd.eval ((inputDataAir N).env publics inst) 0).msg]
  else []

/-- What an InputData instance pulls from its counted buses: where its reads start, on the
continuation bus. -/
def pulls (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if bus = MEMORY_CONTINUATION_BUS_ID then
    [(pullStart.eval ((inputDataAir N).env publics inst) 0).msg] else []

end InputData

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- On the memory bus and the continuation bus, an InputData instance whose constraints hold, with
rows, has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what
`InputData.pushes` and `InputData.pulls` say. -/
lemma inputDataAir_ledger (hp : 2 < p) (hN : 0 < N) {bus : ℕ}
    (hbus : bus ∈ [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID])
    (hc : (inputDataAir N).ConstraintsHold publics inst) :
    UnitMultsOn bus ((inputDataAir N).interactions publics inst) ∧
    (pushesOn bus ((inputDataAir N).interactions publics inst)).Perm
      (InputData.pushes N bus publics inst) ∧
    (pullsOn bus ((inputDataAir N).interactions publics inst)).Perm
      (InputData.pulls N bus publics inst) := by
  have one_ne := one_ne_neg_one (p := p) hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  rcases hbus with rfl | rfl
  · -- the memory bus: the reads of the selected rows, pushed
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      obtain ⟨i, hi, rfl⟩ := inputDataAir_mem_memory hx hxb
      have hi' : i < (inputDataAir N).N := hi
      have bS := InputData.eval_bool hc (x := InputData.sel) (by simp [inputDataAir]) hi
      simp only [InputData.sel, Air.eval_witness_cur _ _ hi'] at bS
      simp only [BusTerm.eval, InputData.proveRead, Std.permutationProves, BusKind.sign,
        Int.cast_one, one_mul, InputData.sel, Air.eval_witness_cur _ _ hi']
      rcases bS with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, (inputDataAir_countP_memory hp hc m).1]
      simp [InputData.pushes]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, (inputDataAir_countP_memory hp hc m).2]
      simp [InputData.pulls, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
  · -- the continuation bus: the start pull, and the end push unless the segment is the last
    have hlast : inst.airval 2 = 0 ∨ inst.airval 2 = 1 := by
      simpa [InputData.isLast] using
        InputData.eval_bool hc (x := InputData.isLast) (by simp [inputDataAir]) hN
    have mult_pull : (InputData.pullStart.eval ((inputDataAir N).env publics inst) 0).mult = -1 := by
      simp [BusTerm.eval, BusKind.sign, InputData.pullStart]
    have mult_push : (InputData.pushEnd.eval ((inputDataAir N).env publics inst) 0).mult =
        1 - inst.airval 2 := by
      simp [BusTerm.eval, BusKind.sign, InputData.pushEnd, InputData.isLast]
    have b3 : InputData.pullStart.busId = MEMORY_CONTINUATION_BUS_ID := rfl
    have b4 : InputData.pushEnd.busId = MEMORY_CONTINUATION_BUS_ID := rfl
    have hcount (q : Interaction (ZMod p) → Bool)
        (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_BUS_ID) :
        ((inputDataAir N).interactions publics inst).countP q =
          (if q (InputData.pullStart.eval ((inputDataAir N).env publics inst) 0) then 1 else 0) +
            (if q (InputData.pushEnd.eval ((inputDataAir N).env publics inst) 0) then 1 else 0) := by
      rw [Air.interactions, List.countP_append, inputDataAir_countP_rows_continuation q hq,
        Air.instanceInteractions, inputDataAir_instanceTerms]
      simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hxb
      rcases inputDataAir_mem_continuation hx hxb with rfl | rfl
      · exact .inr (.inr mult_pull)
      · rw [mult_push]
        rcases hlast with h | h <;> simp [h]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pushesOn, hcount _ fun x h => by simp_all]
      rcases hlast with h | h <;>
        simp [InputData.pushes, b3, b4, mult_pull, mult_push, h, one_ne.symm, List.count_singleton,
          MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
    · rw [List.perm_iff_count]
      intro m
      rw [count_pullsOn, hcount _ fun x h => by simp_all]
      rcases hlast with h | h <;>
        simp [InputData.pulls, b3, b4, mult_pull, mult_push, h, one_ne, List.count_singleton]

/-- InputData as a formal AIR, with `N > 0` rows: it relies on the range buses only, adds no
requirement that needs a guarantee, and counts the memory bus and the continuation bus. -/
def inputDataFormal (N : ℕ) (hN : 0 < N) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels MEMORY_CONTINUATION_BUS_ID = memoryContinuation.toRaw) (hp : 2 < p) :
    FormalAir (ZMod p) channels commitment where
  air := inputDataAir N
  Spec _ inst := InputBounds N inst ∧ InputRegion N inst
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    inputDataAir_soundness N channels rank h16 h_mem h_cont
  ledger := {
    buses := [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]
    pushes := InputData.pushes N
    pulls := InputData.pulls N
    holds _ hbus _ _ hc _ _ := inputDataAir_ledger hp hN hbus hc }

end

end Zisk
