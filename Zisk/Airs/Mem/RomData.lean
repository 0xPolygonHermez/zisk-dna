import Zisk.Airs.Mem.Mem

/-!
# RomData

ZisK's `RomData`: the program's read-only
data, words of the ROM's region at word addresses; on the memory bus, an access is at the byte
address of its word, `addr * 8`, and of 8 bytes.

The values are not RomData's to choose: the first access of each group of rows at one address is
an initialization (`MEMORY_ROM_INIT_OP`, at `MEMORY_INIT_STEP`), which only the ROM's data rows
assume, with the program's data; and every other access of the group reads its value. So every
read returns a word of the program's data (`romDataAir_segment`, `Zisk.ziskSystem_romData`). No
order of the addresses is needed: an address split in two groups would need two initializations,
both the program's.

Where it deviates from ZisK:

- Padding. ZisK emits every row, and cancels the padding rows with a lookup of multiplicity
  `-padding_size`. Our counted buses only take multiplicities 0 and ±1, so a padding row has
  `sel = 0`, reaches no bus, and repeats the row before it: `(1 - sel) * addr_change === 0`.
- No `enable_rom_data`: the chain of segments is always opened. ZisK's flag is a proof value, which
  the model does not have yet.
- No lanes (`lanes_x_row = 1`; ZisK's RomData has 2).
-/

namespace Zisk

open PilLean

open PilLean.Std

open PilLean.Utils

namespace RomData

/-! AIR elements -/
/-- Witness column `addr_change`: `1` on the first row of a group, an initialization. -/
def addrChange : Expr := .witness 0 0
/-- Witness column `addr`: the word address of the access. -/
def addr : Expr := .witness 1 0
/-- Witness column `step`: the memory step of the access. -/
def step : Expr := .witness 2 0
/-- Witness column `value[k]`: the `k`-th limb of the word. -/
def value (k : ℕ) : Expr := .witness (3 + k) 0
/-- Witness column `sel`: `1` on a row that reaches the bus. -/
def sel : Expr := .witness 5 0

/-- `'addr` -/
def addrPrevRow : Expr := .witness 1 (-1)
/-- `'value[k]` -/
def valuePrevRow (k : ℕ) : Expr := .witness (3 + k) (-1)

/-- `L1` -/
def L1 : Expr := .fixed 0 0
/-- `LAST = L1'` -/
def LAST : Expr := .fixed 0 1

/-- Air value `segment_id`. -/
def segmentId : Expr := .airval 0
/-- Air value `is_first_segment`. -/
def isFirst : Expr := .airval 1
/-- Air value `is_last_segment`. -/
def isLast : Expr := .airval 2
/-- Air value `previous_segment_value[k]`. -/
def previousSegmentValue (k : ℕ) : Expr := .airval (3 + k)
/-- Air value `previous_segment_addr`. -/
def previousSegmentAddr : Expr := .airval 5
/-- Air value `segment_last_value[k]`. -/
def segmentLastValue (k : ℕ) : Expr := .airval (6 + k)
/-- Air value `segment_last_addr`. -/
def segmentLastAddr : Expr := .airval 8

/-- `previous_value[k] = L1 * (previous_segment_value[k] - 'value[k]) + 'value[k]` -/
def previousValue (k : ℕ) : Expr :=
  .add (.mul L1 (.sub (previousSegmentValue k) (valuePrevRow k))) (valuePrevRow k)
/-- `previous_addr = L1 * (previous_segment_addr - 'addr) + 'addr` -/
def previousAddr : Expr := .add (.mul L1 (.sub previousSegmentAddr addrPrevRow)) addrPrevRow

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)
/-- `is_first_segment * segment_id === 0` -/
def firstIsZero : Expr := .sub (.mul isFirst segmentId) (.const 0)
/-- `is_first_segment * L1 * (addr_change - 1) === 0`: the first row is an initialization. -/
def firstChanges : Expr :=
  .sub (.mul (.mul isFirst L1) (.sub addrChange (.const 1))) (.const 0)
/-- `addr_change * (step - MEMORY_INIT_STEP) === 0` -/
def initStep : Expr := .sub (.mul addrChange (.sub step (.const MEMORY_INIT_STEP))) (.const 0)
/-- `LAST * (segment_last_value[k] - value[k]) === 0` -/
def lastValueEq (k : ℕ) : Expr :=
  .sub (.mul LAST (.sub (segmentLastValue k) (value k))) (.const 0)
/-- `LAST * (segment_last_addr - addr) === 0` -/
def lastAddrEq : Expr := .sub (.mul LAST (.sub segmentLastAddr addr)) (.const 0)
/-- `(1 - sel) * addr_change === 0`: a padding row is not an initialization. -/
def padNoInit : Expr := .sub (.mul (.sub (.const 1) sel) addrChange) (.const 0)
/-- `(1 - addr_change) * (value[k] - previous_value[k]) === 0` -/
def sameValue (k : ℕ) : Expr :=
  .sub (.mul (.sub (.const 1) addrChange) (.sub (value k) (previousValue k))) (.const 0)
/-- `(1 - addr_change) * (addr - previous_addr) === 0` -/
def sameAddr : Expr :=
  .sub (.mul (.sub (.const 1) addrChange) (.sub addr previousAddr)) (.const 0)

/-- `addr_change * (MEMORY_ROM_INIT_OP - MEMORY_LOAD_OP) + MEMORY_LOAD_OP` -/
def memOp : Expr :=
  .add (.mul addrChange (.const ((MEMORY_ROM_INIT_OP : ℤ) - MEMORY_LOAD_OP))) (.const MEMORY_LOAD_OP)

/-- `permutation_proves(MEMORY_ID, [op, addr * 8, step, 8, ...value], sel: sel)` -/
def proveAccess : BusTerm :=
  permutationProves MEMORY_BUS_ID [memOp, .mul addr (.const 8), step, .const 8, value 0, value 1] sel

/-- `direct_update_assumes(ROM_DATA_CONTINUATION_ID, [segment_id, is_first_segment,
previous_segment_addr, ...previous_segment_value])` -/
def pullStart : BusTerm :=
  directUpdateAssumes ROM_DATA_CONTINUATION_BUS_ID
    [segmentId, isFirst, previousSegmentAddr, previousSegmentValue 0, previousSegmentValue 1]

/-- `direct_update_proves(ROM_DATA_CONTINUATION_ID, [segment_id + 1, 0, segment_last_addr,
...segment_last_value], sel: 1 - is_last_segment)` -/
def pushEnd : BusTerm :=
  directUpdateProves ROM_DATA_CONTINUATION_BUS_ID
    [.add segmentId (.const 1), .const 0, segmentLastAddr, segmentLastValue 0, segmentLastValue 1]
    (.sub (.const 1) isLast)

/-- `direct_global_update_proves(ROM_DATA_CONTINUATION_ID, [0, 1, 0, 0, 0])`: the chain of
segments starts once; a global term of the system. -/
def romDataStart : BusTerm :=
  { kind := .proves, busId := ROM_DATA_CONTINUATION_BUS_ID,
    msg := [.const 0, .const 1, .const 0, .const 0, .const 0] }

end RomData

open RomData in
/-- RomData on `N` rows, as data: its 6 witness columns, its fixed column `L1`, its 9 air values,
its constraints and its bus terms, transcribed from the PIL in `pil/rom_data.pil`. -/
def romDataAir (N : ℕ) : Air where
  name := "RomData"
  N := N
  witness := ["addr_change", "addr", "step", "value[0]", "value[1]", "sel"]
  fixed := [firstRow]
  airvals := ["segment_id", "is_first_segment", "is_last_segment", "previous_segment_value[0]",
    "previous_segment_value[1]", "previous_segment_addr", "segment_last_value[0]",
    "segment_last_value[1]", "segment_last_addr"]
  constraints := [boolean isFirst, boolean isLast, firstIsZero, firstChanges, boolean addrChange,
    initStep, lastValueEq 0, lastValueEq 1, lastAddrEq, boolean sel, padNoInit,
    sameValue 0, sameValue 1, sameAddr]
  busTerms := [proveAccess, pullStart, pushEnd]

/-! ## Soundness -/

variable {p : ℕ}

/-- RomData's continuation bus, `[segment_id, is_first_segment, addr, ...value]`, carries no
predicate: that the segments form one chain comes from counting its messages. -/
def romDataContinuation : Channel (ZMod p) := Channel.counted "rom data continuation" 5

/-- RomData is sound in every system that gives its memory and continuation buses no predicate:
its pushes there carry no requirement. -/
theorem romDataAir_soundness [NeZero p] (N : ℕ) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p)) (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels ROM_DATA_CONTINUATION_BUS_ID = romDataContinuation.toRaw) :
    (romDataAir N).Soundness channels rank (fun _ _ => True) := by
  apply Air.soundness_of_rows
  · intro _ inst _ i _ x hx _
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [romDataAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact BusTerm.counted_requirements h_mem
    all_goals simp [RomData.pullStart, RomData.pushEnd] at hs
  · intro _ inst _ x hx _
    simp only [Air.instanceInteractions, Air.instanceTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, hs⟩, rfl⟩ := hx
    simp only [romDataAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · simp [RomData.proveAccess] at hs
    all_goals exact BusTerm.counted_requirements h_cont
  · intro _ _ _ _
    trivial

/-! ## A Segment of the Data

Every row of a RomData instance repeats an initialization: one of its own rows, or, through the
start of its segment, one of an earlier segment (`romDataAir_segment`).
-/

namespace RomData

/-- The address and the value on row `i`, as field elements. -/
def entry (inst : Instance (ZMod p)) (i : ℕ) : ZMod p × ZMod p × ZMod p :=
  (inst.witness 1 i, inst.witness 3 i, inst.witness 4 i)

/-- Where the segment starts: `previous_segment_addr` and `previous_segment_value`. -/
def start (inst : Instance (ZMod p)) : ZMod p × ZMod p × ZMod p :=
  (inst.airval 5, inst.airval 3, inst.airval 4)

/-- Where the segment ends: `segment_last_addr` and `segment_last_value`. -/
def last (inst : Instance (ZMod p)) : ZMod p × ZMod p × ZMod p :=
  (inst.airval 8, inst.airval 6, inst.airval 7)

/-- Row `i` is an initialization that reaches the bus: `addr_change = 1`, `sel = 1`, at
`MEMORY_INIT_STEP`. -/
def IsInit (inst : Instance (ZMod p)) (i : ℕ) : Prop :=
  inst.witness 0 i = 1 ∧ inst.witness 5 i = 1 ∧ inst.witness 2 i = (MEMORY_INIT_STEP : ZMod p)

variable {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- The first fixed column of RomData is `L1`, `1` on the first row only. -/
lemma hL1 : (romDataAir N).fixed[0]? = some firstRow := rfl

variable [Fact p.Prime]

/-- A boolean column, on a row where the constraints hold, is `0` or `1`. -/
lemma eval_bool (hc : (romDataAir N).ConstraintsHold publics inst) {x : Expr}
    (hx : boolean x ∈ (romDataAir N).constraints) {i : ℕ} (hi : i < N) :
    x.eval ((romDataAir N).env publics inst) i = 0 ∨
      x.eval ((romDataAir N).env publics inst) i = 1 := by
  have e := hc _ hx i hi
  simp only [boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
    Int.cast_zero, sub_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

/-- **One row.** A row is an initialization, or repeats the row before it, or, on the first row,
the start of the segment, which is then not the first. -/
lemma row_cases (hc : (romDataAir N).ConstraintsHold publics inst) {i : ℕ} (hi : i < N) :
    IsInit inst i ∨
      (0 < i ∧ entry inst i = entry inst (i - 1)) ∨
      (i = 0 ∧ inst.airval 1 = 0 ∧ entry inst i = start inst) := by
  have hi' : i < (romDataAir N).N := hi
  have hac := eval_bool hc (x := addrChange) (by simp [romDataAir]) hi
  simp only [addrChange, Air.eval_witness_cur _ _ hi'] at hac
  rcases hac with h0 | h1
  · -- the same address and value as the row before
    have sa := hc sameAddr (by simp [romDataAir]) i hi
    have v0 := hc (sameValue 0) (by simp [romDataAir]) i hi
    have v1 := hc (sameValue 1) (by simp [romDataAir]) i hi
    simp only [sameAddr, sameValue, addr, value, previousAddr, previousValue, addrPrevRow,
      valuePrevRow, previousSegmentAddr, previousSegmentValue, addrChange, L1, Expr.eval_sub',
      Expr.eval_mul', Expr.eval_add', Expr.eval_const, Expr.eval_airval, Air.env_airval,
      Int.cast_one, Int.cast_zero, sub_zero, one_mul, h0, Air.eval_witness_cur _ _ hi',
      eval_firstRow hL1 hi', sub_eq_zero, Nat.reduceAdd] at sa v0 v1
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · -- the first row: the start, and the segment is not the first
      simp only [↓reduceIte, one_mul, sub_add_cancel] at sa v0 v1
      have first := hc firstChanges (by simp [romDataAir]) 0 hi
      simp only [firstChanges, isFirst, L1, addrChange, Expr.eval_sub', Expr.eval_mul',
        Expr.eval_const, Expr.eval_airval, Air.env_airval, Int.cast_one, Int.cast_zero, sub_zero,
        Air.eval_witness_cur _ _ hi', eval_firstRow hL1 hi', ↓reduceIte, mul_one, h0,
        zero_sub, mul_neg, neg_eq_zero] at first
      exact .inr (.inr ⟨rfl, first, by simp [entry, start, sa, v0, v1]⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_mul, zero_add,
        Air.eval_witness_prev _ _ hi'] at sa v0 v1
      exact .inr (.inl ⟨hpos, by simp [entry, sa, v0, v1]⟩)
  · -- an initialization: it reaches the bus, at `MEMORY_INIT_STEP`
    have pad := hc padNoInit (by simp [romDataAir]) i hi
    have st := hc initStep (by simp [romDataAir]) i hi
    simp only [padNoInit, initStep, sel, step, addrChange, Expr.eval_sub', Expr.eval_mul',
      Expr.eval_const, Int.cast_one, Int.cast_zero, sub_zero, Int.cast_natCast, h1, mul_one,
      one_mul, Air.eval_witness_cur _ _ hi', sub_eq_zero] at pad st
    exact .inl ⟨h1, pad.symm, st⟩

/-- **A segment of the data.** Every row of a RomData instance repeats an initialization of the
instance, or the start of its segment, which is then not the first; and the last row is where
the segment ends. -/
theorem _root_.Zisk.romDataAir_segment (hN : 0 < N)
    (hc : (romDataAir N).ConstraintsHold publics inst) :
    (∀ i < N, (∃ j < N, IsInit inst j ∧ entry inst j = entry inst i) ∨
      (inst.airval 1 = 0 ∧ entry inst i = start inst)) ∧
    entry inst (N - 1) = last inst := by
  refine ⟨fun i => ?_, ?_⟩
  · induction i with
    | zero =>
      intro h0
      rcases row_cases hc h0 with h | ⟨h, -⟩ | ⟨-, h1, h2⟩
      · exact .inl ⟨0, h0, h, rfl⟩
      · omega
      · exact .inr ⟨h1, h2⟩
    | succ i ih =>
      intro hi
      rcases row_cases hc hi with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact .inl ⟨i + 1, hi, h, rfl⟩
      · rw [h, Nat.add_sub_cancel]
        exact ih (by omega)
      · omega
  · have hl : N - 1 < (romDataAir N).N := by simp [romDataAir]; omega
    have hLN : LAST.eval ((romDataAir N).env publics inst) (N - 1) = 1 := by
      rw [LAST, eval_firstRow_next hL1 hl]
      simp [romDataAir]
    have la := hc lastAddrEq (by simp [romDataAir]) (N - 1) hl
    have lv0 := hc (lastValueEq 0) (by simp [romDataAir]) (N - 1) hl
    have lv1 := hc (lastValueEq 1) (by simp [romDataAir]) (N - 1) hl
    simp only [lastAddrEq, lastValueEq, segmentLastAddr, segmentLastValue, addr, value, hLN,
      Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Expr.eval_airval, Air.env_airval,
      Int.cast_zero, sub_zero, one_mul, sub_eq_zero, Nat.reduceAdd,
      Air.eval_witness_cur _ _ hl] at la lv0 lv1
    simp [entry, last, la, lv0, lv1]

end RomData

/-! ## What RomData Counts

On the memory bus, a RomData instance pushes its accesses, one per selected row: an initialization
or a load. On its continuation bus, it pulls where its segment starts and, unless it is the last,
pushes where it ends.
-/

namespace RomData

/-- The message of row `i` on the memory bus: `[op, addr * 8, step, 8, ...value]`, with `op` an
initialization or a load. -/
def rowMsg (inst : Instance (ZMod p)) (i : ℕ) : Array (ZMod p) :=
  #[inst.witness 0 i * 3 + 1, inst.witness 1 i * 8, inst.witness 2 i, 8, inst.witness 3 i,
    inst.witness 4 i]

/-- The load of row `i`, as a memory access: a read of its value, at its address and step. -/
def read (inst : Instance (ZMod p)) (i : ℕ) : MemAccess (ZMod p × ZMod p) :=
  ⟨false, (inst.witness 1 i).val, (inst.witness 2 i).val, (inst.witness 3 i, inst.witness 4 i)⟩

/-- The loads of an instance that reach the bus: its selected rows that are not
initializations. -/
def reads (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  ((List.range N).filter fun i => inst.witness 5 i = 1 ∧ inst.witness 0 i = 0).map (read inst)

/-- The messages of an instance on the memory bus: its selected rows, in order. -/
def msgs (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  ((List.range N).filter fun i => inst.witness 5 i = 1).map (rowMsg inst)

/-- What a RomData instance pushes on its counted buses: its accesses on the memory bus, and where
it ends on its continuation bus, unless it is the last segment. -/
def pushes (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then msgs N inst
  else if bus = ROM_DATA_CONTINUATION_BUS_ID ∧ inst.airval 2 ≠ 1 then
    [(pushEnd.eval ((romDataAir N).env publics inst) 0).msg]
  else []

/-- What a RomData instance pulls: where it starts, on its continuation bus. -/
def pulls (N : ℕ) (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = ROM_DATA_CONTINUATION_BUS_ID then
    [(pullStart.eval ((romDataAir N).env publics inst) 0).msg] else []

end RomData

section
variable [Fact p.Prime] {N : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

omit [Fact p.Prime] in
/-- The interactions of row `i` of RomData: its access. -/
lemma romDataAir_rowInteractions (i : ℕ) :
    (romDataAir N).rowInteractions publics inst i =
      [RomData.proveAccess.eval ((romDataAir N).env publics inst) i] := by
  simp [Air.rowInteractions, Air.rowTerms, romDataAir, RomData.proveAccess, RomData.pullStart,
    RomData.pushEnd]

omit [Fact p.Prime] in
/-- RomData's interactions once per instance: its start pull and its end push. -/
lemma romDataAir_instanceInteractions :
    (romDataAir N).instanceInteractions publics inst =
      [RomData.pullStart.eval ((romDataAir N).env publics inst) 0,
        RomData.pushEnd.eval ((romDataAir N).env publics inst) 0] := by
  simp [Air.instanceInteractions, Air.instanceTerms, romDataAir, RomData.proveAccess,
    RomData.pullStart, RomData.pushEnd]

/-- The access of row `i`, evaluated: on the memory bus, with multiplicity `sel`, its message. -/
lemma romData_proveAccess {i : ℕ} (hi : i < N) :
    RomData.proveAccess.eval ((romDataAir N).env publics inst) i =
      ⟨MEMORY_BUS_ID, inst.witness 5 i, RomData.rowMsg inst i⟩ := by
  have hi' : i < (romDataAir N).N := hi
  simp [BusTerm.eval, RomData.proveAccess, permutationProves, BusKind.sign, RomData.rowMsg,
    RomData.memOp, RomData.addrChange, RomData.addr, RomData.step, RomData.value, RomData.sel,
    Air.eval_witness_cur _ _ hi', MEMORY_ROM_INIT_OP, MEMORY_LOAD_OP]

/-- On the memory bus and its continuation bus, a RomData instance whose constraints hold, with
rows, has multiplicities `0`, `1` and `-1` only, and pushes and pulls there what `RomData.pushes`
and `RomData.pulls` say. -/
lemma romDataAir_ledger (hp : 2 < p) (hN : 0 < N) {bus : ℕ}
    (hbus : bus ∈ [MEMORY_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID])
    (hc : (romDataAir N).ConstraintsHold publics inst) :
    UnitMultsOn bus ((romDataAir N).interactions publics inst) ∧
    (pushesOn bus ((romDataAir N).interactions publics inst)).Perm
      (RomData.pushes N bus publics inst) ∧
    (pullsOn bus ((romDataAir N).interactions publics inst)).Perm
      (RomData.pulls N bus publics inst) := by
  have one_ne := one_ne_neg_one (p := p) hp
  have sel (i : ℕ) (hi : i < N) : inst.witness 5 i = 0 ∨ inst.witness 5 i = 1 := by
    have := RomData.eval_bool hc (x := RomData.sel) (by simp [romDataAir]) hi
    simpa [RomData.sel, Air.eval_witness_cur _ _ (show i < (romDataAir N).N from hi)] using this
  have hlast : inst.airval 2 = 0 ∨ inst.airval 2 = 1 := by
    simpa [RomData.isLast] using
      RomData.eval_bool hc (x := RomData.isLast) (by simp [romDataAir]) hN
  have mult_pull : (RomData.pullStart.eval ((romDataAir N).env publics inst) 0).mult = -1 := by
    simp [BusTerm.eval, BusKind.sign, RomData.pullStart]
  have mult_push : (RomData.pushEnd.eval ((romDataAir N).env publics inst) 0).mult =
      1 - inst.airval 2 := by
    simp [BusTerm.eval, BusKind.sign, RomData.pushEnd, RomData.isLast]
  have b1 : (RomData.pullStart.eval ((romDataAir N).env publics inst) 0).busId =
      ROM_DATA_CONTINUATION_BUS_ID := rfl
  have b2 : (RomData.pushEnd.eval ((romDataAir N).env publics inst) 0).busId =
      ROM_DATA_CONTINUATION_BUS_ID := rfl
  have hne : MEMORY_BUS_ID ≠ ROM_DATA_CONTINUATION_BUS_ID := by decide
  -- the interactions: one access per row, then the start pull and the end push
  set rows : List (Interaction (ZMod p)) := (List.range N).map fun i =>
    (⟨MEMORY_BUS_ID, inst.witness 5 i, RomData.rowMsg inst i⟩ : Interaction (ZMod p)) with hrows
  set ends : List (Interaction (ZMod p)) :=
    [RomData.pullStart.eval ((romDataAir N).env publics inst) 0,
      RomData.pushEnd.eval ((romDataAir N).env publics inst) 0] with hends
  have hint : (romDataAir N).interactions publics inst = rows ++ ends := by
    rw [Air.interactions, romDataAir_instanceInteractions, show (romDataAir N).N = N from rfl,
      hrows, List.map_eq_flatMap]
    congr 1
    exact List.flatMap_congr fun i hi => by
      rw [romDataAir_rowInteractions, romData_proveAccess (List.mem_range.1 hi)]
  have rowsBus : ∀ x ∈ rows, x.busId = MEMORY_BUS_ID := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rfl
  have endsBus : ∀ x ∈ ends, x.busId = ROM_DATA_CONTINUATION_BUS_ID := by
    intro x hx
    simp only [hends, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact b1
    · exact b2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  rw [hint]
  rcases hbus with rfl | rfl
  · -- the memory bus: the accesses of the selected rows, pushed
    have hendsNil : ∀ x ∈ ends, x.busId ≠ MEMORY_BUS_ID := fun x hx h =>
      hne ((h.symm.trans (endsBus x hx)))
    refine ⟨fun x hx hxb => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        rcases sel i (List.mem_range.1 hi) with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact absurd hxb (hendsNil x hx)
    · rw [pushesOn_append, pushesOn_eq_nil hendsNil, List.append_nil]
      simp only [RomData.pushes, ↓reduceIte, RomData.msgs, pushesOn, hrows, List.filter_map,
        List.map_map]
      refine List.Perm.of_eq ?_
      congr 1
    · rw [pullsOn_append, pullsOn_eq_nil hendsNil, List.append_nil]
      simp only [RomData.pulls, hne, ↓reduceIte, pullsOn, hrows, List.filter_map, List.map_map]
      refine List.Perm.of_eq (List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun i hi => ?_))
      rcases sel i (List.mem_range.1 hi) with h | h <;> simp [h, one_ne]
  · -- the continuation bus: the start pull, and the end push unless the segment is the last
    have hrowsNil : ∀ x ∈ rows, x.busId ≠ ROM_DATA_CONTINUATION_BUS_ID := fun x hx h =>
      hne ((rowsBus x hx).symm.trans h)
    refine ⟨fun x hx hxb => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact absurd hxb (hrowsNil x hx)
      · simp only [hends, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inr (.inr mult_pull)
        · rw [mult_push]; rcases hlast with h | h <;> simp [h]
    · rw [pushesOn_append, pushesOn_eq_nil hrowsNil, List.nil_append]
      simp only [pushesOn, hends, List.filter_cons, List.filter_nil, b1, b2, mult_pull, mult_push,
        RomData.pushes, hne.symm, ↓reduceIte, true_and]
      rcases hlast with h | h
      · simp [h, one_ne.symm]
      · simp [h, one_ne.symm]
    · rw [pullsOn_append, pullsOn_eq_nil hrowsNil, List.nil_append]
      simp only [pullsOn, hends, List.filter_cons, List.filter_nil, b1, b2, mult_pull, mult_push,
        RomData.pulls, ↓reduceIte]
      rcases hlast with h | h
      · simp [h, one_ne]
      · simp [h]

/-- RomData as a formal AIR, with `N > 0` rows: it adds no requirement that needs a guarantee, and
counts the memory bus and its continuation bus. -/
def romDataFormal (N : ℕ) (hN : 0 < N) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw)
    (h_cont : channels ROM_DATA_CONTINUATION_BUS_ID = romDataContinuation.toRaw) (hp : 2 < p) :
    FormalAir (ZMod p) channels commitment where
  air := romDataAir N
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    romDataAir_soundness N channels rank h_mem h_cont
  ledger := {
    buses := [MEMORY_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID]
    pushes := RomData.pushes N
    pulls := RomData.pulls N
    holds _ hbus _ _ hc _ _ := romDataAir_ledger hp hN hbus hc }

end

end Zisk
