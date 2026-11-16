import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.RangeTable
import Zisk.Airs.BinaryTable
import Zisk.Airs.BinaryAdd
import Zisk.Airs.Binary
import Zisk.Airs.Rom
import Zisk.Airs.Main

/-!
# The ZisK system

Where the pieces are assembled: the channel assignment, the AIRs in order, the global terms,
and the soundness of the whole system. Each AIR lives in its own file under `Airs/` and is
proved sound for any channel assignment that gives its buses their meanings; this file fixes
one assignment and checks it.

Over `ZMod p` for a prime `p > 2³⁶`, the system is

* the std range tables for `[0, 2¹⁶ - 1]` and for Main's segment numbers, on their range buses;
* the binary table, on the binary table bus;
* the ROM of a program, its instructions at their addresses, on the ROM bus;
* `BinaryAdd`, which proves `OP_ADD` operations on the operation bus;
* `Binary`, which proves `OP_XOR`, `OP_AND`, `OP_LTU`, `OP_LT` and `OP_EQ` operations, checking
  bytes against the binary table; a comparison's result is also its flag, which Main branches on;
* `Main` (simplified), with `N` rows per instance and ZisK's control flow, which runs the program
  in segments: each instance reads its instructions from the ROM, takes their operands from
  immediates or the previous result, assumes their external operations on the operation bus,
  follows their jumps, and passes the state on to the next instance on Main's continuation bus;
* two global terms on Main's continuation bus: the initial state `[0, 0, BOOT_ADDR, 0]`, the run
  at `BOOT_ADDR` with `c = 0`, and the final state `[0, 1, END_PC_ADDR, 0]`, the run ended at
  `END_PC_ADDR` with `c = 0`;
* one global term per public output on the operation bus, `[OP_PUBOUT, i, 0, output_i, output_i]`:
  a `PUBOUT` to index `i` may only write the public output `i`, the public inputs `2i`, `2i + 1`.

The prover may use any number of Main instances, one per segment.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Channels -/

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Predicate _ _ := True

/-- Every range bus means its range (`withRanges`); the operation bus means `operation`, the
binary table bus `binaryTable`, the ROM bus the ROM of `prog`, and Main's continuation bus the
reachable states of the run of `prog` from `BOOT_ADDR` with `c = 0`, in segments of `N` steps. -/
def channel (prog : Program) (N : ℕ) : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else if busId = ROM_BUS_ID then romChannel prog
    else if busId = MAIN_CONTINUATION_ID then continuationChannel prog N
    else unused

def channels (prog : Program) (N : ℕ) : Channels (ZMod p) :=
  fun busId => (channel prog N busId).toRaw

section
omit [Fact (2 ^ 36 < p)]
variable {prog : Program} {N : ℕ}

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) prog N (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] theorem channels_operation :
    channels (p := p) prog N OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] theorem channels_binaryTable :
    channels (p := p) prog N BINARY_TABLE_BUS_ID = binaryTable.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show BINARY_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide]

@[simp] theorem channels_rom :
    channels (p := p) prog N ROM_BUS_ID = (romChannel prog).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show ROM_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ROM_BUS_ID ≠ OPERATION_BUS_ID by decide, show ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide]

@[simp] theorem channels_continuation :
    channels (p := p) prog N MAIN_CONTINUATION_ID = (continuationChannel prog N).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MAIN_CONTINUATION_ID < RANGE_BUS_ID_BASE by decide),
    show MAIN_CONTINUATION_ID ≠ OPERATION_BUS_ID by decide,
    show MAIN_CONTINUATION_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MAIN_CONTINUATION_ID ≠ ROM_BUS_ID by decide]

end

@[simp] theorem binaryTable_ne_operation : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide

@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

/-! ## The global terms -/

/-- `direct_global_update_proves(MAIN_CONTINUATION_ID, [0, 0, BOOT_ADDR, 0, 0])`: the push of the
initial state. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_CONTINUATION_ID,
    msg := [.const 0, .const 0, .const BOOT_ADDR, .const 0, .const 0] }

/-- `direct_global_update_assumes(MAIN_CONTINUATION_ID, [0, 1, END_PC_ADDR, 0, 0])`: the pull of
the final state. -/
def finalState : BusTerm :=
  { kind := .assumes, busId := MAIN_CONTINUATION_ID,
    msg := [.const 0, .const 1, .const END_PC_ADDR, .const 0, .const 0] }

/-- `direct_global_update_proves(OPERATION_BUS_ID, [OP_PUBOUT, i, 0, ...output_i, ...output_i])`:
public output `i`, as the operation a `PUBOUT` to index `i` assumes, with flag 0. -/
def publicOutputTerm (i : ℕ) : BusTerm :=
  { kind := .proves, busId := OPERATION_BUS_ID,
    msg := [.const OP_PUBOUT, .const i, .const 0, .pub (2 * i), .pub (2 * i + 1), .pub (2 * i),
      .pub (2 * i + 1), .const 0] }

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Main with
`0 < N ≤ MAX_STEPS` rows per instance. The ROM holds `prog`, a valid program: instructions at distinct
addresses, each an internal operation or an external one modelled so far. -/
def ziskSystem (N : ℕ) (prog : Program)
    (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) :
    FormalSystem (ZMod p) where
  channels := channels prog N
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    rangeTableFormal 0 (MAX_STEPS / N - 1) (MAX_STEPS / N) _ (channels_range _ _) (Nat.zero_le _)
      (by
        have := (Fact.out : 2 ^ 36 < p)
        have := Nat.div_le_self MAX_STEPS N
        simp only [MAX_STEPS, MAIN_STEP_BITS] at *
        omega),
    binaryTableFormal _ channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    romFormal prog _ channels_rom,
    binaryAddFormal _ channels_operation (channels_range _ _),
    binaryFormal _ channels_operation channels_binaryTable
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    mainFormal N prog _ channels_operation (channels_range _ _) channels_rom
      channels_continuation hprog hN hN_max ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding, mainFormal, mainAir,
      Main.readRom, Main.assumeOp, Main.pullStart, Main.pushEnd, Channel.toRaw,
      rangeChannel, operation, binaryTable, romChannel, continuationChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [initialState, finalState] ++
    (List.range NUM_PUBLIC_OUTPUTS).map publicOutputTerm
  globalArity := by
    simp [initialState, finalState, publicOutputTerm, Channel.toRaw, continuationChannel,
      operation]
  globalRequirements := by
    intro publics t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at ht
    rcases ht with (rfl | rfl) | ⟨i, hi, rfl⟩
    · -- the initial state is reachable, and no step has written an output
      apply BusTerm.proves_requirements channels_continuation rfl rfl
      intro _
      simp [continuationChannel, initialState, Reachable, OutputsAgree, System.globalEnv, limbs]
    · -- the final state is a pull
      exact BusTerm.assumes_requirements channels_continuation rfl (by simp [finalState])
    · -- public output `i`: a `PUBOUT` to index `i` writes it
      have hp := (Fact.out : 2 ^ 36 < p)
      have hi' : i < 32 := hi
      apply BusTerm.proves_requirements channels_operation rfl rfl
      intro _
      simp [operation, publicOutputTerm, System.globalEnv]
      intro _ hb0 hb1
      refine ⟨hb0, hb1, (opSpec_iff (by omega) (by simp [modelledOps])).2 ⟨?_, ?_, ?_⟩⟩
      · simp [opResult, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ, OP_PUBOUT]
      · simp [opFlag, OP_LTU, OP_LT, OP_EQ, OP_PUBOUT]
      · intro _
        simp [limbs, publicOutput, val_natCast_of_lt (show i < p by omega), NUM_PUBLIC_OUTPUTS, hi']

/-- On the range bus, the binary table bus and the ROM bus, the tables come first; on the
operation bus, BinaryAdd and Binary come before Main; Main's continuation bus is its own state bus. -/
theorem ziskSystem_ordered (N : ℕ) (prog : Program)
    (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) :
    (ziskSystem (p := p) N prog hprog hN hN_max).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 7 := by simpa [FormalSystem.system, ziskSystem] using hi
  have hj : j < 7 := by simpa [FormalSystem.system, ziskSystem] using hj
  -- the buses are distinct
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ BINARY_TABLE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ ROM_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ MAIN_CONTINUATION_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (MAX_STEPS / N - 1) ≠ BINARY_TABLE_BUS_ID :=
    rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (MAX_STEPS / N - 1) ≠ ROM_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (MAX_STEPS / N - 1) ≠ MAIN_CONTINUATION_ID :=
    rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (MAX_STEPS / N - 1) ≠ OPERATION_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : BINARY_TABLE_BUS_ID ≠ ROM_BUS_ID := by decide
  have : BINARY_TABLE_BUS_ID ≠ MAIN_CONTINUATION_ID := by decide
  have : ROM_BUS_ID ≠ MAIN_CONTINUATION_ID := by decide
  have : OPERATION_BUS_ID ≠ ROM_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ MAIN_CONTINUATION_ID := by decide
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
      binaryAddFormal, binaryFormal, mainFormal, Air.buses, rangeTableAir, binaryTableAir, romAir]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-- Main is the last AIR. -/
def mainIndex (N : ℕ) (prog : Program)
    (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) :
    Fin (ziskSystem (p := p) N prog hprog hN hN_max).system.airs.length :=
  ⟨6, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_sound (N : ℕ) (prog : Program)
    (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog hprog hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog hprog hN hN_max).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N prog hprog hN hN_max), MainSpec N prog inst :=
  ((ziskSystem (p := p) N prog hprog hN hN_max).soundness
    (ziskSystem_ordered N prog hprog hN hN_max) publics w accepts).2
    (mainIndex N prog hprog hN hN_max)

/-! ## Every public output is written -/

/-- Two public-output messages are the same only for the same index. -/
theorem publicOutputTerm_msg_inj (publics : ℕ → ZMod p) {i j : ℕ} (hi : i < NUM_PUBLIC_OUTPUTS)
    (hj : j < NUM_PUBLIC_OUTPUTS) :
    ((publicOutputTerm j).eval (System.globalEnv publics) 0).msg =
        ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg ↔ j = i := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < 32 := hi
  have hj' : j < 32 := hj
  constructor
  · intro h
    have h1 := congrArg (·[1]?) h
    simp [BusTerm.eval, publicOutputTerm] at h1
    exact natCast_inj (by omega) (by omega) h1
  · rintro rfl; rfl

/-- On the operation bus, the global terms carry the message of public output `i` once: its own
term pushes it, and no other global term carries it. -/
theorem globalBalance_publicOutput (N : ℕ) (prog : Program) (hprog : prog.Valid p) (hN : 0 < N)
    (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p) {i : ℕ} (hi : i < NUM_PUBLIC_OUTPUTS) :
    balanceOf (((ziskSystem (p := p) N prog hprog hN hN_max).system.globalInteractions
        publics).filter (·.busId = OPERATION_BUS_ID))
      ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg = 1 := by
  -- the global terms on the operation bus are the public outputs
  have hfilter : ((ziskSystem (p := p) N prog hprog hN hN_max).system.globalInteractions
      publics).filter (·.busId = OPERATION_BUS_ID) =
      (List.range NUM_PUBLIC_OUTPUTS).map fun j => (publicOutputTerm j).eval (System.globalEnv publics) 0 := by
    simp [FormalSystem.system, ziskSystem, System.globalInteractions, initialState, finalState,
      List.filter_map, Function.comp_def, BusTerm.eval, publicOutputTerm, MAIN_CONTINUATION_ID,
      OPERATION_BUS_ID]
  rw [hfilter, balanceOf_eq_of_const_mult (mult := 1)]
  · -- it is pushed once
    rw [List.countP_map, one_mul]
    have hcount : (List.range NUM_PUBLIC_OUTPUTS).countP
        (fun j => decide (((publicOutputTerm j).eval (System.globalEnv publics) 0).msg =
          ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg)) =
        (List.range NUM_PUBLIC_OUTPUTS).count i := by
      rw [List.count, List.countP_congr]
      intro j hj
      simp [publicOutputTerm_msg_inj publics hi (List.mem_range.1 hj)]
    simp only [Function.comp_def] at hcount ⊢
    rw [hcount, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hi), Nat.cast_one]
  · -- every public output is pushed with multiplicity 1
    intro x hx _
    simp only [List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [BusTerm.eval, BusKind.sign, publicOutputTerm]

open Main in
/-- Every public output is written: if the verifier accepts with public inputs `publics`, then
for every index `i < NUM_PUBLIC_OUTPUTS`, some step of the run of the program, within its first
`MAX_STEPS`, writes the public output `i` to index `i`.

The global term of output `i` pushes it once on the operation bus, so for the bus to balance
something else must carry the same message. It is a Main row that runs a `PUBOUT`, and that
row is a step of the run. -/
theorem ziskSystem_outputs_written (N : ℕ) (prog : Program) (hprog : prog.Valid p) (hN : 0 < N)
    (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog hprog hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog hprog hN hN_max).system.Accepts publics w) :
    ∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < MAX_STEPS, WritesOutput (p := p) prog k i (publicOutput publics i) := by
  intro i hi
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < 32 := hi
  have sound := (ziskSystem (p := p) N prog hprog hN hN_max).soundness
    (ziskSystem_ordered N prog hprog hN hN_max) publics w accepts
  -- the guarantees of every instance, from those of the system
  have guar : ∀ k, ∀ inst ∈ w.instances k, ∀ buses : List ℕ,
      ((ziskSystem (p := p) N prog hprog hN hN_max).system.airs[k]).Guarantees
        (channels prog N) buses inst := by
    intro k inst hinst buses y hy _
    rw [accepts.2.2 k inst hinst]
    exact sound.1 y (System.Witness.mem_interactions.2 (.inr ⟨k, inst, hinst, hy⟩))
  -- the operation bus balances, and the global terms carry output `i` once: an instance carries it
  have hbal := (accepts.2.1 OPERATION_BUS_ID).2 ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg
  rw [System.Witness.interactions, List.filter_append] at hbal
  obtain ⟨x, hx, hxmsg, hxmult⟩ :=
    exists_of_balance_one hbal (globalBalance_publicOutput N prog hprog hN hN_max publics hi)
  rw [List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨hx, hxbus⟩ := hx
  simp only [System.Witness.airInteractions, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨⟨k, hk⟩, inst, hinst, hx⟩ := hx
  -- its op code is `PUBOUT`
  have hm0 : x.msg[0]? = some (OP_PUBOUT : ZMod p) := by
    rw [hxmsg]; simp [BusTerm.eval, publicOutputTerm]
  have hpub_ne (o : ℕ) (ho : o < 2 ^ 8) (hne : o ≠ OP_PUBOUT) : (o : ZMod p) ≠ OP_PUBOUT := by
    intro h
    exact hne (natCast_inj (by omega) (by simp [OP_PUBOUT]; omega) h)
  have hk7 : k < 7 := by simpa [FormalSystem.system, ziskSystem] using hk
  interval_cases k
  -- the tables and the ROM are on other buses
  · have := Air.bus_mem_buses hx
    simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, Air.buses, hxbus] at this
    exact absurd this.symm (rangeBusId_ne_operation _ _)
  · have := Air.bus_mem_buses hx
    simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, Air.buses, hxbus] at this
    exact absurd this.symm (rangeBusId_ne_operation _ _)
  · have := Air.bus_mem_buses hx
    simp [FormalSystem.system, ziskSystem, binaryTableFormal, binaryTableAir, Air.buses, hxbus,
      BINARY_TABLE_BUS_ID, OPERATION_BUS_ID] at this
  · have := Air.bus_mem_buses hx
    simp [FormalSystem.system, ziskSystem, romFormal, romAir, Air.buses, hxbus, ROM_BUS_ID,
      OPERATION_BUS_ID] at this
  · -- BinaryAdd carries additions only
    change x ∈ binaryAddAir.interactions inst at hx
    have hadd := hpub_ne OP_ADD (by simp [OP_ADD]) (by simp [OP_ADD, OP_PUBOUT])
    obtain ⟨t, ht, ⟨-, r, -, rfl⟩ | ⟨-, rfl⟩⟩ := Air.mem_interactions_terms hx <;>
    · simp only [binaryAddAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [BusTerm.eval, BinaryAdd.proveAdd, BinaryAdd.padding] at hxbus hm0 <;>
        exact (hadd hm0).elim
  · -- Binary carries the table's operations only: by its lookups, its op code is one of them
    change x ∈ binaryAir.interactions inst at hx
    have hgB : binaryAir.Guarantees (channels prog N) [BINARY_TABLE_BUS_ID] inst :=
      guar ⟨5, hk⟩ inst hinst _
    have hxor := hpub_ne OP_XOR (by simp [OP_XOR]) (by simp [OP_XOR, OP_PUBOUT])
    obtain ⟨t, ht, ⟨hscope, r, hr, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
    · simp only [binaryAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Binary.lookupTable, BINARY_TABLE_BUS_ID, OPERATION_BUS_ID] at hxbus; done)
      · -- the operation push: its op code is the row's `b_op`
        have g := binaryLookup_guarantees channels_binaryTable
          (Air.guarantees_of_rowTerm hgB (t := Binary.lookupTable 0)
            (by simp [Air.rowTerms, binaryAir, Binary.lookupTable])
            (by simp [Binary.lookupTable]) hr)
        have hop := g.1
        simp [BusTerm.eval, Binary.proveOp] at hm0
        rw [hm0, val_natCast_of_lt (by simp [OP_PUBOUT]; omega)] at hop
        simp [tableOps, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ, OP_PUBOUT] at hop
      · simp [Binary.padding] at hscope
    · simp only [binaryAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp [Binary.lookupTable, Binary.proveOp] at hscope
      · -- the padding is `0 xor 0`
        simp [BusTerm.eval, Binary.padding] at hm0
        exact (hxor hm0).elim
  · -- Main: a row that runs `PUBOUT` to index `i`, a step of the run
    change x ∈ (mainAir N).interactions inst at hx
    have hgM : (mainAir N).Guarantees (channels prog N) [MAIN_CONTINUATION_ID] inst :=
      guar ⟨6, hk⟩ inst hinst _
    have spec : MainSpec N prog inst := sound.2 ⟨6, hk⟩ inst hinst
    obtain ⟨j, hj, rfl⟩ := mainAir_mem_operation hx hxbus
    -- the state the segment starts from is reachable
    have g := BusTerm.assumes_guarantees channels_continuation rfl (by simp [pullStart]) rfl
      (Air.guarantees_of_instanceTerm hgM (t := pullStart)
        (by simp [Air.instanceTerms, mainAir, pullStart]) (by simp [pullStart]))
    simp [continuationChannel, pullStart, segmentNumber, segmentInitialPc, segmentPreviousC] at g
    obtain ⟨g3, g4, greach, gout⟩ := g
    -- the row pulls `[PUBOUT, i, 0, output_i, output_i, 0]`
    have hj' : j < (mainAir N).N := hj
    simp [BusTerm.eval, assumeOp, BusKind.sign, isExternalOp, Air.eval_witness_cur _ _ hj'] at hxmult
    simp [BusTerm.eval, assumeOp, publicOutputTerm, System.globalEnv, Main.op, Main.a, Main.b,
      Main.c, Main.flag, Air.eval_witness_cur _ _ hj'] at hxmsg
    obtain ⟨hop, ha0, ha1, hb0, hb1, -⟩ := hxmsg
    exact spec.writes_output hN hN_max ⟨g3, g4, by rw [spec.initialPc hN]; exact greach, gout⟩ hj
      hxmult hop (by simp [limbs, aVal, ha0, ha1, val_natCast_of_lt (show i < p by omega)])
      (by simp [publicOutput, bVal, hb0, hb1])

/-! ## The statement about public inputs -/

/-- The system proves what the program does: if the verifier accepts with public inputs `publics`,
then running the program from `BOOT_ADDR` with `c = 0` reaches `END_PC_ADDR` with `c = 0`, and
every `PUBOUT` it runs on the way writes, to an index `i < NUM_PUBLIC_OUTPUTS`, the public output
`i`. This holds however many segments the prover used. The program is fixed and known to the verifier.
-/
theorem ziskSystem_correct (N : ℕ) (prog : Program)
    (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog hprog hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog hprog hN hN_max).system.Accepts publics w) :
    ∃ n ≤ MAX_STEPS, (State.step prog)^[n] ⟨(BOOT_ADDR : ZMod p), 0⟩ =
      ⟨(END_PC_ADDR : ZMod p), 0⟩ ∧ OutputsAgree prog publics n := by
  -- the final state is pulled by a global term, so it gets its guarantee: the run ends in it
  have g := ((ziskSystem (p := p) N prog hprog hN hN_max).soundness
    (ziskSystem_ordered N prog hprog hN hN_max) publics w accepts).1
    (finalState.eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨finalState, by simp [FormalSystem.system, ziskSystem], rfl⟩)))
  have g := BusTerm.assumes_guarantees channels_continuation rfl (by simp [finalState]) rfl g
  simpa [continuationChannel, finalState, Reachable, System.globalEnv, limbs] using g.2.2.2

end Zisk
