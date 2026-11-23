import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.RangeTable
import Zisk.Airs.Binary.BinaryTable
import Zisk.Airs.Binary.BinaryAdd
import Zisk.Airs.Binary.Binary
import Zisk.Airs.Binary.BinaryExtensionTable
import Zisk.Airs.Binary.BinaryExtension
import Zisk.Airs.Arith.ArithTable
import Zisk.Airs.Arith.ArithRangeTable
import Zisk.Airs.Arith.Arith
import Zisk.Airs.Rom
import Zisk.Airs.Mem.Mem
import Zisk.Airs.Main
import Zisk.Airs.DualRange
import Zisk.Airs.Mem.MemAlignByte
import Zisk.Airs.Mem.MemAlign

/-!
# The ZisK system

Where the pieces are assembled: the channel assignment, the AIRs in order, the global terms,
and the soundness of the whole system. Each AIR lives in its own file under `Airs/` and is
proved sound for any channel assignment that gives its buses their meanings; this file fixes
one assignment and checks it.

Over `ZMod p` for a prime `p > 2³⁶`, the system is

* The std range tables for `[0, 2¹⁶ - 1]`, `[0, 2²² - 1]`, `[0, 2²⁴ - 1]`, `[0, 2⁸ - 1]` and Main's
  segment numbers, on their range buses, and the table of pairs of bytes, on the dual byte bus.
* The binary table, on the binary table bus, and the binary extension table, on its own.
* The arithmetic table, the combinations of flags of each multiplication and division, on its bus,
  and the arithmetic range table, the ranges of Arith's chunks and carries, on its own.
* The ROM of a program, its instructions at their addresses, on the ROM bus.
* `BinaryAdd`, which proves `OP_ADD` operations on the operation bus.
* `Binary`, which proves the 64-bit operations of the binary table (`aluOps`: additions and
  subtractions, comparisons, minimums and maximums, bitwise operations, `SH*ADD`, `BREV8`, …) and
  the 32-bit variants of some of them (`wBaseOps`), checking bytes against the binary table; a
  comparison's result is also its flag, which Main branches on.
* `BinaryExtension`, which proves the operations of the binary extension table (`extOps`): the
  shifts, the rotations, the bit operations, the packs, the sign extensions, `REV8`, `ORC_B`, the
  population counts and the zero counts, checking bytes against the binary extension table, and the
  bits 8 to 31 of a shift amount against the range `[0, 2²⁴ - 1]`.
* `Arith`, which proves the multiplications (`mulOps`) and the divisions (`divOps`), in 16-bit
  chunks, with its flags checked against the arithmetic table and its chunks and carries against
  the arithmetic range table; a division checks its remainder below its divisor with a comparison
  it assumes on the operation bus.
* `Mem`, with `M` rows per instance, which proves the memory accesses of the run on the memory
  bus, as a log sorted by address and step, in segments chained on the memory continuation bus.
* `Main` (simplified), with `N` rows per instance, which runs the program in segments: each
  instance reads its instructions from the ROM, takes their operands from immediates, memory or
  the previous result, assumes their external operations on the operation bus and their memory
  accesses on the memory bus, follows their jumps, and passes the state on to the next instance
  on Main's continuation bus.
* `MemAlignByte`, which proves Main's accesses of one byte from the words that hold them, and
  `MemAlign`, with its ROM, which proves accesses of 1, 2, 4 or 8 bytes at any byte, from the one or
  two words they touch. Both relay on the memory bus: each op pushes an access and pulls the words
  it reads and writes, so ops may feed each other (`Zisk.MemoryRelays`).
* Two global terms on Main's continuation bus: the initial state `[0, 0, BOOT_ADDR, 0, 0]`, the
  run at `BOOT_ADDR` with `c = 0`, and the final state `[0, 1, END_PC_ADDR, 0, 0]`, the run
  ended at `END_PC_ADDR` with `c = 0`.
* One global term on the memory continuation bus, `[0, 1, 0, 0, 0, 0]`: the log starts empty.
* One global term per public output on the operation bus, `[OP_PUBOUT, i, 0, output_i, output_i]`:
  a `PUBOUT` to index `i` may only write the public output `i`, the public inputs `2i`, `2i + 1`.

The prover may use any number of instances of every AIR, tables included, and soundness holds
whatever their numbers. For most AIRs that changes nothing: more instances only add more true
messages. For Main and Mem it matters, since each instance is one segment of the run, and the
segments must chain into a single run. The memory and continuation buses carry no predicate: they
are the system's counted buses. Main and Mem declare what they push and pull there, and System
Soundness gives that, on each, the messages pushed are the messages pulled, up to order
(`ziskSystem_matched`). What that means for the segments and the run is in `Zisk.Segments`,
`Zisk.MemoryBus` and `Zisk.Correct`.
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
binary table bus `binaryTable`, the ROM bus the ROM of `prog`, the arithmetic table and range
table buses `arithTable` and `arithRange`, and the binary extension table bus
`binaryExtensionTable`, the dual byte bus `dualByte` and MemAlign's ROM bus `memAlignRom`. The
memory bus and the continuation buses only count. -/
def channel (prog : Program) : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else if busId = ROM_BUS_ID then romChannel prog
    else if busId = MAIN_CONTINUATION_BUS_ID then mainContinuation
    else if busId = MEMORY_BUS_ID then memory
    else if busId = MEMORY_CONTINUATION_BUS_ID then memoryContinuation
    else if busId = ARITH_TABLE_BUS_ID then arithTable
    else if busId = ARITH_RANGE_TABLE_BUS_ID then arithRange
    else if busId = BINARY_EXTENSION_TABLE_BUS_ID then binaryExtensionTable
    else if busId = DUAL_RANGE_BYTE_BUS_ID then dualByte
    else if busId = MEMORY_ALIGN_ROM_BUS_ID then memAlignRom
    else unused

/-- The channel assignment of the system, for the program `prog`: every bus gets the raw channel of
its meaning in `channel prog`. -/
def channels (prog : Program) : Channels (ZMod p) :=
  fun busId => (channel prog busId).toRaw

section
omit [Fact (2 ^ 36 < p)]
variable {prog : Program}

/-- The bus of the range `[min, max]` means that range. -/
@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) prog (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

/-- The operation bus means `operation`. -/
@[simp] theorem channels_operation :
    channels (p := p) prog OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

/-- The binary table bus means `binaryTable`. -/
@[simp] theorem channels_binaryTable :
    channels (p := p) prog BINARY_TABLE_BUS_ID = binaryTable.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show BINARY_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide]

/-- The ROM bus means the ROM of `prog`. -/
@[simp] theorem channels_rom :
    channels (p := p) prog ROM_BUS_ID = (romChannel prog).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show ROM_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ROM_BUS_ID ≠ OPERATION_BUS_ID by decide, show ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide]

/-- Main's continuation bus is counted, as `mainContinuation`. -/
@[simp] theorem channels_continuation :
    channels (p := p) prog MAIN_CONTINUATION_BUS_ID =
      (mainContinuation (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MAIN_CONTINUATION_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show MAIN_CONTINUATION_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show MAIN_CONTINUATION_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MAIN_CONTINUATION_BUS_ID ≠ ROM_BUS_ID by decide]

/-- The memory bus is counted, as `memory`. -/
@[simp] theorem channels_memory :
    channels (p := p) prog MEMORY_BUS_ID = (memory (p := p)).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show MEMORY_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show MEMORY_BUS_ID ≠ OPERATION_BUS_ID by decide, show MEMORY_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MEMORY_BUS_ID ≠ ROM_BUS_ID by decide, show MEMORY_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide]

/-- Mem's continuation bus is counted, as `memoryContinuation`. -/
@[simp] theorem channels_memoryContinuation :
    channels (p := p) prog MEMORY_CONTINUATION_BUS_ID =
      (memoryContinuation (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MEMORY_CONTINUATION_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show MEMORY_CONTINUATION_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show MEMORY_CONTINUATION_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MEMORY_CONTINUATION_BUS_ID ≠ ROM_BUS_ID by decide,
    show MEMORY_CONTINUATION_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show MEMORY_CONTINUATION_BUS_ID ≠ MEMORY_BUS_ID by decide]

/-- The arithmetic table bus means `arithTable`. -/
@[simp] theorem channels_arithTable :
    channels (p := p) prog ARITH_TABLE_BUS_ID = (arithTable (p := p)).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show ARITH_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ARITH_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show ARITH_TABLE_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show ARITH_TABLE_BUS_ID ≠ ROM_BUS_ID by decide,
    show ARITH_TABLE_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show ARITH_TABLE_BUS_ID ≠ MEMORY_BUS_ID by decide,
    show ARITH_TABLE_BUS_ID ≠ MEMORY_CONTINUATION_BUS_ID by decide]

/-- The arithmetic range table bus means `arithRange`. -/
@[simp] theorem channels_arithRange :
    channels (p := p) prog ARITH_RANGE_TABLE_BUS_ID = (arithRange (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show ARITH_RANGE_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ARITH_RANGE_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ ROM_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ MEMORY_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ MEMORY_CONTINUATION_BUS_ID by decide,
    show ARITH_RANGE_TABLE_BUS_ID ≠ ARITH_TABLE_BUS_ID by decide]

/-- The binary extension table bus means `binaryExtensionTable`. -/
@[simp] theorem channels_binaryExtensionTable :
    channels (p := p) prog BINARY_EXTENSION_TABLE_BUS_ID =
      (binaryExtensionTable (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show BINARY_EXTENSION_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ ROM_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ MEMORY_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ MEMORY_CONTINUATION_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ ARITH_TABLE_BUS_ID by decide,
    show BINARY_EXTENSION_TABLE_BUS_ID ≠ ARITH_RANGE_TABLE_BUS_ID by decide]

/-- The dual byte bus means `dualByte`. -/
@[simp] theorem channels_dualByte :
    channels (p := p) prog DUAL_RANGE_BYTE_BUS_ID = (dualByte (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show DUAL_RANGE_BYTE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show DUAL_RANGE_BYTE_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ ROM_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ MEMORY_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ MEMORY_CONTINUATION_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ ARITH_TABLE_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ ARITH_RANGE_TABLE_BUS_ID by decide,
    show DUAL_RANGE_BYTE_BUS_ID ≠ BINARY_EXTENSION_TABLE_BUS_ID by decide]

/-- MemAlign's ROM bus means `memAlignRom`. -/
@[simp] theorem channels_memAlignRom :
    channels (p := p) prog MEMORY_ALIGN_ROM_BUS_ID = (memAlignRom (p := p)).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MEMORY_ALIGN_ROM_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show MEMORY_ALIGN_ROM_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ ROM_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ MAIN_CONTINUATION_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ MEMORY_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ MEMORY_CONTINUATION_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ ARITH_TABLE_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ ARITH_RANGE_TABLE_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ BINARY_EXTENSION_TABLE_BUS_ID by decide,
    show MEMORY_ALIGN_ROM_BUS_ID ≠ DUAL_RANGE_BYTE_BUS_ID by decide]

end

/-- The binary table bus is not the operation bus. -/
@[simp] theorem binaryTable_ne_operation : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide

/-- No range bus is the operation bus. -/
@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A bus below the range buses is not a range bus. -/
theorem eq_rangeBusId_false {busId : ℕ} (h : busId < RANGE_BUS_ID_BASE) (a b : ℕ) :
    (busId = rangeBusId a b) = False :=
  eq_false fun e => rangeBusId_ne_of_lt h a b e.symm

/-! ## The global terms -/

/-- `direct_global_update_proves(OPERATION_BUS_ID, [OP_PUBOUT, i, 0, ...output_i, ...output_i])`:
public output `i`, as the operation a `PUBOUT` to index `i` assumes, with flag 0. -/
def publicOutputTerm (i : ℕ) : BusTerm :=
  { kind := .proves, busId := OPERATION_BUS_ID,
    msg := [.const OP_PUBOUT, .const i, .const 0, .pub (2 * i), .pub (2 * i + 1), .pub (2 * i),
      .pub (2 * i + 1), .const 0] }

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Mem with
`M > 0` rows per instance and Main with `N`, then MemAlignByte, MemAlign's ROM and MemAlign. The ROM
holds `prog`, a valid program: instructions at distinct addresses, each an internal operation or an
external one modelled so far. Main and Mem count Main's continuation bus, the memory bus and Mem's
continuation bus; MemAlignByte and MemAlign count the memory bus. -/
def ziskSystem (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) : FormalSystem (ZMod p) where
  channels := channels prog
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    rangeTableFormal 0 (2 ^ 22 - 1) (2 ^ 22) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    rangeTableFormal 0 (MAX_STEPS / N - 1) (MAX_STEPS / N) _ (channels_range _ _) (Nat.zero_le _)
      (by
        have := (Fact.out : 2 ^ 36 < p)
        have := Nat.div_le_self MAX_STEPS N
        simp only [MAX_STEPS, MAIN_STEP_BITS] at *
        omega),
    rangeTableFormal 0 (2 ^ 24 - 1) (2 ^ 24) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    rangeTableFormal 0 (2 ^ 8 - 1) (2 ^ 8) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    dualRangeFormal DUAL_RANGE_BYTE_BUS_ID 0 (2 ^ 8 - 1) 0 (2 ^ 8 - 1) _ channels_dualByte
      (by norm_num) (by norm_num) (by have := (Fact.out : 2 ^ 36 < p); omega)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryTableFormal _ channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryExtensionTableFormal _ channels_binaryExtensionTable
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    arithTableFormal _ channels_arithTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    arithRangeTableFormal _ channels_arithRange (by have := (Fact.out : 2 ^ 36 < p); omega),
    romFormal prog _ channels_rom,
    binaryAddFormal _ channels_operation (channels_range _ _),
    binaryFormal _ channels_operation channels_binaryTable
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryExtensionFormal _ channels_operation channels_binaryExtensionTable (channels_range _ _)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    arithFormal _ channels_operation channels_arithTable channels_arithRange,
    memFormal M hM _ (channels_range _ _) (channels_range _ _) channels_memory
      channels_memoryContinuation (by have := (Fact.out : 2 ^ 36 < p); omega),
    mainFormal N prog _ channels_operation (channels_range _ _) channels_rom channels_memory
      channels_continuation hprog,
    memAlignByteFormal _ channels_dualByte (channels_range _ _)
      (channels_range _ _) channels_memory (by have := (Fact.out : 2 ^ 36 < p); omega),
    memAlignRomFormal _ channels_memAlignRom,
    memAlignFormal _ channels_memAlignRom channels_dualByte channels_memory
      (by have := (Fact.out : 2 ^ 36 < p); omega) ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding,
      binaryExtensionTableFormal, binaryExtensionTableAir, binaryExtensionFormal, binaryExtensionAir,
      BinaryExtension.lookupByte, BinaryExtension.rangeB0, BinaryExtension.proveOp,
      BinaryExtension.padding, binaryExtensionTable, arithTableFormal, arithTableAir, arithRangeTableFormal, arithRangeTableAir, arithFormal, arithAir,
      Arith.padding, Arith.proveOp, Arith.ltCheck, Arith.lookupTable, Arith.carryChecks,
      Arith.chunkChecks, arithTable, arithRange, memFormal, memAir, Mem.proveAccess, Mem.pullStart,
      Mem.pushEnd,
      mainFormal, mainAir, Main.readRom, Main.assumeOp, Main.loadA, Main.loadB, Main.storeC,
      Main.pullStart, Main.pushEnd,
      Channel.toRaw, Channel.counted, mainContinuation, memory, memoryContinuation, rangeChannel,
      operation, binaryTable, romChannel, dualRangeFormal, dualRangeAir, dualRange,
      memAlignByteFormal, memAlignByteAir, MemAlignByte.loadWord, MemAlignByte.storeWord,
      MemAlignByte.proveByte, memAlignRomFormal, memAlignRomAir, memAlignFormal, memAlignAir,
      MemAlign.rangeRegs, MemAlign.readRom, MemAlign.access, memAlignRom,
      or_imp, forall_and, forall_exists_index, and_imp]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [Main.initialState, Main.finalState, Mem.memoryStart] ++
    (List.range NUM_PUBLIC_OUTPUTS).map publicOutputTerm
  globalArity := by
    simp [Main.initialState, Main.finalState, Mem.memoryStart, publicOutputTerm, Channel.toRaw,
      Channel.counted, mainContinuation, memoryContinuation, operation]
  globalRequirements := by
    intro publics t ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at ht
    rcases ht with (rfl | rfl | rfl) | ⟨i, hi, rfl⟩
    -- the continuation buses only count
    · exact BusTerm.counted_requirements channels_continuation
    · exact BusTerm.counted_requirements channels_continuation
    · exact BusTerm.counted_requirements channels_memoryContinuation
    · -- public output `i`: a `PUBOUT` to index `i` writes it
      have hp := (Fact.out : 2 ^ 36 < p)
      have hi' : i < 32 := hi
      apply BusTerm.proves_requirements channels_operation rfl rfl
      intro _
      simp [operation, publicOutputTerm, System.globalEnv]
      intro _ _ hb0 hb1
      refine ⟨hb0, hb1, (opSpec_iff (by omega) (by simp [modelledOps])).2 ⟨?_, ?_, ?_⟩⟩
      · simp [opResult]
      · simp [opFlag, cmpOps, wOps, divOps, opcodes]
      · intro _
        simp [limbs, publicOutput, val_natCast_of_lt (show i < p by omega), NUM_PUBLIC_OUTPUTS, hi']
  counted := by
    -- Mem, Main, MemAlignByte and MemAlign count the memory bus, Mem and Main the continuation
    -- buses; the
    -- tables, the ROM and the AIRs of operations use none of them, and those that use one count it
    intro a ha bus hbus hused
    simp only [List.flatMap_cons, List.flatMap_nil, rangeTableFormal, binaryTableFormal, romFormal,
      binaryAddFormal, binaryFormal, binaryExtensionTableFormal, binaryExtensionFormal,
      arithTableFormal, arithRangeTableFormal, arithFormal, memFormal, mainFormal,
      dualRangeFormal, memAlignByteFormal, memAlignRomFormal, memAlignFormal, List.nil_append,
      List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at ha hbus
    rcases hbus with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rangeTableAir, binaryTableAir, romAir, binaryAddAir, BinaryAdd.proveAdd,
      BinaryAdd.padding, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding,
      binaryExtensionTableAir, binaryExtensionAir, BinaryExtension.lookupByte,
      BinaryExtension.rangeB0, BinaryExtension.proveOp, BinaryExtension.padding,
      BINARY_EXTENSION_TABLE_BUS_ID,
      arithTableAir, arithRangeTableAir, arithAir, Arith.padding, Arith.proveOp, Arith.ltCheck,
      Arith.lookupTable, Arith.carryChecks, Arith.chunkChecks, ARITH_TABLE_BUS_ID,
      ARITH_RANGE_TABLE_BUS_ID, memAir,
      Mem.proveAccess, Mem.pullStart, Mem.pushEnd, mainAir, Main.assumeOp,
      Main.readRom, Main.loadA, Main.loadB, Main.storeC, Main.pullStart, Main.pushEnd, Air.buses,
      dualRangeAir, memAlignByteAir, MemAlignByte.loadWord, MemAlignByte.storeWord,
      MemAlignByte.proveByte, DUAL_RANGE_BYTE_BUS_ID, memAlignRomAir, memAlignAir,
      MemAlign.rangeRegs, MemAlign.readRom, MemAlign.access, MEMORY_ALIGN_ROM_BUS_ID,
      eq_rangeBusId_false (busId := 1000) (by decide), eq_rangeBusId_false (busId := 10) (by decide),
      eq_rangeBusId_false (busId := 11) (by decide), BINARY_TABLE_BUS_ID, ROM_BUS_ID,
      OPERATION_BUS_ID, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID, MAIN_CONTINUATION_BUS_ID] at hused ⊢
  globalUnitMults := by
    -- every global term has multiplicity `1` or `-1`
    intro publics bus _ x hx _
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, List.map_map, List.mem_map, List.mem_range,
      Function.comp_def] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;>
      simp [BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState, Mem.memoryStart,
        publicOutputTerm]

set_option maxHeartbeats 1000000 in
/-- The ZisK system is ordered. -/
theorem ziskSystem_ordered (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    (ziskSystem (p := p) N M hM prog hprog).Ordered := by
  -- only Arith narrows its requirements, with the arithmetic table, and Main's ledger uses the ROM;
  -- only the tables add requirements to them, and they rely on nothing
  refine ⟨?_, fun ⟨k, hk⟩ bus h => ?_⟩
  swap
  · have hk : k < 20 := by simpa [FormalSystem.system, ziskSystem] using hk
    interval_cases k <;>
      simp [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
        binaryAddFormal, binaryFormal, binaryExtensionTableFormal, binaryExtensionFormal,
        arithTableFormal, arithRangeTableFormal, arithFormal, memFormal, mainFormal,
        dualRangeFormal, memAlignByteFormal, memAlignRomFormal, memAlignFormal] at h
    -- Main's ledger uses the ROM, which only the ROM adds requirements to; MemAlign's its ROM and
    -- the dual byte table, which only they add requirements to
    all_goals
      first | subst h | (rcases h with h | h <;> subst h)
    all_goals
      rintro ⟨k', hk'⟩ h_req
      have hk' : k' < 20 := by simpa [FormalSystem.system, ziskSystem] using hk'
      interval_cases k' <;>
        simp_all [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
          binaryAddFormal, binaryFormal, binaryExtensionTableFormal, binaryExtensionFormal,
          arithTableFormal, arithRangeTableFormal, arithFormal, memFormal, mainFormal,
          dualRangeFormal, memAlignByteFormal, memAlignRomFormal, memAlignFormal, Air.buses,
          dualRangeAir, memAlignRomAir, MEMORY_ALIGN_ROM_BUS_ID,
          rangeTableAir, binaryTableAir, romAir, arithTableAir, arithRangeTableAir,
          binaryExtensionTableAir, ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID,
          BINARY_TABLE_BUS_ID, BINARY_EXTENSION_TABLE_BUS_ID, ROM_BUS_ID, OPERATION_BUS_ID,
          DUAL_RANGE_BYTE_BUS_ID]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req msg h_msg h_req_msg
  have hi : i < 20 := by simpa [FormalSystem.system, ziskSystem] using hi
  have hj : j < 20 := by simpa [FormalSystem.system, ziskSystem] using hj
  -- an AIR comes after every AIR before it
  by_cases hji : j < i
  · exact Fin.mk_lt_mk.2 hji
  exfalso
  -- Arith relies on the comparisons of the operation bus, and adds requirements to its own
  -- operations only
  by_cases h99 : i = 14 ∧ j = 14
  · obtain ⟨rfl, rfl⟩ := h99
    simp only [FormalSystem.formal, ziskSystem, arithFormal, List.getElem_cons_succ,
      List.getElem_cons_zero, List.mem_singleton] at h_req h_msg h_req_msg
    subst h_req
    exact Arith.ltMsgs_disjoint ⟨h_msg, h_req_msg⟩
  clear h_msg h_req_msg
  -- the buses are distinct
  have : ∀ a b, rangeBusId a b ≠ BINARY_TABLE_BUS_ID := fun _ _ => rangeBusId_ne_of_lt (by decide) _ _
  have : ∀ a b, rangeBusId a b ≠ ROM_BUS_ID := fun _ _ => rangeBusId_ne_of_lt (by decide) _ _
  have : ∀ a b, rangeBusId a b ≠ OPERATION_BUS_ID := fun _ _ => rangeBusId_ne_of_lt (by decide) _ _
  have : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide
  have : ∀ a b, rangeBusId a b ≠ ARITH_TABLE_BUS_ID := fun _ _ => rangeBusId_ne_of_lt (by decide) _ _
  have : ∀ a b, rangeBusId a b ≠ ARITH_RANGE_TABLE_BUS_ID := fun _ _ =>
    rangeBusId_ne_of_lt (by decide) _ _
  have : OPERATION_BUS_ID ≠ ARITH_TABLE_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ ARITH_RANGE_TABLE_BUS_ID := by decide
  have : ∀ a b, rangeBusId a b ≠ BINARY_EXTENSION_TABLE_BUS_ID := fun _ _ =>
    rangeBusId_ne_of_lt (by decide) _ _
  have : BINARY_EXTENSION_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ BINARY_EXTENSION_TABLE_BUS_ID := by decide
  have : ∀ a b, OPERATION_BUS_ID ≠ rangeBusId a b := fun a b h =>
    rangeBusId_ne_of_lt (by decide) a b h.symm
  have : ∀ a b, rangeBusId a b ≠ DUAL_RANGE_BYTE_BUS_ID := fun _ _ =>
    rangeBusId_ne_of_lt (by decide) _ _
  have : ∀ a b, rangeBusId a b ≠ MEMORY_ALIGN_ROM_BUS_ID := fun _ _ =>
    rangeBusId_ne_of_lt (by decide) _ _
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ DUAL_RANGE_BYTE_BUS_ID := by decide
  have : DUAL_RANGE_BYTE_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : ∀ a b, MEMORY_ALIGN_ROM_BUS_ID ≠ rangeBusId a b := fun a b h =>
    rangeBusId_ne_of_lt (by decide) a b h.symm
  have : BINARY_TABLE_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : BINARY_EXTENSION_TABLE_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : ARITH_TABLE_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : ARITH_RANGE_TABLE_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : ROM_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ MEMORY_ALIGN_ROM_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ OPERATION_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ ROM_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ BINARY_EXTENSION_TABLE_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ ARITH_TABLE_BUS_ID := by decide
  have : MEMORY_ALIGN_ROM_BUS_ID ≠ ARITH_RANGE_TABLE_BUS_ID := by decide
  -- the AIRs that rely on a bus, and those after them
  interval_cases i <;>
    simp [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
      binaryAddFormal, binaryFormal, binaryExtensionTableFormal, binaryExtensionFormal,
      arithTableFormal, arithRangeTableFormal, arithFormal, memFormal, mainFormal,
      dualRangeFormal, memAlignByteFormal, memAlignRomFormal, memAlignFormal] at h_relied <;>
    interval_cases j <;>
    simp only [FormalSystem.formal, ziskSystem, memAlignRomFormal, memAlignRomAir,
      Air.buses, List.getElem_cons_succ, List.getElem_cons_zero, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at h_req <;>
    simp_all [ziskSystem, binaryAddFormal, binaryFormal,
      binaryExtensionFormal, arithFormal, memFormal, mainFormal, memAlignByteFormal,
      memAlignRomFormal, memAlignFormal, memAlignRomAir, Air.buses]

/-- Mem is the sixteenth AIR. -/
def memIndex (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length :=
  ⟨15, by simp [FormalSystem.system, ziskSystem]⟩

/-- Main is the seventeenth AIR. -/
def mainIndex (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length :=
  ⟨16, by simp [FormalSystem.system, ziskSystem]⟩

/-- MemAlignByte is the eighteenth AIR. -/
def memAlignByteIndex (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length :=
  ⟨17, by simp [FormalSystem.system, ziskSystem]⟩

/-- MemAlign is the last AIR. -/
def memAlignIndex (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length :=
  ⟨19, by simp [FormalSystem.system, ziskSystem]⟩

section
variable {N M : ℕ} {hM : 0 < M} {prog : Program} {hprog : prog.Valid p} {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)}

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_main_spec (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N M hM prog hprog), MainSpec N prog publics inst :=
  ((ziskSystem (p := p) N M hM prog hprog).soundness (ziskSystem_ordered N M hM prog hprog) publics w
    accepts).2.1 (mainIndex N M hM prog hprog)

/-- In every accepted witness, every Mem instance establishes `MemBounds`, `MemRegion` and
`MemLastStep`. -/
theorem ziskSystem_mem_bounds (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (memIndex N M hM prog hprog),
      MemBounds M inst ∧ MemRegion M inst ∧ MemLastStep M inst :=
  ((ziskSystem (p := p) N M hM prog hprog).soundness (ziskSystem_ordered N M hM prog hprog) publics w
    accepts).2.1 (memIndex N M hM prog hprog)

/-- In every accepted witness, on every counted bus, the messages pushed are the messages pulled,
up to order, as the AIRs' ledgers give them. -/
theorem ziskSystem_matched
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) {bus : ℕ}
    (hbus : bus ∈ [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID]) :
    (w.pushed publics bus fun k => ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPushes
        bus publics).Perm
      (w.pulled publics bus fun k => ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPulls
        bus publics) ∧
    ((w.pulled publics bus fun k => ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPulls
        bus publics).length < p) := by
  have hcounted : (ziskSystem (p := p) N M hM prog hprog).countedBuses =
      [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID, MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID,
        MEMORY_BUS_ID, MEMORY_BUS_ID] := rfl
  obtain ⟨h, hlen⟩ := ((ziskSystem (p := p) N M hM prog hprog).soundness
    (ziskSystem_ordered N M hM prog hprog) publics w accepts).2.2 bus (by
      rw [hcounted]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus ⊢
      tauto)
  rw [ZMod.ringChar_zmod_n] at hlen
  exact ⟨h, hlen.resolve_right (Fact.out : p.Prime).ne_zero⟩

end

/-- Mem's ledger: it counts the memory bus and its continuation bus, and pushes and pulls there
what `Mem.pushes` and `Mem.pulls` say. -/
theorem ziskSystem_formal_mem (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    ((ziskSystem (p := p) N M hM prog hprog).formal (memIndex N M hM prog hprog)).countedBuses =
      [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memIndex N M hM prog hprog)).pushes =
      Mem.pushes M ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memIndex N M hM prog hprog)).pulls =
      Mem.pulls M :=
  ⟨rfl, rfl, rfl⟩

/-- Main's ledger: it counts its continuation bus and the memory bus, and pushes and pulls there
what `Main.pushes` and `Main.pulls` say. -/
theorem ziskSystem_formal_main (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) :
    ((ziskSystem (p := p) N M hM prog hprog).formal (mainIndex N M hM prog hprog)).countedBuses =
      [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID] ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (mainIndex N M hM prog hprog)).pushes =
      Main.pushes N ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (mainIndex N M hM prog hprog)).pulls =
      Main.pulls N :=
  ⟨rfl, rfl, rfl⟩

/-- MemAlignByte's ledger: it counts the memory bus, and pushes and pulls there what
`MemAlignByte.pushes` and `MemAlignByte.pulls` say. -/
theorem ziskSystem_formal_memAlignByte (N M : ℕ) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid p) :
    ((ziskSystem (p := p) N M hM prog hprog).formal
        (memAlignByteIndex N M hM prog hprog)).countedBuses = [MEMORY_BUS_ID] ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memAlignByteIndex N M hM prog hprog)).pushes =
      (fun bus _ => MemAlignByte.pushes bus) ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memAlignByteIndex N M hM prog hprog)).pulls =
      (fun bus _ => MemAlignByte.pulls bus) :=
  ⟨rfl, rfl, rfl⟩

/-- MemAlign's ledger: it counts the memory bus, and pushes and pulls there what
`MemAlign.pushes` and `MemAlign.pulls` say. -/
theorem ziskSystem_formal_memAlign (N M : ℕ) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid p) :
    ((ziskSystem (p := p) N M hM prog hprog).formal
        (memAlignIndex N M hM prog hprog)).countedBuses = [MEMORY_BUS_ID] ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memAlignIndex N M hM prog hprog)).pushes =
      MemAlign.pushes ∧
    ((ziskSystem (p := p) N M hM prog hprog).formal (memAlignIndex N M hM prog hprog)).pulls =
      MemAlign.pulls :=
  ⟨rfl, rfl, rfl⟩

/-- Only Mem, Main, MemAlignByte and MemAlign count buses: the tables, the ROMs and the AIRs of
operations have no ledger. -/
theorem ziskSystem_countedBuses_other (N M : ℕ) (hM : 0 < M) (prog : Program)
    (hprog : prog.Valid p) (k : Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length)
    (hk : k ≠ memIndex N M hM prog hprog) (hk' : k ≠ mainIndex N M hM prog hprog)
    (hk'' : k ≠ memAlignByteIndex N M hM prog hprog) (hk''' : k ≠ memAlignIndex N M hM prog hprog) :
    ((ziskSystem (p := p) N M hM prog hprog).formal k).countedBuses = [] := by
  obtain ⟨k, hk9⟩ := k
  have hk9 : k < 20 := by simpa [FormalSystem.system, ziskSystem] using hk9
  interval_cases k
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hk'
    | exact absurd rfl hk''
    | exact absurd rfl hk'''
    | rfl

/-- By their ledgers, the AIRs other than Mem, Main, MemAlignByte and MemAlign push and pull
nothing; Mem nothing on Main's continuation bus, Main nothing on Mem's, and MemAlignByte and
MemAlign nothing off the memory bus. -/
theorem ziskSystem_ledger_eq_nil (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (k : Fin (ziskSystem (p := p) N M hM prog hprog).system.airs.length) {bus : ℕ}
    (hmem : k = memIndex N M hM prog hprog → bus ∉ [MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID])
    (hmain : k = mainIndex N M hM prog hprog → bus ∉ [MAIN_CONTINUATION_BUS_ID, MEMORY_BUS_ID])
    (hbyte : k = memAlignByteIndex N M hM prog hprog → bus ∉ [MEMORY_BUS_ID])
    (halign : k = memAlignIndex N M hM prog hprog → bus ∉ [MEMORY_BUS_ID])
    (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPushes bus publics inst = [] ∧
      ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPulls bus publics inst = [] := by
  have h : bus ∉ ((ziskSystem (p := p) N M hM prog hprog).formal k).countedBuses := by
    by_cases hk : k = memIndex N M hM prog hprog
    · rw [hk, (ziskSystem_formal_mem N M hM prog hprog).1]
      exact hmem hk
    by_cases hk' : k = mainIndex N M hM prog hprog
    · rw [hk', (ziskSystem_formal_main N M hM prog hprog).1]
      exact hmain hk'
    by_cases hk'' : k = memAlignByteIndex N M hM prog hprog
    · rw [hk'', (ziskSystem_formal_memAlignByte N M hM prog hprog).1]
      exact hbyte hk''
    by_cases hk''' : k = memAlignIndex N M hM prog hprog
    · rw [hk''', (ziskSystem_formal_memAlign N M hM prog hprog).1]
      exact halign hk'''
    rw [ziskSystem_countedBuses_other N M hM prog hprog k hk hk' hk'' hk''']
    simp
  exact ⟨FormalAir.ledgerPushes_of_not_mem _ h publics inst,
    FormalAir.ledgerPulls_of_not_mem _ h publics inst⟩

/-! ## Every public output is pulled -/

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
theorem globalBalance_publicOutput (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) {i : ℕ} (hi : i < NUM_PUBLIC_OUTPUTS) :
    balanceOf (((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions
        publics).filter (·.busId = OPERATION_BUS_ID))
      ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg = 1 := by
  -- the global terms on the operation bus are the public outputs
  have hfilter : ((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions
      publics).filter (·.busId = OPERATION_BUS_ID) =
      (List.range NUM_PUBLIC_OUTPUTS).map fun j => (publicOutputTerm j).eval (System.globalEnv publics) 0 := by
    simp [FormalSystem.system, ziskSystem, System.globalInteractions, Main.initialState, Main.finalState,
      Mem.memoryStart, List.filter_map, Function.comp_def, BusTerm.eval, publicOutputTerm,
      MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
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
/-- Every public output is pulled: if the verifier accepts with public inputs `publics`, then for
every index `i < NUM_PUBLIC_OUTPUTS`, some row of a Main instance runs a `PUBOUT` with operands
`i` and the public output `i`.

The global term of output `i` pushes it once on the operation bus, so for the bus to balance
something else must carry the same message. It can only be a Main row that runs a `PUBOUT`.
`Zisk.Correct` places that row in the run. -/
theorem ziskSystem_outputs_pulled (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ i < NUM_PUBLIC_OUTPUTS, ∃ inst ∈ w.instances (mainIndex N M hM prog hprog), ∃ j < N,
      extVal inst j = 1 ∧ opVal inst j = (OP_PUBOUT : ZMod p) ∧
      limbs (aVal inst j 0) (aVal inst j 1) = i ∧
      limbs (bVal inst j 0) (bVal inst j 1) = publicOutput publics i := by
  intro i hi
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < 32 := hi
  have sound := (ziskSystem (p := p) N M hM prog hprog).soundness
    (ziskSystem_ordered N M hM prog hprog) publics w accepts
  -- the guarantees of every instance, from those of the system
  have guar : ∀ k, ∀ inst ∈ w.instances k, ∀ buses : List ℕ,
      ((ziskSystem (p := p) N M hM prog hprog).system.airs[k]).Guarantees
        (channels prog) buses publics inst := by
    intro k inst hinst buses y hy _ _
    exact sound.1 y (System.Witness.mem_interactions.2 (.inr ⟨k, inst, hinst, hy⟩))
  -- the operation bus balances, and the global terms carry output `i` once: an instance carries it
  have hbal := (accepts.2 OPERATION_BUS_ID).2
    ((publicOutputTerm i).eval (System.globalEnv publics) 0).msg
  rw [System.Witness.interactions, List.filter_append] at hbal
  obtain ⟨x, hx, hxmsg, hxmult⟩ :=
    exists_of_balance_one hbal (globalBalance_publicOutput N M hM prog hprog publics hi)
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
  have hk9 : k < 20 := by simpa [FormalSystem.system, ziskSystem] using hk
  have hr : ∀ a b, ((5000 : ℕ) = rangeBusId a b) = False :=
    fun a b => eq_false fun h => rangeBusId_ne_operation a b h.symm
  interval_cases k
  -- the tables, the ROM and Mem are on other buses
  all_goals try (
    have := Air.bus_mem_buses hx
    simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, binaryTableFormal,
      binaryTableAir, binaryExtensionTableFormal, binaryExtensionTableAir, arithTableFormal,
      arithTableAir, arithRangeTableFormal, arithRangeTableAir, romFormal, romAir, memFormal,
      memAir, Mem.proveAccess, Mem.pullStart, Mem.pushEnd, Air.buses, dualRangeFormal,
      dualRangeAir, memAlignByteFormal, memAlignByteAir, MemAlignByte.loadWord,
      MemAlignByte.storeWord, MemAlignByte.proveByte, DUAL_RANGE_BYTE_BUS_ID,
      memAlignRomFormal, memAlignRomAir, memAlignFormal, memAlignAir, MemAlign.rangeRegs,
      MemAlign.readRom, MemAlign.access, MEMORY_ALIGN_ROM_BUS_ID,
      hxbus, hr, OPERATION_BUS_ID, ROM_BUS_ID, BINARY_TABLE_BUS_ID, BINARY_EXTENSION_TABLE_BUS_ID,
      ARITH_TABLE_BUS_ID,
      ARITH_RANGE_TABLE_BUS_ID, MEMORY_BUS_ID, MEMORY_CONTINUATION_BUS_ID] at this; done)
  · -- BinaryAdd carries additions only
    rw [show (ziskSystem (p := p) N M hM prog hprog).system.airs[(⟨11, hk⟩ : Fin _)] = binaryAddAir by
      simp [FormalSystem.system, ziskSystem, binaryAddFormal]] at hx
    have hadd := hpub_ne OP_ADD (by simp [OP_ADD]) (by simp [OP_ADD, OP_PUBOUT])
    obtain ⟨t, ht, ⟨-, r, -, rfl⟩ | ⟨-, rfl⟩⟩ := Air.mem_interactions_terms hx <;>
    · simp only [binaryAddAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [BusTerm.eval, BinaryAdd.proveAdd, BinaryAdd.padding] at hxbus hm0 <;>
        exact (hadd hm0).elim
  · -- Binary carries the table's operations only: by its lookups, its op code is one of them
    rw [show (ziskSystem (p := p) N M hM prog hprog).system.airs[(⟨12, hk⟩ : Fin _)] = binaryAir by
      simp [FormalSystem.system, ziskSystem, binaryFormal]] at hx
    have hgB : binaryAir.Guarantees (channels prog) [BINARY_TABLE_BUS_ID] publics inst :=
      guar ⟨12, hk⟩ inst hinst _
    have hcB : binaryAir.ConstraintsHold publics inst := by
      have := accepts.1 ⟨12, hk⟩ inst hinst
      simpa [FormalSystem.system, ziskSystem, binaryFormal] using this
    have hadd := hpub_ne OP_ADD (by simp [OP_ADD]) (by simp [OP_ADD, OP_PUBOUT])
    obtain ⟨t, ht, ⟨hscope, r, hr, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
    · simp only [binaryAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Binary.lookupTable, BINARY_TABLE_BUS_ID, OPERATION_BUS_ID] at hxbus; done)
      · -- the operation push: its op code `b_op + 0x10·mode32` is not `PUBOUT`
        have hne := binaryAir_row_op channels_binaryTable (by omega) hcB hgB hr
        have r0 : rowAt binaryAir.N r 0 = r := rowAt_zero hr
        simp [BusTerm.eval, Binary.proveOp, Binary.bOp, Binary.mode32, Air.env] at hm0
        rw [r0] at hm0
        rw [hm0, val_natCast_of_lt (by simp [OP_PUBOUT]; omega)] at hne
        exact (hne rfl).elim
      · simp [Binary.padding] at hscope
    · simp only [binaryAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp [Binary.lookupTable, Binary.proveOp] at hscope
      · -- the padding is `0 + 0`
        simp [BusTerm.eval, Binary.padding] at hm0
        exact (hadd hm0).elim
  · -- Binary Extension carries the table's operations only: by its lookups, its op code is one of
    -- them
    rw [show (ziskSystem (p := p) N M hM prog hprog).system.airs[(⟨13, hk⟩ : Fin _)] =
        binaryExtensionAir by
      simp [FormalSystem.system, ziskSystem, binaryExtensionFormal]] at hx
    have hgE : binaryExtensionAir.Guarantees (channels prog) [BINARY_EXTENSION_TABLE_BUS_ID]
      publics inst :=
      guar ⟨13, hk⟩ inst hinst _
    have hsext := hpub_ne OP_SIGNEXTEND_B (by simp [OP_SIGNEXTEND_B])
      (by simp [OP_SIGNEXTEND_B, OP_PUBOUT])
    obtain ⟨t, ht, ⟨hscope, r, hr, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
    · simp only [binaryExtensionAir, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨j, -, rfl⟩ | rfl | rfl | rfl
      all_goals try (simp [BinaryExtension.rangeB0, rangeBusId_ne_operation] at hxbus; done)
      all_goals try (simp [BinaryExtension.lookupByte, BINARY_EXTENSION_TABLE_BUS_ID,
        OPERATION_BUS_ID] at hxbus; done)
      · -- the operation push: its op code is the row's `op`, one of the table's
        have hop := (binaryExtensionAir_row_lookups channels_binaryExtensionTable hgE (by simp)
          hr 0 (by norm_num)).1
        have r0 : rowAt binaryExtensionAir.N r 0 = r := rowAt_zero hr
        simp [BusTerm.eval, BinaryExtension.proveOp, BinaryExtension.op, Air.env] at hm0
        rw [r0] at hm0
        rw [hm0, val_natCast_of_lt (by simp [OP_PUBOUT]; omega)] at hop
        exact absurd hop (by decide)
      · simp [BinaryExtension.padding] at hscope
    · simp only [binaryExtensionAir, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ⟨j, -, rfl⟩ | rfl | rfl | rfl
      all_goals try simp [BinaryExtension.lookupByte, BinaryExtension.rangeB0,
        BinaryExtension.proveOp] at hscope
      · -- the padding is `SIGNEXTEND_B(0, 0)`
        simp [BusTerm.eval, BinaryExtension.padding] at hm0
        exact (hsext hm0).elim
  · -- Arith carries multiplications, divisions and comparisons only: by its lookup, the op code of
    -- its push is one of the first two, and the comparison it pulls is chosen by its signs
    rw [show (ziskSystem (p := p) N M hM prog hprog).system.airs[(⟨14, hk⟩ : Fin _)] = arithAir by
      simp [FormalSystem.system, ziskSystem, arithFormal]] at hx
    have hgA : arithAir.Guarantees (channels prog) [ARITH_TABLE_BUS_ID] publics inst :=
      guar ⟨14, hk⟩ inst hinst _
    have hcA : arithAir.ConstraintsHold publics inst := by
      have := accepts.1 ⟨14, hk⟩ inst hinst
      simpa [FormalSystem.system, ziskSystem, arithFormal] using this
    have hmulu := hpub_ne OP_MULU (by simp [OP_MULU]) (by simp [OP_MULU, OP_PUBOUT])
    obtain ⟨t, ht, ⟨hscope, r, hr, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
    · simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, Arith.carryChecks,
        Arith.chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
        or_assoc] at ht
      rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [Arith.lookupTable, ARITH_TABLE_BUS_ID, ARITH_RANGE_TABLE_BUS_ID,
        OPERATION_BUS_ID] at hxbus; done)
      · simp [Arith.padding] at hscope
      · -- the operation push: its op code is the row's `op`, one of Arith's by the table
        have g := arithTableLookup_guarantees channels_arithTable
          (Air.guarantees_of_rowTerm hgA (t := Arith.lookupTable)
            (by simp [Air.rowTerms, arithAir, Arith.lookupTable])
            (by simp [Arith.lookupTable]) hr)
        have hop := Arith.arithOp_ne_pubout (Arith.op_mem_of_row g)
        simp [BusTerm.eval, Arith.proveOp, Arith.op] at hm0
        simp only [Arith.op, Expr.eval_witness, Air.env_witness, Air.env_N] at hop
        rw [hm0, val_natCast_of_lt (by simp [OP_PUBOUT]; omega)] at hop
        exact (hop rfl).elim
      · -- the remainder check: a comparison
        have r0 : rowAt arithAir.N r 0 = r := rowAt_zero hr
        have bool (e : Expr) (he : Arith.boolean e ∈ arithAir.constraints) :
            e.eval (arithAir.env publics inst) r = 0 ∨
              e.eval (arithAir.env publics inst) r = 1 := by
          have h := hcA _ he r hr
          simp only [Arith.boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one] at h
          rcases mul_eq_zero.1 h with h | h
          · exact .inl h
          · exact .inr (sub_eq_zero.1 h).symm
        have bNr := bool Arith.nr (by simp [arithAir])
        have bNb := bool Arith.nb (by simp [arithAir])
        simp only [Arith.nr, Arith.nb, Expr.eval_witness, Air.env_witness, Air.env_N, r0] at bNr bNb
        have hcmp := Arith.cmpOp_ltMsgs (nr := (inst.witness 38 r).val)
          (nb := (inst.witness 24 r).val)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmp
        have e0 : (Arith.ltCheck.eval (arithAir.env publics inst) r).msg[0]? =
            some (Arith.ltOp.eval (arithAir.env publics inst) r) := by
          simp [Arith.ltCheck, BusTerm.eval]
        have hopE : Arith.ltOp.eval (arithAir.env publics inst) r =
            ((Arith.cmpOp (inst.witness 38 r).val (inst.witness 24 r).val : ℕ) : ZMod p) := by
          simp only [Arith.ltOp, Arith.nr, Arith.nb, Expr.eval_add, Expr.eval_mul, Expr.eval_sub,
            Expr.eval_one, Expr.eval_const, Expr.eval_witness, Air.env_witness, Air.env_N, r0,
            Int.cast_natCast]
          exact Arith.ltOp_eval bNr bNb
        rw [e0, hopE, Option.some.injEq] at hm0
        rcases hcmp with h | h | h | h <;> rw [h] at hm0 <;>
          exact (hpub_ne _ (by simp [opcodes]) (by simp [opcodes]) hm0).elim
    · simp only [arithAir, List.cons_append, List.mem_cons, List.mem_append, Arith.carryChecks,
        Arith.chunkChecks, List.mem_map, List.mem_range, List.not_mem_nil, or_false, false_or,
        or_assoc] at ht
      rcases ht with rfl | rfl | rfl | ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try simp [Arith.proveOp, Arith.ltCheck, Arith.lookupTable] at hscope
      · -- the padding is `0 * 0`
        simp [BusTerm.eval, Arith.padding] at hm0
        exact (hmulu hm0).elim
  · -- Main: a row that runs `PUBOUT` to index `i`
    rw [show (ziskSystem (p := p) N M hM prog hprog).system.airs[(⟨16, hk⟩ : Fin _)] = (mainAir N) by
      simp [FormalSystem.system, ziskSystem, mainFormal]] at hx
    obtain ⟨j, hj, rfl⟩ := mainAir_mem_operation hx hxbus
    -- the row pulls `[PUBOUT, i, 0, output_i, output_i, 0]`
    have hj' : j < (mainAir N).N := hj
    simp [BusTerm.eval, assumeOp, BusKind.sign, isExternalOp, Air.eval_witness_cur _ _ hj'] at hxmult
    simp [BusTerm.eval, assumeOp, publicOutputTerm, System.globalEnv, Main.op, Main.a, Main.b,
      Main.c, Main.flag, Air.eval_witness_cur _ _ hj'] at hxmsg
    obtain ⟨hop, ha0, ha1, hb0, hb1, -⟩ := hxmsg
    have hsel := assumeOp_sel (accepts.1 _ inst hinst) hj
    simp [assumeOp, isExternalOp, Air.eval_witness_cur _ _ hj'] at hsel
    exact ⟨inst, hinst, j, hj, hsel.resolve_left hxmult, hop,
      by simp [limbs, aVal, ha0, ha1, val_natCast_of_lt (show i < p by omega)],
      by simp [publicOutput, bVal, hb0, hb1]⟩

end Zisk
