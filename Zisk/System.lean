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

* the std range table for `[0, 2¹⁶ - 1]`, on its range bus;
* the binary table (xor and and), on the binary table bus;
* the ROM of a program, its instructions at their addresses, on the ROM bus;
* `BinaryAdd`, which proves `OP_ADD` operations on the operation bus;
* `Binary` (xor and and), which proves `OP_XOR` and `OP_AND` operations, checking bytes
  against the binary table;
* `Main` (simplified), with `N` rows per instance and ZisK's control flow, which runs the program
  in segments: each instance reads its instructions from the ROM, takes their operands from
  immediates or the previous result, assumes their external operations on the operation bus,
  follows their jumps, and passes the state on to the next instance on Main's state bus;
* two global terms on Main's state bus: the initial state at `BOOT_ADDR` with `c = 0`, and the
  final state at `END_PC_ADDR` after `steps` steps, whose result is the public output
  `c_out = (publics 0, publics 1)`.

The prover may use any number of Main instances. The public output is the result of the last
step of the last one: it is the only push that can match the final state. (In ZisK the final
result is 0 too, and public outputs go through the operation bus.)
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
binary table bus `binaryTable`, the ROM bus the ROM of `prog`, and Main's state bus the reachable
states of the run of `prog` from `BOOT_ADDR` with `c = 0`. -/
def channel (prog : Program) : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else if busId = ROM_BUS_ID then romChannel prog
    else if busId = MAIN_STATE_BUS_ID then mainStateChannel prog
    else unused

def channels (prog : Program) : Channels (ZMod p) :=
  fun busId => (channel prog busId).toRaw

section
omit [Fact (2 ^ 36 < p)]
variable {prog : Program}

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) prog (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] theorem channels_operation :
    channels (p := p) prog OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] theorem channels_binaryTable :
    channels (p := p) prog BINARY_TABLE_BUS_ID = binaryTable.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show BINARY_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide]

@[simp] theorem channels_rom :
    channels (p := p) prog ROM_BUS_ID = (romChannel prog).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show ROM_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ROM_BUS_ID ≠ OPERATION_BUS_ID by decide, show ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide]

@[simp] theorem channels_mainState :
    channels (p := p) prog MAIN_STATE_BUS_ID = (mainStateChannel prog).toRaw := by
  simp [channels, channel,
    withRanges_of_lt _ (show MAIN_STATE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show MAIN_STATE_BUS_ID ≠ OPERATION_BUS_ID by decide,
    show MAIN_STATE_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide,
    show MAIN_STATE_BUS_ID ≠ ROM_BUS_ID by decide]

end

@[simp] theorem binaryTable_ne_operation : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide

@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

/-! ## The global terms -/

/-- The push of the initial state. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_STATE_BUS_ID,
    msg := [.const 0, .const BOOT_ADDR, .const 0, .const 0] }

/-- The pull of the final state. -/
def finalState (steps : ℕ) : BusTerm :=
  { kind := .assumes, busId := MAIN_STATE_BUS_ID,
    msg := [.const steps, .const END_PC_ADDR, .pub 0, .pub 1] }

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Main with
`N ≤ 2¹⁹` rows per instance. The ROM holds `prog`, a valid program: instructions at distinct
addresses, each an internal operation or an external one modelled so far. The run ends after
`steps` steps. -/
def ziskSystem (N : ℕ) (prog : Program) (steps : ℕ)
    (hprog : prog.Valid p)
    (hN : N ≤ 2 ^ 19) :
    FormalSystem (ZMod p) where
  channels := channels prog
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryTableFormal _ channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    romFormal prog _ channels_rom,
    binaryAddFormal _ channels_operation (channels_range _ _),
    binaryFormal _ channels_operation channels_binaryTable
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    mainFormal N prog _ channels_operation (channels_range _ _) channels_rom
      channels_mainState hprog hN ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding, mainFormal, mainAir,
      Main.readRom, Main.assumeOp, Main.pullStart, Main.pushEnd, Channel.toRaw,
      rangeChannel, operation, binaryTable, romChannel, mainStateChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [initialState, finalState steps]
  globalArity := by
    simp [initialState, finalState, Channel.toRaw, mainStateChannel]
  globalRequirements := by
    intro publics t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · -- the initial state is reachable: no step has been run
      apply BusTerm.proves_requirements channels_mainState rfl rfl
      intro _
      simp [mainStateChannel, initialState, Reachable, System.globalEnv, limbs]
    · -- the final state is a pull
      exact BusTerm.assumes_requirements channels_mainState rfl (by simp [finalState])

/-- On the range bus, the binary table bus and the ROM bus, the tables come first; on the
operation bus, BinaryAdd and Binary come before Main; Main's state bus is its own state bus. -/
theorem ziskSystem_ordered (N : ℕ) (prog : Program) (steps : ℕ)
    (hprog : prog.Valid p)
    (hN : N ≤ 2 ^ 19) :
    (ziskSystem (p := p) N prog steps hprog hN).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 6 := by simpa [FormalSystem.system, ziskSystem] using hi
  have hj : j < 6 := by simpa [FormalSystem.system, ziskSystem] using hj
  -- the buses are distinct
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ BINARY_TABLE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ ROM_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ MAIN_STATE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  have : BINARY_TABLE_BUS_ID ≠ ROM_BUS_ID := by decide
  have : BINARY_TABLE_BUS_ID ≠ MAIN_STATE_BUS_ID := by decide
  have : ROM_BUS_ID ≠ MAIN_STATE_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ ROM_BUS_ID := by decide
  have : OPERATION_BUS_ID ≠ MAIN_STATE_BUS_ID := by decide
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
      binaryAddFormal, binaryFormal, mainFormal, Air.buses, rangeTableAir, binaryTableAir, romAir]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-- Main is the last AIR. -/
def mainIndex (N : ℕ) (prog : Program) (steps : ℕ)
    (hprog : prog.Valid p)
    (hN : N ≤ 2 ^ 19) :
    Fin (ziskSystem (p := p) N prog steps hprog hN).system.airs.length :=
  ⟨5, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_sound (N : ℕ) (prog : Program) (steps : ℕ)
    (hprog : prog.Valid p)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps hprog hN).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N prog steps hprog hN), MainSpec N prog inst :=
  ((ziskSystem (p := p) N prog steps hprog hN).soundness
    (ziskSystem_ordered N prog steps hprog hN) publics w accepts).2
    (mainIndex N prog steps hprog hN)

/-! ## The statement about public inputs -/

/-- The system proves what the program does: if the verifier accepts with public output
`c_out = (publics 0, publics 1)`, then running the program from `BOOT_ADDR` with `c = 0` for
`steps` steps reaches `END_PC_ADDR`, with result `c_out`. The control flow is ZisK's: jumps,
branches and computed jumps; the operands are ZisK's: immediates or the previous result. This
holds however many Main instances the prover used. The program is fixed and known to the
verifier; it may only use the operations modelled so far. -/
theorem ziskSystem_correct (N : ℕ) (prog : Program) (steps : ℕ)
    (hprog : prog.Valid p)
    (hN : N ≤ 2 ^ 19)
    (hsteps : steps ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps hprog hN).system.Accepts publics w) :
    (State.step prog)^[steps] ⟨(BOOT_ADDR : ZMod p), 0⟩ =
      ⟨(END_PC_ADDR : ZMod p), limbs (publics 0) (publics 1)⟩ := by
  have hp := (Fact.out : 2 ^ 36 < p)
  -- the final state is pulled by a global term, so it gets its guarantee: it is reachable
  have g := ((ziskSystem (p := p) N prog steps hprog hN).soundness
    (ziskSystem_ordered N prog steps hprog hN) publics w accepts).1
    ((finalState steps).eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨finalState steps, by simp [FormalSystem.system, ziskSystem], rfl⟩)))
  have g := BusTerm.assumes_guarantees channels_mainState rfl (by simp [finalState]) rfl g
  simpa [mainStateChannel, finalState, Reachable, System.globalEnv, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show steps < p by omega)] using g.2.2

end Zisk
