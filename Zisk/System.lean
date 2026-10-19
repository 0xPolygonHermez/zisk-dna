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
  in segments: each instance reads its instructions from the ROM, assumes their operations on the
  operation bus, follows their jumps, and passes the state on to the next instance on Main's
  state bus;
* two global terms on Main's state bus: the initial state at `BOOT_ADDR`, built from the public
  inputs, and the final state at `END_PC_ADDR` after `steps` steps, which carries the public
  output.

The prover may use any number of Main instances. The public output is the result of the last
step of the last one: it is the only push that can match the final state.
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
states of the run of `prog` from `BOOT_ADDR` with the public inputs
`a_in = (publics 0, publics 1)`, `b_in = (publics 2, publics 3)`. -/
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

/-- The push of the initial state: the run starts at step 0 at `BOOT_ADDR`, with operands the
public inputs `a_in = (publics 0, publics 1)` and `b_in = (publics 2, publics 3)`. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_STATE_BUS_ID,
    msg := [.const 0, .const BOOT_ADDR, .pub 0, .pub 1, .pub 2, .pub 3] }

/-- The pull of the final state: after `steps` steps the run is at `END_PC_ADDR`, with operands
`prev_out = (publics 6, publics 7)` and `c_out = (publics 4, publics 5)`, the results of its
last two steps. -/
def finalState (steps : ℕ) : BusTerm :=
  { kind := .assumes, busId := MAIN_STATE_BUS_ID,
    msg := [.const steps, .const END_PC_ADDR, .pub 6, .pub 7, .pub 4, .pub 5] }

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Main with
`N ≤ 2¹⁹` rows per instance. The ROM holds `prog`: instructions at distinct addresses, each one
of the operations modelled so far. The run ends after `steps` steps. -/
def ziskSystem (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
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
      channels_mainState haddr hprog hN ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding, mainFormal, mainAir,
      Main.readRom, Main.assumeOp, Main.pullStart, Main.pushEnd, Main.a, Main.b, Channel.toRaw,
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
      simp [mainStateChannel, initialState, Reachable, System.globalEnv]
    · -- the final state is a pull
      exact BusTerm.assumes_requirements channels_mainState rfl (by simp [finalState])

-- `simp_all` over the 36 pairs of AIRs carries the program's hypotheses along: twice the default
-- budget is enough
set_option maxHeartbeats 400000 in
/-- On the range bus, the binary table bus and the ROM bus, the tables come first; on the
operation bus, BinaryAdd and Binary come before Main; Main's state bus is its own state bus. -/
theorem ziskSystem_ordered (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19) :
    (ziskSystem (p := p) N prog steps haddr hprog hN).Ordered := by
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
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19) :
    Fin (ziskSystem (p := p) N prog steps haddr hprog hN).system.airs.length :=
  ⟨5, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_sound (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N prog steps haddr hprog hN), MainSpec N prog inst :=
  ((ziskSystem (p := p) N prog steps haddr hprog hN).soundness
    (ziskSystem_ordered N prog steps haddr hprog hN) publics w accepts).2
    (mainIndex N prog steps haddr hprog hN)

open Main in
/-- A Main row that asks for an addition gets the sum of its operands modulo 2⁶⁴. -/
theorem ziskSystem_add (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N prog steps haddr hprog hN))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_ADD : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      (limbs (aVal inst i 0) (aVal inst i 1) + limbs (bVal inst i 0) (bVal inst i 1)) % 2 ^ 64 := by
  have h :=
    ((ziskSystem_sound N prog steps haddr hprog hN publics w accepts inst h_inst).rows i hi).2.2.1
  rwa [h_op, opSpec_add] at h

open Main in
/-- A Main row that asks for a xor gets the bitwise xor of its operands. -/
theorem ziskSystem_xor (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N prog steps haddr hprog hN))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_XOR : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) ^^^ limbs (bVal inst i 0) (bVal inst i 1) := by
  have h :=
    ((ziskSystem_sound N prog steps haddr hprog hN publics w accepts inst h_inst).rows i hi).2.2.1
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_xor (by simp [OP_XOR]; omega)] at h

open Main in
/-- A Main row that asks for an and gets the bitwise and of its operands. -/
theorem ziskSystem_and (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N prog steps haddr hprog hN))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_AND : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) &&& limbs (bVal inst i 0) (bVal inst i 1) := by
  have h :=
    ((ziskSystem_sound N prog steps haddr hprog hN publics w accepts inst h_inst).rows i hi).2.2.1
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_and (by simp [OP_XOR]; omega)] at h

open Main in
/-- The chain at work: a Main row that asks for an addition gets the sum of the results of the
two rows before it. With additions on every row, the results form a Fibonacci sequence modulo
2⁶⁴. -/
theorem ziskSystem_fib (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N prog steps haddr hprog hN))
    {i : ℕ} (hi : i + 2 < N) (h_op : opVal inst (i + 2) = (OP_ADD : ZMod p)) :
    limbs (cVal inst (i + 2) 0) (cVal inst (i + 2) 1) =
      (limbs (cVal inst i 0) (cVal inst i 1) +
        limbs (cVal inst (i + 1) 0) (cVal inst (i + 1) 1)) % 2 ^ 64 := by
  have spec := ziskSystem_sound N prog steps haddr hprog hN publics w accepts inst h_inst
  have h := ziskSystem_add N prog steps haddr hprog hN publics w accepts h_inst hi h_op
  -- row i + 2 takes its operands from row i + 1, which took its `b` from row i
  obtain ⟨ha0, hb0⟩ := spec.chain (i + 1) hi 0 (by omega)
  obtain ⟨ha1, hb1⟩ := spec.chain (i + 1) hi 1 (by omega)
  obtain ⟨-, hb0'⟩ := spec.chain i (by omega) 0 (by omega)
  obtain ⟨-, hb1'⟩ := spec.chain i (by omega) 1 (by omega)
  rw [h, ha0, ha1, hb0, hb1, hb0', hb1']

/-! ## The statement about public inputs -/

/-- The system proves what the program does: if the verifier accepts with public inputs
`a_in = (publics 0, publics 1)`, `b_in = (publics 2, publics 3)`,
`c_out = (publics 4, publics 5)` and `prev_out = (publics 6, publics 7)`, then running the program
from `BOOT_ADDR` with operands `a_in`, `b_in` for `steps` steps reaches `END_PC_ADDR`, with
operands `prev_out`, `c_out`. The control flow is ZisK's: jumps, branches and computed jumps. This
holds however many Main instances the prover used. The program is fixed and known to the
verifier; it may only use the operations modelled so far. -/
theorem ziskSystem_correct (N : ℕ) (prog : Program) (steps : ℕ)
    (haddr : ∀ r < prog.size, ∀ s < prog.size, (prog.addr r : ZMod p) = prog.addr s → r = s)
    (hprog : ∀ r < prog.size, (prog.instr r).op = OP_ADD ∨ (prog.instr r).op = OP_XOR ∨
      (prog.instr r).op = OP_AND)
    (hN : N ≤ 2 ^ 19)
    (hsteps : steps ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N prog steps haddr hprog hN).system.Accepts publics w) :
    (State.step prog)^[steps] ⟨(BOOT_ADDR : ZMod p), limbs (publics 0) (publics 1),
        limbs (publics 2) (publics 3)⟩ =
      ⟨(END_PC_ADDR : ZMod p), limbs (publics 6) (publics 7), limbs (publics 4) (publics 5)⟩ := by
  have hp := (Fact.out : 2 ^ 36 < p)
  -- the final state is pulled by a global term, so it gets its guarantee: it is reachable
  have g := ((ziskSystem (p := p) N prog steps haddr hprog hN).soundness
    (ziskSystem_ordered N prog steps haddr hprog hN) publics w accepts).1
    ((finalState steps).eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨finalState steps, by simp [FormalSystem.system, ziskSystem], rfl⟩)))
  have g := BusTerm.assumes_guarantees channels_mainState rfl (by simp [finalState]) rfl g
  simpa [mainStateChannel, finalState, Reachable, System.globalEnv, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show steps < p by omega)] using g

end Zisk
