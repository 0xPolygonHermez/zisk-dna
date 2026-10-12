import PilLean.Security.System
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Zisk.Airs.BinaryTable
import PilLean.Examples.Zisk.Airs.BinaryAdd
import PilLean.Examples.Zisk.Airs.Binary
import PilLean.Examples.Zisk.Airs.Rom
import PilLean.Examples.Zisk.Airs.Main

/-!
# The ZisK system

Where the pieces are assembled: the channel assignment, the AIRs in order, the global terms,
and the soundness of the whole system. Each AIR lives in its own file under `Airs/` and is
proved sound for any channel assignment that gives its buses their meanings; this file fixes
one assignment and checks it.

Over `ZMod p` for a prime `p > 2³⁶`, the system is

* the std range table for `[0, 2¹⁶ - 1]`, on its range bus;
* the binary table (xor and and), on the binary table bus;
* the ROM of a program with `size` steps, on the ROM bus;
* `BinaryAdd`, which proves `OP_ADD` operations on the operation bus;
* `Binary` (xor and and), which proves `OP_XOR` and `OP_AND` operations, checking bytes
  against the binary table;
* `Main` (simplified), with `N` rows per instance, which runs the program in segments: each
  instance reads its steps' operations from the ROM, assumes them on the operation bus, and
  passes the state on to the next instance on Main's state bus;
* two global terms on Main's state bus: the initial state, built from the public inputs, and the
  final state after the program's `size` steps, which carries the public output.

The prover may use any number of Main instances. The public output is the result of the last
step of the last one: it is the only push that can match the final state.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Channels -/

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Guarantees _ _ := True

/-- Every range bus means its range (`withRanges`); the operation bus means `operation`, the
binary table bus `binaryTable`, the ROM bus the ROM of `program`, which has `size` steps, and the
Main's state bus the reachable states of the run of `program` from the public inputs
`a_in = (publics 0, publics 1)`, `b_in = (publics 2, publics 3)`. -/
def channel (program : ℕ → ℕ) (size : ℕ) : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else if busId = ROM_BUS_ID then romChannel program size
    else if busId = MAIN_STATE_BUS_ID then mainStateChannel program
    else unused

def channels (program : ℕ → ℕ) (size : ℕ) : Channels (ZMod p) :=
  fun busId => (channel program size busId).toRaw

section
omit [Fact (2 ^ 36 < p)]
variable {program : ℕ → ℕ} {size : ℕ}

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) program size (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] theorem channels_operation :
    channels (p := p) program size OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] theorem channels_binaryTable :
    channels (p := p) program size BINARY_TABLE_BUS_ID = binaryTable.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show BINARY_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide]

@[simp] theorem channels_rom :
    channels (p := p) program size ROM_BUS_ID = (romChannel program size).toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show ROM_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show ROM_BUS_ID ≠ OPERATION_BUS_ID by decide, show ROM_BUS_ID ≠ BINARY_TABLE_BUS_ID by decide]

@[simp] theorem channels_mainState :
    channels (p := p) program size MAIN_STATE_BUS_ID = (mainStateChannel program).toRaw := by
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

/-- The push of the initial state: the run starts at step 0, from the public inputs
`a_in = (publics 0, publics 1)` and `b_in = (publics 2, publics 3)`. -/
def initialState : BusTerm :=
  { kind := .proves, busId := MAIN_STATE_BUS_ID,
    msg := [.const 0, .pub 0, .pub 1, .pub 2, .pub 3] }

/-- The pull of the final state: the run ends after the program's `size` steps, with operands
`prev_out = (publics 6, publics 7)` and `c_out = (publics 4, publics 5)`, the results of its
last two steps. -/
def finalState (size : ℕ) : BusTerm :=
  { kind := .assumes, busId := MAIN_STATE_BUS_ID,
    msg := [.const size, .pub 6, .pub 7, .pub 4, .pub 5] }

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Main with
`N` rows per instance. The ROM holds `program`, which has `size ≤ 2³²` steps, each one of the
operations modelled so far. -/
def ziskSystem (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND) :
    FormalSystem (ZMod p) where
  channels := channels program size
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryTableFormal _ channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    romFormal program size _ channels_rom (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryAddFormal _ channels_operation (channels_range _ _),
    binaryFormal _ channels_operation channels_binaryTable
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    mainFormal N program size _ channels_operation (channels_range _ _) channels_rom
      channels_mainState hsize hprog ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp, Binary.padding, mainFormal, mainAir,
      Main.readRom, Main.assumeOp, Main.pullStart, Main.pushEnd, Main.a, Main.b, Channel.toRaw,
      rangeChannel, operation, binaryTable, romChannel, mainStateChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [initialState, finalState size]
  globalArity := by
    simp [initialState, finalState, Channel.toRaw, mainStateChannel]
  globalRequirements := by
    intro publics t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · -- the initial state is reachable: no step has been run
      show Interaction.Requirements (channels program size MAIN_STATE_BUS_ID) _ _
      rw [channels_mainState]
      intro _ _ _
      simp only [BusTerm.eval, initialState, mainStateChannel, Interaction.msgVector,
        System.globalEnv]
      show (limbs (publics 0) (publics 1), limbs (publics 2) (publics 3)) =
        operands program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3))
          (((0 : ℤ) : ZMod p)).val
      rw [Int.cast_zero, ZMod.val_zero]
      rfl
    · -- the final state is a pull
      show Interaction.Requirements (channels program size MAIN_STATE_BUS_ID) _ _
      rw [channels_mainState]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign, finalState] at hne

/-- On the range bus, the binary table bus and the ROM bus, the tables come first; on the
operation bus, BinaryAdd and Binary come before Main; Main's state bus is its own state bus. -/
theorem ziskSystem_ordered (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND) :
    (ziskSystem (p := p) N program size hsize hprog).Ordered := by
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
def mainIndex (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND) :
    Fin (ziskSystem (p := p) N program size hsize hprog).system.airs.length :=
  ⟨5, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_sound (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N program size hsize hprog), MainSpec N program size inst :=
  ((ziskSystem (p := p) N program size hsize hprog).soundness
    (ziskSystem_ordered N program size hsize hprog) publics w accepts).2
    (mainIndex N program size hsize hprog)

open Main in
/-- A Main row that asks for an addition gets the sum of its operands modulo 2⁶⁴. -/
theorem ziskSystem_add (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize hprog))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_ADD : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      (limbs (aVal inst i 0) (aVal inst i 1) + limbs (bVal inst i 0) (bVal inst i 1)) % 2 ^ 64 := by
  have h :=
    ((ziskSystem_sound N program size hsize hprog publics w accepts inst h_inst).rows i hi).2.2
  rwa [h_op, opSpec_add] at h

open Main in
/-- A Main row that asks for a xor gets the bitwise xor of its operands. -/
theorem ziskSystem_xor (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize hprog))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_XOR : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) ^^^ limbs (bVal inst i 0) (bVal inst i 1) := by
  have h :=
    ((ziskSystem_sound N program size hsize hprog publics w accepts inst h_inst).rows i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_xor (by simp [OP_XOR]; omega)] at h

open Main in
/-- A Main row that asks for an and gets the bitwise and of its operands. -/
theorem ziskSystem_and (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize hprog))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_AND : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) &&& limbs (bVal inst i 0) (bVal inst i 1) := by
  have h :=
    ((ziskSystem_sound N program size hsize hprog publics w accepts inst h_inst).rows i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_and (by simp [OP_XOR]; omega)] at h

open Main in
/-- The chain at work: a Main row that asks for an addition gets the sum of the results of the
two rows before it. With additions on every row, the results form a Fibonacci sequence modulo
2⁶⁴. -/
theorem ziskSystem_fib (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize hprog))
    {i : ℕ} (hi : i + 2 < N) (h_op : opVal inst (i + 2) = (OP_ADD : ZMod p)) :
    limbs (cVal inst (i + 2) 0) (cVal inst (i + 2) 1) =
      (limbs (cVal inst i 0) (cVal inst i 1) +
        limbs (cVal inst (i + 1) 0) (cVal inst (i + 1) 1)) % 2 ^ 64 := by
  have spec := ziskSystem_sound N program size hsize hprog publics w accepts inst h_inst
  have h := ziskSystem_add N program size hsize hprog publics w accepts h_inst hi h_op
  -- row i + 2 takes its operands from row i + 1, which took its `b` from row i
  obtain ⟨ha0, hb0⟩ := spec.chain (i + 1) hi 0 (by omega)
  obtain ⟨ha1, hb1⟩ := spec.chain (i + 1) hi 1 (by omega)
  obtain ⟨-, hb0'⟩ := spec.chain i (by omega) 0 (by omega)
  obtain ⟨-, hb1'⟩ := spec.chain i (by omega) 1 (by omega)
  rw [h, ha0, ha1, hb0, hb1, hb0', hb1']

/-! ## The statement about public inputs -/

/-- The system proves what the program computes: if the verifier accepts with public inputs
`a_in = (publics 0, publics 1)`, `b_in = (publics 2, publics 3)` and
`c_out = (publics 4, publics 5)`, then `c_out` is the result of running the whole program, all
its `size` steps, from `a_in`, `b_in`. This holds however many Main instances the prover used.
The program is fixed and known to the verifier; it may only use the operations modelled so
far. -/
theorem ziskSystem_correct (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (hs : 0 < size) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w) :
    limbs (publics 4) (publics 5) =
      run program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3)) (size - 1) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  -- the final state is pulled by a global term, so it gets its guarantee: it is reachable
  have g := ((ziskSystem (p := p) N program size hsize hprog).soundness
    (ziskSystem_ordered N program size hsize hprog) publics w accepts).1
    ((finalState size).eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨finalState size, by simp [FormalSystem.system, ziskSystem], rfl⟩)))
  change Interaction.Guarantees (channels program size MAIN_STATE_BUS_ID) _ _ at g
  rw [channels_mainState] at g
  simp [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, mainStateChannel,
    finalState, Interaction.msgVector, Interaction.SameSize, System.globalEnv, Reachable,
    ZMod.val_natCast, Nat.mod_eq_of_lt (show size < p by omega)] at g
  -- and the second operand of the state after the last step is that step's result
  rw [run, Nat.sub_add_cancel hs, ← g]

end PilLean.Examples.Zisk
