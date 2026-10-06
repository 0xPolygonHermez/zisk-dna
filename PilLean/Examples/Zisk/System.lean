import PilLean.Security.System
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Zisk.Airs.BinaryTable
import PilLean.Examples.Zisk.Airs.BinaryAdd
import PilLean.Examples.Zisk.Airs.Binary
import PilLean.Examples.Zisk.Airs.Main

/-!
# The ZisK system

Where the pieces are assembled: the channel assignment, the AIRs in order, and the soundness
of the whole system. Each AIR lives in its own file under `Airs/` and is proved sound for any
channel assignment that gives its buses their meanings; this file fixes one assignment and
checks it.

Over `ZMod p` for a prime `p > 2³⁶`, the system is

* the std range table for `[0, 2¹⁶ - 1]`, on its range bus;
* the binary table (xor and and), on the binary table bus;
* `BinaryAdd`, which proves `OP_ADD` operations on the operation bus;
* `Binary` (xor and and), which proves `OP_XOR` and `OP_AND` operations, checking bytes
  against the binary table;
* `Main` (simplified), with `N` rows, which assumes operations.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Channels -/

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Guarantees _ := True

/-- Every range bus means its range (`withRanges`); the operation bus means `operation` and
the binary table bus `binaryTable`. -/
def channel : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else unused

def channels : Channels (ZMod p) := fun busId => (channel busId).toRaw

omit [Fact (2 ^ 36 < p)] in
@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

omit [Fact (2 ^ 36 < p)] in
@[simp] theorem channels_operation : channels (p := p) OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

omit [Fact (2 ^ 36 < p)] in
@[simp] theorem channels_binaryTable : channels (p := p) BINARY_TABLE_BUS_ID = binaryTable.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show BINARY_TABLE_BUS_ID < RANGE_BUS_ID_BASE by decide),
    show BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID by decide]

@[simp] theorem binaryTable_ne_operation : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide

@[simp] theorem operation_ne_binaryTable : OPERATION_BUS_ID ≠ BINARY_TABLE_BUS_ID := by decide

@[simp] theorem rangeBusId_ne_binaryTable (min max : ℕ) : rangeBusId min max ≠ BINARY_TABLE_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

@[simp] theorem binaryTable_ne_rangeBusId (min max : ℕ) : BINARY_TABLE_BUS_ID ≠ rangeBusId min max :=
  (rangeBusId_ne_binaryTable min max).symm

@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

@[simp] theorem operation_ne_rangeBusId (min max : ℕ) : OPERATION_BUS_ID ≠ rangeBusId min max :=
  (rangeBusId_ne_operation min max).symm

/-! ## The system -/

/-- Providers first: the tables, then the AIRs that prove operations, then Main with `N`
rows. -/
def ziskSystem (N : ℕ) : FormalSystem (ZMod p) where
  channels := channels
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) channels (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryTableFormal channels channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryAddFormal channels channels_operation (channels_range _ _),
    binaryFormal channels channels_operation channels_binaryTable,
    mainFormal N channels channels_operation (channels_range _ _) ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd, binaryFormal,
      binaryAir, Binary.lookup, Binary.proveOp, Binary.padding, mainFormal, mainAir, Main.assumeOp,
      Main.a, Main.b, Channel.toRaw, rangeChannel, operation, binaryTable]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal

/-- On the range bus and the binary table bus, the tables come first; on the operation bus,
BinaryAdd and Binary come before Main. -/
theorem ziskSystem_ordered (N : ℕ) : (ziskSystem (p := p) N).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 5 := by simpa [FormalSystem.system, ziskSystem] using hi
  have hj : j < 5 := by simpa [FormalSystem.system, ziskSystem] using hj
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal,
      binaryAddFormal, binaryFormal, mainFormal, Air.buses, rangeTableAir, binaryTableAir]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-- Main is the last AIR. -/
def mainIndex (N : ℕ) : Fin (ziskSystem (p := p) N).system.airs.length :=
  ⟨4, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every row of every Main instance gets what `OpSpec` says
about the operation it asked for. -/
theorem ziskSystem_sound (N : ℕ) (w : (ziskSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N).system.Accepts w) :
    ∀ inst ∈ w.instances (mainIndex N), mainSpec N inst :=
  ((ziskSystem (p := p) N).soundness (ziskSystem_ordered N) w accepts).2 (mainIndex N)

open Main in
/-- A Main row that asks for an addition gets the sum of its operands modulo 2⁶⁴. -/
theorem ziskSystem_add (N : ℕ) (w : (ziskSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N).system.Accepts w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N)) {i : ℕ} (hi : i < N)
    (h_op : opVal inst i = (OP_ADD : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      (limbs (aVal inst i 0) (aVal inst i 1) + limbs (bVal inst i 0) (bVal inst i 1)) % 2 ^ 64 := by
  have h := ((ziskSystem_sound N w accepts inst h_inst).1 i hi).2.2
  rwa [h_op, opSpec_add] at h

open Main in
/-- A Main row that asks for a xor gets the bitwise xor of its operands. -/
theorem ziskSystem_xor (N : ℕ) (w : (ziskSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N).system.Accepts w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N)) {i : ℕ} (hi : i < N)
    (h_op : opVal inst i = (OP_XOR : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) ^^^ limbs (bVal inst i 0) (bVal inst i 1) := by
  have h := ((ziskSystem_sound N w accepts inst h_inst).1 i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_xor (by simp [OP_XOR]; omega)] at h

open Main in
/-- A Main row that asks for an and gets the bitwise and of its operands. -/
theorem ziskSystem_and (N : ℕ) (w : (ziskSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N).system.Accepts w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N)) {i : ℕ} (hi : i < N)
    (h_op : opVal inst i = (OP_AND : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) &&& limbs (bVal inst i 0) (bVal inst i 1) := by
  have h := ((ziskSystem_sound N w accepts inst h_inst).1 i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_and (by simp [OP_XOR]; omega)] at h

open Main in
/-- The chain at work: a Main row that asks for an addition gets the sum of the results of the
two rows before it. With additions on every row, the results form a Fibonacci sequence modulo
2⁶⁴. -/
theorem ziskSystem_fib (N : ℕ) (w : (ziskSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N).system.Accepts w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N)) {i : ℕ}
    (hi : i + 2 < N) (h_op : opVal inst (i + 2) = (OP_ADD : ZMod p)) :
    limbs (cVal inst (i + 2) 0) (cVal inst (i + 2) 1) =
      (limbs (cVal inst i 0) (cVal inst i 1) +
        limbs (cVal inst (i + 1) 0) (cVal inst (i + 1) 1)) % 2 ^ 64 := by
  have spec := ziskSystem_sound N w accepts inst h_inst
  have h := ziskSystem_add N w accepts h_inst hi h_op
  -- row i + 2 takes its operands from row i + 1, which took its `b` from row i
  obtain ⟨ha0, hb0⟩ := spec.2 (i + 1) hi 0 (by omega)
  obtain ⟨ha1, hb1⟩ := spec.2 (i + 1) hi 1 (by omega)
  obtain ⟨-, hb0'⟩ := spec.2 i (by omega) 0 (by omega)
  obtain ⟨-, hb1'⟩ := spec.2 i (by omega) 1 (by omega)
  rw [h, ha0, ha1, hb0, hb1, hb0', hb1']

end PilLean.Examples.Zisk
