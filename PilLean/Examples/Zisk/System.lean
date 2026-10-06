import PilLean.Security.System
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Zisk.Airs.BinaryTable
import PilLean.Examples.Zisk.Airs.BinaryAdd
import PilLean.Examples.Zisk.Airs.Binary
import PilLean.Examples.Zisk.Airs.Rom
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
* the ROM of a program with `size` steps, on the ROM bus;
* `Main` (simplified), with `N` rows, which runs the program: it reads each step's operation
  from the ROM and assumes it on the operation bus.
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
  Guarantees _ := True

/-- Every range bus means its range (`withRanges`); the operation bus means `operation`, the
binary table bus `binaryTable`, and the ROM bus the ROM of `program`, which has `size` steps. -/
def channel (program : ℕ → ℕ) (size : ℕ) : ℕ → Channel (ZMod p) :=
  withRanges fun busId =>
    if busId = OPERATION_BUS_ID then operation
    else if busId = BINARY_TABLE_BUS_ID then binaryTable
    else if busId = ROM_BUS_ID then romChannel program size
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

end

@[simp] theorem binaryTable_ne_operation : BINARY_TABLE_BUS_ID ≠ OPERATION_BUS_ID := by decide

@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

/-! ## The system -/

/-- Providers first: the tables and the ROM, then the AIRs that prove operations, then Main with
`N` rows. The ROM holds `program`, which has `size ≤ 2³²` steps. Every proof must instantiate
Main. -/
def ziskSystem (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) :
    FormalSystem (ZMod p) where
  channels := channels program size
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryTableFormal _ channels_binaryTable (by have := (Fact.out : 2 ^ 36 < p); omega),
    romFormal program size _ channels_rom (by have := (Fact.out : 2 ^ 36 < p); omega),
    binaryAddFormal _ channels_operation (channels_range _ _),
    binaryFormal _ channels_operation channels_binaryTable,
    mainFormal N program size _ channels_operation (channels_range _ _) channels_rom ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, binaryTableFormal, binaryTableAir,
      romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.padding, BinaryAdd.proveAdd,
      binaryFormal, binaryAir, Binary.lookup, Binary.proveOp, Binary.padding, mainFormal, mainAir,
      Main.readRom, Main.assumeOp, Main.a, Main.b, Channel.toRaw, rangeChannel, operation,
      binaryTable, romChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  required := [5]

/-- On the range bus, the binary table bus and the ROM bus, the tables come first; on the
operation bus, BinaryAdd and Binary come before Main. -/
theorem ziskSystem_ordered (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) :
    (ziskSystem (p := p) N program size hsize).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 6 := by simpa [FormalSystem.system, ziskSystem] using hi
  have hj : j < 6 := by simpa [FormalSystem.system, ziskSystem] using hj
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, ziskSystem, rangeTableFormal, binaryTableFormal, romFormal,
      binaryAddFormal, binaryFormal, mainFormal, Air.buses, rangeTableAir, binaryTableAir, romAir]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-- Main is the last AIR. -/
def mainIndex (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) :
    Fin (ziskSystem (p := p) N program size hsize).system.airs.length :=
  ⟨5, by simp [FormalSystem.system, ziskSystem]⟩

/-- In every accepted witness, every Main instance establishes `MainSpec`. -/
theorem ziskSystem_sound (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N program size hsize), MainSpec N program size inst :=
  ((ziskSystem (p := p) N program size hsize).soundness (ziskSystem_ordered N program size hsize)
    publics w accepts).2 (mainIndex N program size hsize)

open Main in
/-- A Main row that asks for an addition gets the sum of its operands modulo 2⁶⁴. -/
theorem ziskSystem_add (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_ADD : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      (limbs (aVal inst i 0) (aVal inst i 1) + limbs (bVal inst i 0) (bVal inst i 1)) % 2 ^ 64 := by
  have h := ((ziskSystem_sound N program size hsize publics w accepts inst h_inst).rows i hi).2.2
  rwa [h_op, opSpec_add] at h

open Main in
/-- A Main row that asks for a xor gets the bitwise xor of its operands. -/
theorem ziskSystem_xor (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_XOR : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) ^^^ limbs (bVal inst i 0) (bVal inst i 1) := by
  have h := ((ziskSystem_sound N program size hsize publics w accepts inst h_inst).rows i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_xor (by simp [OP_XOR]; omega)] at h

open Main in
/-- A Main row that asks for an and gets the bitwise and of its operands. -/
theorem ziskSystem_and (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize))
    {i : ℕ} (hi : i < N) (h_op : opVal inst i = (OP_AND : ZMod p)) :
    limbs (cVal inst i 0) (cVal inst i 1) =
      limbs (aVal inst i 0) (aVal inst i 1) &&& limbs (bVal inst i 0) (bVal inst i 1) := by
  have h := ((ziskSystem_sound N program size hsize publics w accepts inst h_inst).rows i hi).2.2
  have hp := (Fact.out : 2 ^ 36 < p)
  rwa [h_op, opSpec_and (by simp [OP_XOR]; omega)] at h

open Main in
/-- The chain at work: a Main row that asks for an addition gets the sum of the results of the
two rows before it. With additions on every row, the results form a Fibonacci sequence modulo
2⁶⁴. -/
theorem ziskSystem_fib (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w)
    {inst : Instance (ZMod p)} (h_inst : inst ∈ w.instances (mainIndex N program size hsize))
    {i : ℕ} (hi : i + 2 < N) (h_op : opVal inst (i + 2) = (OP_ADD : ZMod p)) :
    limbs (cVal inst (i + 2) 0) (cVal inst (i + 2) 1) =
      (limbs (cVal inst i 0) (cVal inst i 1) +
        limbs (cVal inst (i + 1) 0) (cVal inst (i + 1) 1)) % 2 ^ 64 := by
  have spec := ziskSystem_sound N program size hsize publics w accepts inst h_inst
  have h := ziskSystem_add N program size hsize publics w accepts h_inst hi h_op
  -- row i + 2 takes its operands from row i + 1, which took its `b` from row i
  obtain ⟨ha0, hb0⟩ := spec.chain (i + 1) hi 0 (by omega)
  obtain ⟨ha1, hb1⟩ := spec.chain (i + 1) hi 1 (by omega)
  obtain ⟨-, hb0'⟩ := spec.chain i (by omega) 0 (by omega)
  obtain ⟨-, hb1'⟩ := spec.chain i (by omega) 1 (by omega)
  rw [h, ha0, ha1, hb0, hb1, hb0', hb1']

/-! ## The statement about public inputs -/

/-- Running `program` from inputs `a`, `b`: the operands of step `i`. Step `i` computes
`c = (program i)(a, b)` and passes `(b, c)` on as the operands of step `i + 1`. -/
def operands (program : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | i + 1 => ((operands program a b i).2,
      opResult (program i) (operands program a b i).1 (operands program a b i).2)

/-- The result of step `i` of `program` run from inputs `a`, `b`. -/
def run (program : ℕ → ℕ) (a b i : ℕ) : ℕ := (operands program a b (i + 1)).2

open Main in
/-- The system proves what the program computes: if the verifier accepts with public inputs
`a_in = (publics 0, publics 1)`, `b_in = (publics 2, publics 3)` and
`c_out = (publics 4, publics 5)`, then `c_out` is the result of running the first `N` steps of
`program` from `a_in`, `b_in`. The program is fixed and known to the verifier; it may only use
the operations modelled so far. -/
theorem ziskSystem_correct (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hN : 0 < N) (hNp : N ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N program size hsize).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize).system.Accepts publics w) :
    limbs (publics 4) (publics 5) =
      run program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3)) (N - 1) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  -- the verifier checked that Main has an instance, and that it sees these public inputs
  obtain ⟨inst, h_inst⟩ := List.exists_mem_of_ne_nil _
    (accepts.2.2.2 (mainIndex N program size hsize)
      (by simp [mainIndex, FormalSystem.system, ziskSystem]))
  have hpub : inst.publics = publics := accepts.2.2.1 _ inst h_inst
  subst hpub
  have spec := ziskSystem_sound N program size hsize _ w accepts inst h_inst
  -- the program counter on row i is i
  have hpc : ∀ i, i < N → pcVal inst i = (i : ZMod p) := by
    intro i
    induction i with
    | zero => intro hi; simpa using spec.pcStart hi
    | succ i ih =>
      intro hi
      rw [spec.pcStep i hi, ih (by omega)]
      push_cast
      ring
  -- so row i runs step i of the program
  have hops : ∀ i, i < N → i < size ∧ opVal inst i = (program i : ZMod p) := by
    intro i hi
    obtain ⟨hlt, hop⟩ := spec.ops i hi
    rw [hpc i hi, val_natCast_of_lt (by omega)] at hlt hop
    exact ⟨hlt, hop⟩
  have step (i : ℕ) (hi : i < N) := spec.step hi (hops i hi).2 (hprog i (hops i hi).1)
  -- row by row, the operands follow the program, from the public inputs
  have rows : ∀ i, i < N →
      (limbs (aVal inst i 0) (aVal inst i 1), limbs (bVal inst i 0) (bVal inst i 1)) =
        operands program (limbs (inst.publics 0) (inst.publics 1))
          (limbs (inst.publics 2) (inst.publics 3)) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨ha0, hb0⟩ := spec.inputs hi 0 (by omega)
      obtain ⟨ha1, hb1⟩ := spec.inputs hi 1 (by omega)
      simp [operands, ha0, ha1, hb0, hb1]
    | succ i ih =>
      intro hi
      obtain ⟨ha0, hb0⟩ := spec.chain i hi 0 (by omega)
      obtain ⟨ha1, hb1⟩ := spec.chain i hi 1 (by omega)
      rw [operands, ← ih (by omega), ha0, ha1, hb0, hb1, step i (by omega)]
  -- and the last row's result is the public output
  obtain c0 := spec.output hN 0 (by omega)
  obtain c1 := spec.output hN 1 (by omega)
  simp only [Nat.add_zero, show 4 + 1 = 5 from rfl] at c0 c1
  rw [← c0, ← c1, step (N - 1) (by omega), run, show N - 1 + 1 = (N - 1) + 1 from rfl, operands,
    ← rows (N - 1) (by omega)]

end PilLean.Examples.Zisk
