import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PilLean.Utils.ByteRuns
import Zisk.ISA.Program

/-!
# The Machine

What “the program ran” means, the role of ZisK's ISA specification.
A state is the program counter, the result `c` of the last instruction, and the memory.
A step runs the instruction at `pc`, on operands that are its immediates, words of
memory, the 8 bytes from a byte address, little-endian (`load8`), or `c`, may store its result as
such a word (`store8`), and moves to the next instruction. The run starts at `BOOT_ADDR` with
`c = 0`, and a memory that holds its input in the input data's region and is zero elsewhere
(`State.boot`).

A run writes the public outputs, at any of its steps, possibly more than once. Every
write must agree with the public inputs (`OutputsAgree`), and every public output must be written
by some step (`WritesOutput`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

section
variable {p : ℕ}

/-! ## Where the Run Starts and Ends -/

/-- The address of the first instruction. -/
def BOOT_ADDR : ℕ := 0x1000

/-- The address the run ends at. -/
def END_PC_ADDR : ℕ := 0x1004

/-- The number of bits of a step of the run. -/
def MAX_STEP_BITS : ℕ := 36

/-- The most steps a run can take. -/
def MAX_STEPS : ℕ := 2 ^ MAX_STEP_BITS

/-! ## The Memory Map

ZisK's memory has three regions: the input data, which the program only reads; the ROM, which
holds its instructions and its read-only data; and the RAM, which it reads and writes. Each is held
by a memory machine of its own, and an access outside them has no machine to prove it. -/

/-- The first byte of the input data. -/
def INPUT_ADDR : ℕ := 0x1000_0000

/-- The bytes of the input data: 2 GB. -/
def MAX_INPUT_SIZE : ℕ := 0x8000_0000

/-- The first byte of the ROM: its first instruction. -/
def ROM_ADDR : ℕ := 0x9000_0000

/-- The bytes of the ROM: 128 MB. -/
def ROM_SIZE : ℕ := 0x0800_0000

/-- The first byte of the RAM. -/
def RAM_ADDR : ℕ := 0xA000_0000

/-- The bytes of the RAM: 512 MB. -/
def RAM_SIZE : ℕ := 0x2000_0000

/-- The state of the machine. -/
@[ext] structure State (p : ℕ) where
  /-- The program counter: the address of the next instruction to run. -/
  pc : ZMod p
  /-- The result of the last instruction run. -/
  c : ℕ
  /-- The memory, byte by byte: the byte at each byte address. -/
  mem : ℕ → ℕ

/-- The number of the `w` bytes of `mem` from the byte address `a`, little-endian. -/
def loadN (mem : ℕ → ℕ) (a w : ℕ) : ℕ := ∑ k ∈ Finset.range w, mem (a + k) * 256 ^ k

/-- `mem` with the low `w` bytes of `v` written from the byte address `a`, little-endian. -/
def storeN (mem : ℕ → ℕ) (a v w : ℕ) : ℕ → ℕ :=
  fun x => if a ≤ x ∧ x < a + w then v / 256 ^ (x - a) % 256 else mem x

/-- The word of the 8 bytes of `mem` from the byte address `a`, little-endian. -/
def load8 (mem : ℕ → ℕ) (a : ℕ) : ℕ := loadN mem a 8

/-- `mem` with the word `v` written to the 8 bytes from the byte address `a`, little-endian. -/
def store8 (mem : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ := storeN mem a v 8

/-- Storing `w` bytes keeps every byte a byte. -/
lemma storeN_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v w x : ℕ) : storeN mem a v w x < 256 := by
  unfold storeN
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact h x

/-- A word of bytes is below `2⁶⁴`. -/
lemma load8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) : load8 mem a < 2 ^ 64 := by
  rw [load8, loadN, ← bytesN_eq_sum (fun k => mem (a + k)) 8]
  exact bytesN_lt fun k _ => h _

/-- Storing a word keeps every byte a byte. -/
lemma store8_lt {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a v x : ℕ) : store8 mem a v x < 256 :=
  storeN_lt h a v 8 x

/-- The word just stored is read back. -/
lemma load8_store8_self (mem : ℕ → ℕ) (a : ℕ) {v : ℕ} (hv : v < 2 ^ 64) :
    load8 (store8 mem a v) a = v := by
  have e : load8 (store8 mem a v) a = bytesN (fun k => v / 256 ^ k % 256) 8 := by
    rw [load8, loadN, bytesN_eq_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [store8, storeN, ite_eq_left (show a ≤ a + k ∧ a + k < a + 8 by omega), Nat.add_sub_cancel_left]
  rw [e, bytesN_bytes, Nat.mod_eq_of_lt (by norm_num; omega)]

/-- A word stored elsewhere leaves the word at `b` alone. -/
lemma load8_store8_of_disjoint (mem : ℕ → ℕ) {a b : ℕ} (v : ℕ) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    load8 (store8 mem a v) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [store8, storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + 8) by omega)]

/-- A value stored elsewhere leaves the word at `b` alone. -/
lemma load8_storeN_of_disjoint (mem : ℕ → ℕ) {a b w : ℕ} (v : ℕ) (h : a + w ≤ b ∨ b + 8 ≤ a) :
    load8 (storeN mem a v w) b = load8 mem b := by
  unfold load8 loadN
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [storeN, ite_eq_right (show ¬ (a ≤ b + k ∧ b + k < a + w) by omega)]

/-- The word of bytes from `a` as `bytesN`. -/
lemma load8_eq_bytesN (mem : ℕ → ℕ) (a : ℕ) : load8 mem a = bytesN (fun k => mem (a + k)) 8 := by
  rw [load8, loadN, bytesN_eq_sum]

/-- Byte `o` of the word from `a` is the byte at `a + o`. -/
lemma load8_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o : ℕ} (ho : o < 8) :
    load8 mem a / 256 ^ o % 256 = mem (a + o) := by
  rw [load8_eq_bytesN]
  have := bytesN_window (x := fun k => mem (a + k)) (n := 8) (o := o) (w := 1)
    (fun k _ => h _) (by omega)
  simpa [bytesN, Nat.add_assoc] using this

/-- Storing the byte `c` at `a + o` changes the word from `a` by its byte `o`. -/
lemma load8_storeN_byte {mem : ℕ → ℕ} (h : ∀ x, mem x < 256) (a : ℕ) {o c : ℕ} (ho : o < 8)
    (hc : c < 256) :
    load8 (storeN mem (a + o) c 1) a + load8 mem a / 256 ^ o % 256 * 256 ^ o =
      load8 mem a + c * 256 ^ o := by
  rw [load8_eq_bytesN, load8_eq_bytesN]
  have := bytesN_replace (x := fun k => mem (a + k)) (y := fun k => storeN mem (a + o) c 1 (a + k))
    (n := 8) (o := o) (w := 1) (fun k _ => h _) (by omega) (by
      intro k _ hk
      simp only [storeN]
      rw [ite_eq_right (show ¬ (a + o ≤ a + k ∧ a + k < a + o + 1) by omega)])
  rw [pow_one] at this
  rw [this]
  congr 2
  simp [bytesN, storeN, Nat.mod_eq_of_lt hc]

/-! ## A Step -/

/-- The memory the run starts with. -/
def inputMem (input : ℕ → ℕ) : ℕ → ℕ :=
  fun a => if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + MAX_INPUT_SIZE then input a else 0

/-- Where the run starts. -/
def State.boot (input : ℕ → ℕ) : State p := ⟨(BOOT_ADDR : ZMod p), 0, inputMem input⟩

/-- The source of operand `a`. -/
def Instr.srcA (ins : Instr) (c : ℕ) (mem : ℕ → ℕ) : ℕ :=
  if ins.aSrcImm then ins.aImm else if ins.aSrcMem then load8 mem (ins.aImm % 2 ^ 32) else c

/-- The byte address `a + offset` of an indirect access, from the operand `a`. -/
def indAddr (a : ℕ) (offset : ℤ) : ℕ := ((a : ℤ) + offset).toNat

/-- The source of operand `b`. -/
def Instr.srcB (ins : Instr) (a c : ℕ) (mem : ℕ → ℕ) : ℕ :=
  if ins.bSrcImm then ins.bImm else if ins.bSrcMem then load8 mem (ins.bImm % 2 ^ 32)
  else if ins.bSrcInd then loadN mem (indAddr a ins.bIndOffset) ins.indWidth else c

/-- The result of the instruction. -/
def Instr.result (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opResult ins.op a b else if ins.op = OP_FLAG then 0 else b

/-- The flag of the instruction. -/
def Instr.flag (ins : Instr) (a b : ℕ) : ℕ :=
  if ins.external then opFlag ins.op a b else if ins.op = OP_FLAG then 1 else 0

/-- The memory after the instruction stores its result `c`, if it does. -/
def Instr.store (ins : Instr) (a : ℕ) (mem : ℕ → ℕ) (c : ℕ) : ℕ → ℕ :=
  if ins.storeMem then store8 mem ins.storeOffset c
  else if ins.storeInd then storeN mem (indAddr a ins.storeIndOffset) c ins.indWidth else mem

/-- The next program counter. -/
def nextPc (ins : Instr) (pc : ZMod p) (c flag : ℕ) : ZMod p :=
  (ins.setPc.toNat : ZMod p) * (((c % 2 ^ 32 : ℕ) : ZMod p) + (ins.jmp1 : ZMod p)) +
    (1 - (ins.setPc.toNat : ZMod p)) * (pc + (ins.jmp2 : ZMod p)) +
    (flag : ZMod p) * ((ins.jmp1 : ZMod p) - (ins.jmp2 : ZMod p))

/-- One step: run the instruction at `pc` on its operands, store its result if it does, and move to
the next instruction with its result. -/
def State.step (prog : Program) (s : State p) : State p :=
  let ins := prog.at s.pc
  let a := ins.srcA s.c s.mem
  let b := ins.srcB a s.c s.mem
  let c := ins.result a b
  ⟨nextPc ins s.pc c (ins.flag a b), c, ins.store a s.mem c⟩

/-! ## Public Outputs -/

/-- The step from `s` writes only the public outputs the public inputs hold: if it runs a
`PUBOUT`, its index is below `NUM_PUBLIC_OUTPUTS` and its value is that public output. -/
def State.OutputAgrees (prog : Program) (publics : ℕ → ZMod p) (s : State p) : Prop :=
  (prog.at s.pc).external = true →
    OpPublic publics (prog.at s.pc).op ((prog.at s.pc).srcA s.c s.mem)
      ((prog.at s.pc).srcB ((prog.at s.pc).srcA s.c s.mem) s.c s.mem)

/-- The first `n` steps of the run of `prog` write only the public outputs the public inputs
hold. -/
def OutputsAgree (prog : Program) (publics : ℕ → ZMod p) (input : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ k < n, ((State.step prog)^[k] (State.boot input)).OutputAgrees prog publics

/-- Step `k` of the run of `prog` on the input `input` writes the value `v` to public output
`i`. -/
def WritesOutput (prog : Program) (input : ℕ → ℕ) (k i v : ℕ) : Prop :=
  ∃ s : State p, (State.step prog)^[k] (State.boot input) = s ∧
    (prog.at s.pc).external = true ∧ (prog.at s.pc).op = OP_PUBOUT ∧
    (prog.at s.pc).srcA s.c s.mem = i ∧
    (prog.at s.pc).srcB ((prog.at s.pc).srcA s.c s.mem) s.c s.mem = v

end

end Zisk
