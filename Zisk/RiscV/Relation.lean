import Zisk.ISA.Bios
import Zisk.RiscV.Transpile
import Zisk.RiscV.SailExec
import Zisk.RiscV.SailDecode
import Zisk.Programs.Run

/-!
# RISC-V Programs and ZisK's Runs of Them

The definitions the end-to-end theorem (`Zisk/RiscV/Statement.lean`) is stated with, and the facts
about them that are proved: what a RISC-V program is (`RvProgram`), what it means for a ZisK program
to be its transpilation (`Translates`), how a state of the RISC-V machine and one of ZisK's run are
related (`Related`), what the machine keeps along a run (`RvInv`), and what the theorem assumes a
program does not do (`Breaks`).
-/

open PilLean

namespace Zisk.RiscV

/-! ## The RISC-V Program -/

/-- A RISC-V program as ZisK loads it. -/
structure RvProgram where
  /-- The instruction word at each address of the code, none elsewhere. -/
  code : ℕ → Option ℕ
  /-- Where the program starts. -/
  entry : ℕ
  /-- The byte at each address, 0 where the program has none. -/
  data : ℕ → ℕ
  /-- The code is in memory: each word is the four bytes at its address. -/
  code_in_data : ∀ a w, code a = some w → loadN data a 4 = w
  /-- The code is in the ROM, at 4-aligned addresses. -/
  code_in_rom : ∀ a w, code a = some w → ROM_ADDR ≤ a ∧ a + 4 ≤ ROM_ADDR + ROM_SIZE ∧ a % 4 = 0
  /-- The program starts at an instruction. -/
  entry_code : ∃ w, code entry = some w

/-- The return address the BIOS gives the program. -/
def RA0 : BitVec 64 := BitVec.ofNat 64 BIOS_RETURN_ADDR

/-- The memory `P` starts with on the input `input`. -/
def RvProgram.mem0 (P : RvProgram) (input : ℕ → ℕ) : ℕ → BitVec 8 := fun a =>
  BitVec.ofNat 8 (if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + MAX_INPUT_SIZE then input a else P.data a)

/-- The ZisK program `prog` is the transpilation of `P`. -/
structure Translates (P : RvProgram) (prog : Program) : Prop where
  /-- Each instruction of `P` is translated in `prog`. -/
  code : ∀ a w, P.code a = some w →
    ∃ ia l, transpile w a ia = some l ∧ ∀ e ∈ l, prog.atNat e.1 = e.2
  /-- `prog` starts its memory with `P`'s bytes. -/
  data : ∀ a, prog.dataByte a = P.data a
  /-- `prog` holds ZisK's BIOS, which calls `P`'s entry. -/
  bios : ∀ e ∈ bios P.entry, prog.atNat e.1 = e.2

/-! ## The Relation -/

/-- Whether the byte at `a` is in one of ZisK's regions. -/
def InRegions (a : ℕ) : Prop :=
  (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + MAX_INPUT_SIZE) ∨ (ROM_ADDR ≤ a ∧ a < ROM_ADDR + ROM_SIZE) ∨
    (RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_SIZE)

/-- Whether the byte at `a` is in ZisK's system area. -/
def InSystemArea (a : ℕ) : Prop := SYS_ADDR ≤ a ∧ a < OUTPUT_ADDR

/-- The machine's state `s` and ZisK's state `z` are related. -/
structure Related {p : ℕ} (s : RvState) (z : State p) : Prop where
  /-- The same pc. -/
  pc : (s.regs .PC).toNat = z.pc.val
  /-- The same general registers. -/
  regs : ∀ i, 1 ≤ i → i < 32 → (s.x i).toNat = z.regs i
  /-- The same bytes in the regions, but the system area. -/
  mem : ∀ a, InRegions a → ¬ InSystemArea a → (s.mem a).toNat = z.mem a

/-- What the machine keeps from the start `s0` to the state `s`. -/
structure RvInv (s0 s : RvState) : Prop where
  /-- What a step needs of the state (`RvState.Ready`): machine mode, no interrupt, ZisK's regions,
  and the rest. -/
  ready : s.Ready
  /-- Traps go to `TRAP_ADDR`. -/
  mtvec : s.regs .mtvec = TRAP_ADDR
  /-- The ROM is the start's: no RISC-V store writes it, as its region is not writable. -/
  rom : ∀ a, ROM_ADDR ≤ a → a < ROM_ADDR + ROM_SIZE → s.mem a = s0.mem a

/-! ## What the Theorem Assumes Away -/

/-- Whether the `width` bytes from `a` touch ZisK's system area. -/
def TouchesSystemArea (a width : ℕ) : Prop := ∃ i < width, InSystemArea (a + i)

/-- Whether a read of `width` bytes from `a` reads part of the free input but is not the 8-byte
read of it, which ZisK does not define. -/
def PartlyFreeInput (a width : ℕ) : Prop :=
  (∃ i < width, FREE_INPUT_ADDR ≤ a + i ∧ a + i < FREE_INPUT_ADDR + 8) ∧
    ¬ (a = FREE_INPUT_ADDR ∧ width = 8)

/-- The address and the width of the memory access of the word `w` from the state `s`, if it is a
load or a store. -/
def memAccess (s : RvState) (w : ℕ) : Option (ℕ × ℕ) :=
  match decode w with
  | some (.load op) => some (u64 ((s.x (rs1 w)).toNat + immI w), op.zop.2)
  | some (.store op) => some (u64 ((s.x (rs1 w)).toNat + immS w), op.width)
  | _ => none

/-- The state `s` of the machine running `P` is about to do something ZisK and RISC-V disagree on,
which the theorem assumes the program does not do (see `Zisk/RiscV/README.md`):

* Run a word that is not `P`'s code, but return to the BIOS (`RA0`).
* Run a word of `P` outside what `decode` describes (the atomics, the CSRs: out of scope).
* Make an `ecall` other than the exit system call.
* Access ZisK's system area, or read part of the free input. -/
def Breaks (P : RvProgram) (s : RvState) : Prop :=
  let pc := (s.regs .PC).toNat
  (P.code pc = none ∧ s.regs .PC ≠ RA0) ∨
  (∃ w, P.code pc = some w ∧ decode w = none) ∨
  (∃ w, P.code pc = some w ∧ decode w = some .ecall ∧ s.regs .x17 ≠ SYS_EXIT) ∨
  (∃ w a width, P.code pc = some w ∧ memAccess s w = some (a, width) ∧
    (TouchesSystemArea a width ∨ PartlyFreeInput a width))

/-! ## ZisK's BIOS and Regions -/

/-- The value of each RISC-V step's free input, from ZisK's free values at the step its
transpilation reads it: a load's operand `b`. -/
def fiOf (zfree : ℕ → ℕ × ℕ) (t : ℕ) : BitVec 64 := BitVec.ofNat 64 (zfree t).2

/-- ZisK's run reaches `END_PC_ADDR` within `k` steps after step `t`, having published, as public
output `i`, the word at `OUTPUT_ADDR + 8 i` of its memory at step `t`. -/
def PublishesFrom {p : ℕ} (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (t : ℕ) : Prop :=
  ∃ k, (State.run (p := p) prog input free (t + k)).pc = (END_PC_ADDR : ZMod p) ∧
    ∀ i < NUM_PUBLIC_OUTPUTS, ∃ j < k, WritesOutput (p := p) prog input free (t + j) i
      (loadN (State.run (p := p) prog input free t).mem (OUTPUT_ADDR + 8 * i) 8)

/-- The memory accesses of the ZisK instruction `ins` from the state `z`, with the free values `f`,
each as its address and its width: what `Instr.srcA`, `Instr.srcB` and `Instr.store` read and write,
in their order of precedence. -/
def zAccesses {p : ℕ} (ins : Instr) (z : State p) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA z.c (withFree z.mem f.1) z.regs
  (if !ins.aSrcImm && ins.aSrcMem then [(ins.aImm, 8)] else []) ++
  (if !ins.bSrcImm && ins.bSrcMem then [(ins.bImm, 8)] else []) ++
  (if !ins.bSrcImm && !ins.bSrcMem && !ins.bSrcReg && ins.bSrcInd then
    [(indAddr a ins.bIndOffset, ins.indWidth)] else []) ++
  (if ins.storeMem then [(ins.storeOffset, 8)]
    else if ins.storeInd then [(indAddr a ins.storeIndOffset, ins.indWidth)] else [])

/-- ZisK's run of `prog` accesses no memory outside its regions in its first `n` steps: what its
memory machines prove, which `ziskSystem_run` does not export yet. -/
def InRegionsUntil {p : ℕ} (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n, ∀ e ∈ zAccesses (prog.at (State.run (p := p) prog input free k).pc)
    (State.run (p := p) prog input free k) (free k), ∀ i < e.2, InRegions (e.1 + i)

/-! ## The Lemmas -/

variable {p : ℕ} [Fact p.Prime]

/-- The BIOS's addresses are below `2³⁶`. -/
lemma bios_addr_lt {entry : ℕ} {e : ℕ × Instr} (he : e ∈ bios entry) : e.1 < 2 ^ 36 := by
  simp only [bios, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [BOOT_ADDR, END_PC_ADDR, ENTRY_EXIT_JMP_ADDR, BIOS_RETURN_ADDR, ECALL_HANDLER_ADDR]

omit [Fact p.Prime] in
/-- The transpilation of `P` holds the BIOS, on ZisK's machine over `ZMod p`. -/
lemma Translates.hasBios {P : RvProgram} {prog : Program} (htr : Translates P prog)
    (hp : 2 ^ 36 < p) (haddr : ∀ r < prog.size, prog.addr r < p) : prog.HasBios p P.entry := by
  intro e he
  rw [prog.at_natCast haddr (by have := bios_addr_lt he; omega)]
  exact htr.bios e he

/-- Returning to the BIOS, ZisK's run publishes the output and ends. -/
lemma publishesFrom_of_return {prog : Program} {entry : ℕ} (hb : prog.HasBios p entry)
    {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ} {t : ℕ}
    (ht : (State.run prog input free t).pc = (BIOS_RETURN_ADDR : ZMod p)) :
    PublishesFrom (p := p) prog input free t :=
  ⟨165, (bios_output hb ht).1, fun i hi => ⟨5 + 5 * i, by simp [NUM_PUBLIC_OUTPUTS] at hi; omega,
    by rw [← add_assoc]; exact (bios_output hb ht).2 i hi⟩⟩

end Zisk.RiscV
