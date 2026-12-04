import Zisk.ISA.Bios
import Zisk.RiscV.Machine
import Zisk.RiscV.Transpile
import Zisk.Correct
import Zisk.Programs.Run

/-!
# From an Accepted Proof to a RISC-V Run: the Statement

**Work in progress: every proof here is `sorry`, and this module is not imported by `Zisk`.**

The end-to-end theorem (`riscv_run`): if the verifier accepts a proof for the ZisK program the
transpiler makes of a RISC-V program `P`, then `P`, run as RISC-V (`Zisk.RiscV.run`, the machine of
`Zisk/RiscV/Machine.lean`) from a start on the same input, exits successfully with the outputs the
proof publishes; unless, at some step before, it does something ZisK and RISC-V disagree on, which
the theorem assumes away (`Breaks`).

It composes `ziskSystem_run`, which gives a run of ZisK's machine that reaches `END_PC_ADDR`, with
a simulation of the RISC-V run by ZisK's:

* **start** (`start_exists`, `start_related`): there is a start, and a start of the RISC-V machine
  is related (`Related`) to the state of ZisK's run once its BIOS has jumped to the program;
* **step** (`step_related`): a step of the RISC-V machine that goes on is matched by the one or two
  steps of ZisK's run that its transpilation takes, and the states stay related;
* **failure** (`step_failure`): a step of the RISC-V machine that fails is matched by a step of
  ZisK's run that halts, or that accesses memory outside ZisK's regions;
* **exit** (`step_exit_success`, `step_exit_error`): an exit with code 0 is matched by ZisK's BIOS
  reaching `END_PC_ADDR` having published the words at `OUTPUT_ADDR`; an exit with another code, by
  ZisK never reaching it without halting first.

The start and the exits go through ZisK's BIOS (`Zisk.ISA.Bios`), which the transpilation holds
(`Translates.bios`): its theorems are what ZisK's run does there. The program returns to the BIOS's
return address (`RA0`).

ZisK's run is a function of its input and free values (`State.run`), so the run `ziskSystem_run`
gives is the one the simulation follows: it reaches `END_PC_ADDR`, so the RISC-V run cannot have
failed, and must have exited with code 0.

What is not in the statement yet:

* **That ZisK's accesses stay in its regions.** `step_failure` matches a RISC-V access fault with a
  ZisK access outside the regions, which ZisK's AIRs make unprovable, but `ziskSystem_run` does not
  say so yet: it is the hypothesis `InRegionsUntil` of `riscv_run`, to be proved from the AIRs.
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

/-- The general register `x i` of the machine, for `i` from 1 to 31; 0 otherwise. -/
def RvState.x (s : RvState) : ℕ → BitVec 64
  | 1 => s.regs .x1 | 2 => s.regs .x2 | 3 => s.regs .x3 | 4 => s.regs .x4 | 5 => s.regs .x5
  | 6 => s.regs .x6 | 7 => s.regs .x7 | 8 => s.regs .x8 | 9 => s.regs .x9 | 10 => s.regs .x10
  | 11 => s.regs .x11 | 12 => s.regs .x12 | 13 => s.regs .x13 | 14 => s.regs .x14
  | 15 => s.regs .x15 | 16 => s.regs .x16 | 17 => s.regs .x17 | 18 => s.regs .x18
  | 19 => s.regs .x19 | 20 => s.regs .x20 | 21 => s.regs .x21 | 22 => s.regs .x22
  | 23 => s.regs .x23 | 24 => s.regs .x24 | 25 => s.regs .x25 | 26 => s.regs .x26
  | 27 => s.regs .x27 | 28 => s.regs .x28 | 29 => s.regs .x29 | 30 => s.regs .x30
  | 31 => s.regs .x31 | _ => 0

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
  /-- Machine mode. -/
  priv : s.regs .cur_privilege = .Machine
  /-- Traps go to `TRAP_ADDR`. -/
  mtvec : s.regs .mtvec = TRAP_ADDR
  /-- No interrupt enabled. -/
  mie : s.regs .mie = 0
  /-- The memory regions are the start's. -/
  pma : s.regs .pma_regions = s0.regs .pma_regions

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

/-- The machine has a start for any program and input: sail-riscv's initialisation succeeds. -/
theorem start_exists (P : RvProgram) (input : ℕ → ℕ) :
    ∃ s, IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s := by
  sorry

/-- A start of the machine is related to ZisK's run once its BIOS has jumped to the program. -/
theorem start_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (s : RvState)
    (hs : IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s) :
    ∃ k, Related s (State.run (p := p) prog input free k) ∧ RvInv s s := by
  sorry

/-- A step of the machine that goes on is matched by the steps of ZisK's run its transpilation
takes, one or two, and the states stay related. -/
theorem step_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s0 s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv s0 s)
    (hok : ¬ Breaks P s) (hstep : step RA0 (fiOf zfree t) pick s = (.running, s')) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Related s' (State.run (p := p) prog input zfree (t + k)) ∧
      RvInv s0 s' := by
  sorry

/-- A step of the machine that fails is matched by a step of ZisK's run that halts, or that
accesses memory outside its regions. -/
theorem step_failure (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s0 s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv s0 s)
    (hok : ¬ Breaks P s) (hstep : step RA0 (fiOf zfree t) pick s = (.failure, s')) :
    ∃ k ≤ 2, (prog.at (State.run (p := p) prog input zfree (t + k)).pc).halts = true ∨
      ¬ InRegionsUntil (p := p) prog input zfree (t + k + 1) := by
  sorry

/-- An exit of the machine with code 0 is matched by ZisK's run publishing, as its public outputs,
the machine's output words, and ending. -/
theorem step_exit_success (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s0 s : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv s0 s)
    (hstep : step RA0 (fiOf zfree t) pick s = (.exit 0, s)) :
    ∃ t' ≥ t, PublishesFrom (p := p) prog input zfree t' ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, (readBytes s.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
        loadN (State.run (p := p) prog input zfree t').mem (OUTPUT_ADDR + 8 * i) 8 := by
  sorry

/-- An exit of the machine with a code other than 0 is matched by ZisK's run never reaching
`END_PC_ADDR` without halting first. -/
theorem step_exit_error (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s0 s : RvState) (t : ℕ)
    (code : BitVec 64) (hcode : code ≠ 0)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv s0 s)
    (hstep : step RA0 (fiOf zfree t) pick s = (.exit code, s)) :
    ∀ n, t ≤ n → (State.run (p := p) prog input zfree n).pc = (END_PC_ADDR : ZMod p) →
      ¬ NoHalt (p := p) prog input zfree n := by
  sorry

/-! ## The Theorem -/

/-- **From an accepted proof to a RISC-V run.** If the verifier accepts a proof for `prog`, the
transpilation of the RISC-V program `P` (with ZisK's BIOS), then on some
input, `P`, run as RISC-V from a start with some free input, exits successfully, its output the
proof's public outputs; or it breaks, before, one of the theorem's assumptions on programs. -/
theorem riscv_run [Fact (2 ^ 36 < p)] (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS) (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment)
    (hregions : ∀ input free, InRegionsUntil (p := p) prog input free MAX_STEPS) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧
      ∃ (free : ℕ → BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) (s0 : RvState) (n : ℕ),
        IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s0 ∧
        ((run RA0 free pick n s0).1 = .exit 0 ∧
          ∀ i < NUM_PUBLIC_OUTPUTS,
            (readBytes (run RA0 free pick n s0).2.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
              publicOutput publics i) ∨
        ∃ k < n, Breaks P (run RA0 free pick k s0).2 := by
  sorry

end Zisk.RiscV
