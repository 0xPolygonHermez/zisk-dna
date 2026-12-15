import Zisk.ISA.Bios
import Zisk.RiscV.Transpile
import Zisk.RiscV.Sail.Exec
import Zisk.RiscV.Sail.Decode
import Zisk.Programs.Run

/-!
# RISC-V Programs and ZisK's Runs of Them

The definitions the end-to-end theorem is stated with, and the facts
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
  /-- The byte at each address. -/
  data : ℕ → ℕ
  /-- The code is in memory. -/
  code_in_data : ∀ a w, code a = some w → loadN data a 4 = w
  /-- The code is in the ROM, at 4-aligned addresses. -/
  code_in_rom : ∀ a w, code a = some w → ROM_ADDR ≤ a ∧ a + 4 ≤ ROM_ADDR + ROM_SIZE ∧ a % 4 = 0
  /-- The program starts at an instruction. -/
  entry_code : ∃ w, code entry = some w

/-- The return address the BIOS gives the program. -/
def RA0 : BitVec 64 := BitVec.ofNat 64 BIOS_RETURN_ADDR

/-- The memory `P` starts with on the input `input`. -/
def RvProgram.mem0 (P : RvProgram) (input : ℕ → ℕ) : ℕ → BitVec 8 := fun a =>
  BitVec.ofNat 8
    (if INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE then input a else P.data a)

/-- The ZisK program `prog` is the transpilation of `P`. -/
structure Translates (P : RvProgram) (prog : Program) : Prop where
  /-- Each instruction of `P` is translated in `prog`. -/
  code : ∀ a w, P.code a = some w →
    ∃ ia l, transpile w a ia = some l ∧ ∀ e ∈ l, prog.atNat e.1 = e.2
  /-- `prog` starts its memory with `P`'s bytes. -/
  data : ∀ a, prog.dataByte a = P.data a
  /-- `prog` holds ZisK's BIOS, which calls `P`'s entry. -/
  bios : ∀ e ∈ bios P.entry, prog.atNat e.1 = e.2
  /-- Every instruction of `prog` is at an address below `2³²`. -/
  addrs : ∀ r < prog.size, prog.addr r < 2 ^ 32
  /-- No instruction of `prog` is where a RISC-V jump fails`. -/
  holes : ∀ r < prog.size, prog.addr r % 4 ≠ 2 ∧ prog.addr r ≠ TRAP_ADDR.toNat

/-! ## The Relation -/

/-- Whether the byte at `a` is in one of ZisK's regions. -/
def InRegions (a : ℕ) : Prop :=
  (INPUT_ADDR ≤ a ∧ a < INPUT_ADDR + INPUT_WINDOW_SIZE) ∨
    (ROM_ADDR ≤ a ∧ a < ROM_ADDR + ROM_SIZE) ∨ (RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE)

/-- Whether the byte at `a` is in ZisK's RAM, the one region it writes. -/
def InRam (a : ℕ) : Prop := RAM_ADDR ≤ a ∧ a < RAM_ADDR + RAM_WINDOW_SIZE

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

/-- What the machine keeps along a run of `P`, from its start to the state `s`. -/
structure RvInv (P : RvProgram) (s : RvState) : Prop where
  /-- What a step needs of the state. -/
  ready : s.Ready
  /-- Traps go to `TRAP_ADDR`. -/
  mtvec : s.regs .mtvec = TRAP_ADDR
  /-- The ROM holds `P`'s bytes. -/
  rom : ∀ a, ROM_ADDR ≤ a → a < ROM_ADDR + ROM_SIZE → (s.mem a).toNat = P.data a

/-! ## What the Theorem Assumes Away -/

/-- Whether the `width` bytes from `a` touch ZisK's system area. -/
def TouchesSystemArea (a width : ℕ) : Prop := ∃ i < width, InSystemArea (a + i)

/-- Whether a read of `width` bytes from `a` reads part of the free input but is not the 8-byte
read of it. -/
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
which the theorem assumes the program does not do:

* Run a word that is not `P`'s code, but return to the BIOS.
* Run a word of `P` outside what `decode` describes.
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
transpilation reads it. -/
def fiOf (zfree : ℕ → ℕ × ℕ) (t : ℕ) : BitVec 64 := BitVec.ofNat 64 (zfree t).2

/-- ZisK's run reaches `END_PC_ADDR` within `k` steps after step `t`, having published, as public
output `i`, the word at `OUTPUT_ADDR + 8 i` of its memory at step `t`. -/
def PublishesFrom {p : ℕ} (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (t : ℕ) : Prop :=
  ∃ k, (State.run (p := p) prog input free (t + k)).pc = (END_PC_ADDR : ZMod p) ∧
    ∀ i < NUM_PUBLIC_OUTPUTS, ∃ j < k, WritesOutput (p := p) prog input free (t + j) i
      (loadN (State.run (p := p) prog input free t).mem (OUTPUT_ADDR + 8 * i) 8)

/-- The memory writes of the ZisK instruction `ins` from the state `z`, with the free values `f`,
each as its address and its width: none, or its store. -/
def zStores {p : ℕ} (ins : Instr) (z : State p) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA z.c (withFree z.mem f.1) z.regs
  if ins.storeMem then [(ins.storeOffset, 8)]
    else if ins.storeInd then [(indAddr a ins.storeIndOffset, ins.indWidth)] else []

/-- The memory accesses of the ZisK instruction `ins` from the state `z`, with the free values `f`,
each as its address and its width: its reads, then its store. -/
def zAccesses {p : ℕ} (ins : Instr) (z : State p) (f : ℕ × ℕ) : List (ℕ × ℕ) :=
  let a := ins.srcA z.c (withFree z.mem f.1) z.regs
  (if !ins.aSrcImm && ins.aSrcMem then [(ins.aImm, 8)] else []) ++
  (if !ins.bSrcImm && ins.bSrcMem then [(ins.bImm, 8)] else []) ++
  (if !ins.bSrcImm && !ins.bSrcMem && !ins.bSrcReg && ins.bSrcInd then
    [(indAddr a ins.bIndOffset, ins.indWidth)] else []) ++
  zStores ins z f

/-- ZisK's run of `prog`, in its first `n` steps, accesses no memory outside its regions, and writes
none outside its RAM: the ROM and the input are read-only. -/
def InRegionsUntil {p : ℕ} (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n,
    (∀ e ∈ zAccesses (prog.at (State.run (p := p) prog input free k).pc)
      (State.run (p := p) prog input free k) (free k), ∀ i < e.2, InRegions (e.1 + i)) ∧
    (∀ e ∈ zStores (prog.at (State.run (p := p) prog input free k).pc)
      (State.run (p := p) prog input free k) (free k), ∀ i < e.2, InRam (e.1 + i))

/-- ZisK's run of `prog`, in its first `n` steps, makes its computed jumps from a result below
`2³²`, and lands below `2³²`. -/
def JumpsUntil {p : ℕ} (prog : Program) (input : ℕ → ℕ) (free : ℕ → ℕ × ℕ) (n : ℕ) : Prop :=
  ∀ k < n, ((prog.at (State.run (p := p) prog input free k).pc).setPc = true →
      (State.run (p := p) prog input free (k + 1)).c < 2 ^ 32) ∧
    (State.run (p := p) prog input free (k + 1)).pc.val < 2 ^ 32

/-! ## The Lemmas -/

/-- Where a RISC-V jump fails, at an address `4k + 2` or at `TRAP_ADDR`, the transpilation of `P`
has no instruction: ZisK's machine runs the fallback, a `HALT`. -/
lemma Translates.halts_at {p : ℕ} {P : RvProgram} {prog : Program} (htr : Translates P prog)
    (haddr : ∀ r < prog.size, prog.addr r < p) {a : ℕ} (ha : a < p)
    (h : a % 4 = 2 ∨ a = TRAP_ADDR.toNat) : (prog.at (a : ZMod p)).halts = true := by
  by_contra hh
  obtain ⟨r, hr, he⟩ := prog.addr_of_halts_false (Bool.eq_false_iff.2 hh)
  have hp : NeZero p := ⟨by omega⟩
  have e : prog.addr r = a := by
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (haddr r hr),
      Nat.mod_eq_of_lt ha] at this
  have := htr.holes r hr
  rw [e] at this
  omega

variable {p : ℕ} [Fact p.Prime]

/-- Along a run of `P`, the word at the pc is `P`'s instruction there. -/
lemma RvInv.word {P : RvProgram} {s : RvState} (hinv : RvInv P s) {w : ℕ}
    (hcode : P.code (s.regs .PC).toNat = some w) : s.word.toNat = w := by
  obtain ⟨hlo, hhi, -⟩ := P.code_in_rom _ _ hcode
  rw [← P.code_in_data _ _ hcode]
  unfold RvState.word readBytes loadN
  generalize (s.regs .PC).toNat = pc at hcode hlo hhi ⊢
  -- the four bytes from the pc are in the ROM, and are `P`'s
  have hb : ∀ i < 4, (s.mem (pc + i)).toNat = P.data (pc + i) :=
    fun i hi => hinv.rom _ (by omega) (by omega)
  have b0 := hb 0 (by norm_num)
  have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num)
  have l0 := b0 ▸ (s.mem (pc + 0)).isLt
  have l1 := b1 ▸ (s.mem (pc + 1)).isLt
  have l2 := b2 ▸ (s.mem (pc + 2)).isLt
  have l3 := b3 ▸ (s.mem (pc + 3)).isLt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, BitVec.toNat_ofNat, b0, b1, b2, b3]
  -- four bytes fit in 32 bits
  exact Nat.mod_eq_of_lt (by omega)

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

/-- **ZisK's jumps.** A run of the transpilation of `P` that reaches `END_PC_ADDR` at step `n`
without failing, as `ziskSystem_run` gives, makes every computed jump from a result below `2³²` and
lands below `2³²`, at any number of steps: up to `n`, at the program's addresses, as it runs no
fallback; from `n` on, it stays at `END_PC_ADDR`, whose instruction does not jump. -/
theorem jumpsUntil_of_run {P : RvProgram} {prog : Program} (htr : Translates P prog)
    (hp : 2 ^ 36 < p) {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ} {n : ℕ}
    (hend : (State.run (p := p) prog input free n).pc = (END_PC_ADDR : ZMod p))
    (hnf : NoFail (p := p) prog input free n) (m : ℕ) : JumpsUntil (p := p) prog input free m := by
  have haddr : ∀ r < prog.size, prog.addr r < p :=
    fun r hr => lt_trans (htr.addrs r hr) (by omega)
  have hat : prog.at (END_PC_ADDR : ZMod p) = mk OP_COPYB (.imm 0) (.imm 0) .none 0 0 := by
    simpa [bios] using (htr.hasBios hp haddr).at 1 (by simp [bios])
  -- from `n` on, the run stays at `END_PC_ADDR`
  have hstay : ∀ j, (State.run (p := p) prog input free (n + j)).pc = (END_PC_ADDR : ZMod p) := by
    intro j
    induction j with
    | zero => exact hend
    | succ j ih =>
      rw [← add_assoc, State.run]
      simp only [State.step, ih, hat]
      simp [mk, nextPc]
  have hendv : ((END_PC_ADDR : ℕ) : ZMod p).val < 2 ^ 32 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold END_PC_ADDR; omega)]
    unfold END_PC_ADDR; norm_num
  intro k _
  by_cases hk : k < n
  -- before `n`: the jumps are from results below `2³²`, to the program's addresses or the end
  · refine ⟨fun h => Nat.lt_of_not_le fun hge => hnf k hk (.inr ⟨h, hge⟩), ?_⟩
    by_cases hk1 : k + 1 < n
    · obtain ⟨r, hr, e⟩ := prog.addr_of_halts_false
        (Bool.eq_false_iff.2 fun h => hnf (k + 1) hk1 (.inl h))
      rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (haddr r hr)]
      exact htr.addrs r hr
    · rw [show k + 1 = n + 0 by omega, hstay]
      exact hendv
  -- from `n` on: at the end, which does not jump
  · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
    refine ⟨fun h => ?_, ?_⟩
    · rw [hstay, hat] at h
      simp [mk] at h
    · rw [show n + j + 1 = n + (j + 1) by ring, hstay]
      exact hendv

/-- Returning to the BIOS, ZisK's run publishes the output and ends. -/
lemma publishesFrom_of_return {prog : Program} {entry : ℕ} (hb : prog.HasBios p entry)
    {input : ℕ → ℕ} {free : ℕ → ℕ × ℕ} {t : ℕ}
    (ht : (State.run prog input free t).pc = (BIOS_RETURN_ADDR : ZMod p)) :
    PublishesFrom (p := p) prog input free t :=
  ⟨165, (bios_output hb ht).1, fun i hi => ⟨5 + 5 * i, by simp [NUM_PUBLIC_OUTPUTS] at hi; omega,
    by rw [← add_assoc]; exact (bios_output hb ht).2 i hi⟩⟩

end Zisk.RiscV
