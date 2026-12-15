import Zisk.RiscV.SimulationImm
import Zisk.Correct
import Zisk.Programs.Run

/-!
# From an Accepted Proof to a RISC-V Run: the Statement

**Work in progress: the exits and `riscv_run` are `sorry`**
The definitions it is stated with are in `Zisk/RiscV/Relation.lean`. The start
(`start_exists`, `start_related`), and the simulation of each kind of instruction, are in
`Zisk/RiscV/Simulation.lean` (the register operations, `jal`, `jalr`, the branches, the loads, the
stores and the halts) and `Zisk/RiscV/SimulationImm.lean` (the operations with an immediate, the
shifts by an immediate, the operations on one register, `lui`, `auipc` and the fences). Here they
are put together into `step_related` and `step_failure`, by the instruction our decoder reads.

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
  steps of ZisK's run that its transpilation takes, and the states stay related, unless ZisK's step
  halts;
* **halt** (`step_halt`): on a word the transpiler makes a halt, ZisK's
  run halts, whatever the RISC-V machine does;
* **failure** (`step_failure`): a step of the RISC-V machine that fails is matched by a step of
  ZisK's run that halts, or that accesses memory outside ZisK's regions;
* **exit** (`step_exit_success`, `step_exit_error`): an exit with code 0 is matched by ZisK's BIOS
  reaching `END_PC_ADDR` having published the words at `OUTPUT_ADDR`; an exit with another code, by
  ZisK never reaching it without failing first.

The start and the exits go through ZisK's BIOS (`Zisk.ISA.Bios`), which the transpilation holds
(`Translates.bios`): its theorems are what ZisK's run does there. The program returns to the BIOS's
return address (`RA0`).

ZisK's run is a function of its input and free values (`State.run`), so the run `ziskSystem_run`
gives is the one the simulation follows: it reaches `END_PC_ADDR`, so the RISC-V run cannot have
failed, and must have exited with code 0.

What is not in the statement yet:

* **That ZisK's accesses stay in its regions, and its writes in its RAM.** `step_failure` matches a
  RISC-V access fault with a ZisK access outside the regions, or a write outside the RAM, which
  ZisK's AIRs make unprovable (the ROM's and the input's are read-only), but `ziskSystem_run` does
  not say so yet: it is the hypothesis `InRegionsUntil` of `riscv_run`, to be proved from the AIRs.
-/

open PilLean

namespace Zisk.RiscV

variable {p : ℕ} [Fact p.Prime]

/-- A word our decoder reads as `ecall` is its one word. -/
lemma decode_eq_ecall {w : ℕ} (h : decode w = some .ecall) : w = 0x00000073 := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)

/-- The pc of a step that does not exit at once is not the return address, and holds a word of
`P` that our decoder reads as an instruction, unless the machine breaks. -/
lemma step_word {P : RvProgram} {s s' : RvState} {fi : BitVec 64}
    {pick : (n : ℕ) → 0 < n → Fin n} {st : RvStatus} (hok : ¬ Breaks P s)
    (hstep : step RA0 fi pick s = (st, s')) (hst : st ≠ .exit 0) :
    s.regs .PC ≠ RA0 ∧ ∃ w inst, P.code (s.regs .PC).toNat = some w ∧ decode w = some inst := by
  have hra : s.regs .PC ≠ RA0 := by
    intro h
    simp only [step, h, ite_true, Prod.mk.injEq] at hstep
    exact hst hstep.1.symm
  refine ⟨hra, ?_⟩
  cases hc : P.code (s.regs .PC).toNat with
  | none => exact absurd (Or.inl ⟨hc, hra⟩) hok
  | some w =>
    cases hd : decode w with
    | none => exact absurd (Or.inr (Or.inl ⟨w, hc, hd⟩)) hok
    | some i => exact ⟨w, i, rfl, hd⟩

/-- A step of the machine on `ecall` exits, or the machine breaks: it is not the exit call. -/
lemma step_ecall {P : RvProgram} {s s' : RvState} {fi : BitVec 64}
    {pick : (n : ℕ) → 0 < n → Fin n} {st : RvStatus} (hok : ¬ Breaks P s) (hinv : RvInv P s)
    (hra : s.regs .PC ≠ RA0) {w : ℕ} (hcode : P.code (s.regs .PC).toNat = some w)
    (hdecode : decode w = some .ecall) (hstep : step RA0 fi pick s = (st, s')) :
    st = .exit (s.regs .x10) := by
  by_cases hx : s.regs .x17 = SYS_EXIT
  · have hw : s.word = ECALL := by
      apply BitVec.eq_of_toNat_eq
      rw [hinv.word hcode, decode_eq_ecall hdecode]
      rfl
    simp only [step, hra, hw, hx, and_self, ite_true, ite_false, Prod.mk.injEq] at hstep
    exact hstep.1.symm
  · exact absurd (Or.inr (Or.inr (Or.inl ⟨w, hcode, hdecode, hx⟩))) hok

omit [Fact p.Prime] in
/-- ZisK's run within its regions for some steps is within them for fewer. -/
lemma InRegionsUntil.mono {prog : Program} {input : ℕ → ℕ} {zfree : ℕ → ℕ × ℕ} {m n : ℕ}
    (h : InRegionsUntil (p := p) prog input zfree n) (hmn : m ≤ n) :
    InRegionsUntil (p := p) prog input zfree m :=
  fun k hk => h k (by omega)

/-- A step of the machine that goes on is matched by the steps of ZisK's run its transpilation
takes, one or two, and the states stay related. ZisK's accesses being in its regions is what makes a
load's or a store's address, a sum of integers for ZisK, RISC-V's, a sum modulo `2⁶⁴`. ZisK's jumps
being from and to addresses below `2³²` is what makes a `jalr`'s target, which ZisK cuts to 32 bits
and adds to in the field, RISC-V's. ZisK's step not halting is what rules out the words the
transpiler makes a halt (`step_halt`), some of which RISC-V runs. -/
theorem step_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (hp : 2 ^ 36 < p)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hregions : InRegionsUntil (p := p) prog input zfree (t + 2))
    (hjumps : JumpsUntil (p := p) prog input zfree (t + 2))
    (hhalt : (prog.at (State.run (p := p) prog input zfree t).pc).halts = false)
    (hstep : step RA0 (fiOf zfree t) pick s = (.running, s')) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Related s' (State.run (p := p) prog input zfree (t + k)) ∧
      RvInv P s' := by
  have haddr : ∀ r < prog.size, prog.addr r < p := fun r hr => by
    have := htr.addrs r hr; omega
  obtain ⟨hra, w, inst, hcode, hdecode⟩ := step_word hok hstep (by simp)
  -- the instructions of one step
  have one : RvStatus.running = .running ∧
      Related s' (State.run (p := p) prog input zfree (t + 1)) ∧ RvInv P s' →
      ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Related s' (State.run (p := p) prog input zfree (t + k)) ∧
        RvInv P s' := fun h => ⟨1, le_rfl, by omega, h.2⟩
  cases inst with
  | r op =>
    by_cases hop : op ∈ uwOps
    · obtain ⟨-, h1, h2⟩ := step_related_uw op hop P prog htr hp haddr input zfree pick s s' t
        hrel hinv w hcode hdecode hstep
      exact ⟨2, by omega, le_rfl, h1, h2⟩
    · exact one (step_related_reg op (by cases op <;> simp_all [uwOps, regOps, opRegOps,
        opRegWOps]) P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode hdecode hstep)
  | i op => exact one (step_related_imm op P prog htr hp haddr input zfree pick s s' t hrel hinv
      w hcode hdecode hstep)
  | shift op => exact one (step_related_shift op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | unary op => exact one (step_related_unary op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | lui => exact one (step_related_lui P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | auipc => exact one (step_related_auipc P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | fence => exact one (step_related_fence P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | load op => exact one (step_related_load op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode hok (hregions.mono (by omega)) hstep)
  | store op => exact one (step_related_store op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode (hregions.mono (by omega)) hstep)
  -- the jumps: a running step lands where ZisK's does
  | branch op =>
    rcases step_related_branch op P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨h, -⟩
    · exact one h
    · exact absurd h (by simp)
  | jal =>
    rcases step_related_jal P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨h, -⟩
    · exact one h
    · exact absurd h (by simp)
  | jalr =>
    rcases step_related_jalr P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hjumps hstep with ⟨-, h1, h2⟩ | ⟨h, -⟩
    · exact ⟨_, by split <;> omega, by split <;> omega, h1, h2⟩
    · exact absurd h (by simp)
  -- `ecall` exits
  | ecall => exact absurd (step_ecall hok hinv hra hcode hdecode hstep) (by simp)
  -- the halts: ZisK's step halts
  | ebreak | reserved =>
    exact absurd (step_halt P prog htr hp haddr input zfree s t hrel w hcode _ hdecode rfl)
      (by simp [hhalt])

/-- A step of the machine that fails is matched by a step of ZisK's run that halts, or that
accesses memory outside its regions, or writes outside its RAM. A jump to a target that is not a
multiple of 4, or to `TRAP_ADDR`, fails, and ZisK's run lands where its program has no
instruction (`Translates.holes`). -/
theorem step_failure (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (hp : 2 ^ 36 < p)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hjumps : JumpsUntil (p := p) prog input zfree (t + 2))
    (hstep : step RA0 (fiOf zfree t) pick s = (.failure, s')) :
    ∃ k ≤ 2, (prog.at (State.run (p := p) prog input zfree (t + k)).pc).halts = true ∨
      ¬ InRegionsUntil (p := p) prog input zfree (t + k + 1) := by
  have haddr : ∀ r < prog.size, prog.addr r < p := fun r hr => by
    have := htr.addrs r hr; omega
  obtain ⟨hra, w, inst, hcode, hdecode⟩ := step_word hok hstep (by simp)
  -- the steps that cannot fail
  have hne : ∀ {q : Prop}, (RvStatus.failure = .running ∧ q) → ∃ k ≤ 2,
      (prog.at (State.run (p := p) prog input zfree (t + k)).pc).halts = true ∨
        ¬ InRegionsUntil (p := p) prog input zfree (t + k + 1) := fun h => absurd h.1 (by simp)
  cases inst with
  | r op =>
    by_cases hop : op ∈ uwOps
    · exact hne (step_related_uw op hop P prog htr hp haddr input zfree pick s s' t hrel hinv w
        hcode hdecode hstep)
    · exact hne (step_related_reg op (by cases op <;> simp_all [uwOps, regOps, opRegOps,
        opRegWOps]) P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode hdecode hstep)
  | i op => exact hne (step_related_imm op P prog htr hp haddr input zfree pick s s' t hrel hinv
      w hcode hdecode hstep)
  | shift op => exact hne (step_related_shift op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | unary op => exact hne (step_related_unary op P prog htr hp haddr input zfree pick s s' t hrel
      hinv w hcode hdecode hstep)
  | lui => exact hne (step_related_lui P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | auipc => exact hne (step_related_auipc P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  | fence => exact hne (step_related_fence P prog htr hp haddr input zfree pick s s' t hrel hinv w
      hcode hdecode hstep)
  -- a load or a store fails only on an access ZisK makes outside its regions
  | load op =>
    by_cases hreg : InRegionsUntil (p := p) prog input zfree (t + 1)
    · exact hne (step_related_load op P prog htr hp haddr input zfree pick s s' t hrel hinv w
        hcode hdecode hok hreg hstep)
    · exact ⟨0, by omega, .inr hreg⟩
  | store op =>
    by_cases hreg : InRegionsUntil (p := p) prog input zfree (t + 1)
    · exact hne (step_related_store op P prog htr hp haddr input zfree pick s s' t hrel hinv w
        hcode hdecode hreg hstep)
    · exact ⟨0, by omega, .inr hreg⟩
  -- a jump fails where ZisK's run halts
  | branch op =>
    rcases step_related_branch op P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨1, by omega, .inl h⟩
  | jal =>
    rcases step_related_jal P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨1, by omega, .inl h⟩
  | jalr =>
    rcases step_related_jalr P prog htr hp haddr input zfree pick s s' t hrel hinv w hcode
      hdecode hjumps hstep with h | ⟨-, h⟩
    · exact hne h
    · exact ⟨_, by split <;> omega, .inl h⟩
  | ecall => exact absurd (step_ecall hok hinv hra hcode hdecode hstep) (by simp)
  -- the halts: ZisK's step halts
  | ebreak | reserved =>
    exact ⟨0, by omega, .inl (step_halt P prog htr hp haddr input zfree s t hrel w hcode _
      hdecode rfl)⟩

/-- An exit of the machine with code 0 is matched by ZisK's run publishing, as its public outputs,
the machine's output words, and ending. -/
theorem step_exit_success (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hstep : step RA0 (fiOf zfree t) pick s = (.exit 0, s)) :
    ∃ t' ≥ t, PublishesFrom (p := p) prog input zfree t' ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, (readBytes s.mem (OUTPUT_ADDR + 8 * i) 8).toNat =
        loadN (State.run (p := p) prog input zfree t').mem (OUTPUT_ADDR + 8 * i) 8 := by
  sorry

/-- An exit of the machine with a code other than 0 is matched by ZisK's run never reaching
`END_PC_ADDR` without failing first. -/
theorem step_exit_error (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s : RvState) (t : ℕ)
    (code : BitVec 64) (hcode : code ≠ 0)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hstep : step RA0 (fiOf zfree t) pick s = (.exit code, s)) :
    ∀ n, t ≤ n → (State.run (p := p) prog input zfree n).pc = (END_PC_ADDR : ZMod p) →
      ¬ NoFail (p := p) prog input zfree n := by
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
