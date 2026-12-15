import Zisk.RiscV.Simulation
import Zisk.Correct
import Zisk.Programs.Run

/-!
# From an Accepted Proof to a RISC-V Run: the Statement

**Work in progress: every proof here is `sorry`, and this module is not imported by `Zisk`.** The
definitions it is stated with are in `Zisk/RiscV/Relation.lean`; what is proved so far, the start
(`start_exists`, `start_related`), the register operations (`step_related_reg`,
`step_related_uw`), `jal`, `jalr` and the branches (`step_related_jal`, `step_related_jalr`,
`step_related_branch`), the loads and the stores (`step_related_load`,
`step_related_store`), and the halts (`step_halt`), is in `Zisk/RiscV/Simulation.lean`.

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

/-- A step of the machine that goes on is matched by the steps of ZisK's run its transpilation
takes, one or two, and the states stay related. ZisK's accesses being in its regions is what makes a
load's or a store's address, a sum of integers for ZisK, RISC-V's, a sum modulo `2⁶⁴`. ZisK's jumps
being from and to addresses below `2³²` is what makes a `jalr`'s target, which ZisK cuts to 32 bits
and adds to in the field, RISC-V's. -/
theorem step_related (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hregions : InRegionsUntil (p := p) prog input zfree (t + 2))
    (hjumps : JumpsUntil (p := p) prog input zfree (t + 2))
    (hstep : step RA0 (fiOf zfree t) pick s = (.running, s')) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ Related s' (State.run (p := p) prog input zfree (t + k)) ∧
      RvInv P s' := by
  sorry

/-- A step of the machine that fails is matched by a step of ZisK's run that halts, or that
accesses memory outside its regions, or writes outside its RAM. A jump to a target that is not a
multiple of 4, or to `TRAP_ADDR`, fails. -/
theorem step_failure (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (hok : ¬ Breaks P s) (hjumps : JumpsUntil (p := p) prog input zfree (t + 2))
    (hstep : step RA0 (fiOf zfree t) pick s = (.failure, s')) :
    ∃ k ≤ 2, (prog.at (State.run (p := p) prog input zfree (t + k)).pc).halts = true ∨
      ¬ InRegionsUntil (p := p) prog input zfree (t + k + 1) := by
  sorry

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
