import Zisk.RiscV.Relation
import Zisk.RiscV.Alu
import Zisk.RiscV.Sail.DecodeReg
import Zisk.RiscV.Sail.Start

/-!
# The Simulation, Instruction by Instruction

A step of the RISC-V machine and the steps of ZisK's run on its transpilation, side by side: if
the states are related before, they are after (`Related`), and the machine keeps what it keeps
along a run (`RvInv`). These are the cases of the end-to-end theorem's `step_related`, one
instruction at a time.

The simulation starts once ZisK's BIOS has jumped to the program (`start_related`).

On the RISC-V side, a step is Sail's RISC-V step (`interpret_try_step`): the word at the pc, decoded by
the model (`sail_decode_reg`) and executed by it (`interpret_execute_sailR`). On ZisK's, it is the
transpiled instruction, run by ZisK's machine (`State.step`). The values agree because ZisK's
operations are RISC-V's (`opResult_sailRFun`).
-/

open PilLean LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

namespace Zisk.RiscV

/-! ## The Bookkeeping of a Step -/

/-- The registers a step needs of the state (`RvState.Ready`). -/
def readyRegs : List Register :=
  [.cur_privilege, .hart_state, .mip, .mie, .pma_regions, .htif_tohost_base, .elp,
    .written_trigger_index, .misa]

/-- Setting a register a step does not need keeps a state ready. -/
lemma RvState.Ready.set {s : RvState} (h : s.Ready) (r : Register) (v : RegisterType r)
    (hr : r ∉ readyRegs) : (s.set r v).Ready := by
  constructor <;> rw [RvState.set_regs_ne _ _ _ _ (by rintro rfl; exact hr (by decide))]
  exacts [h.priv, h.active, h.mip, h.mie, h.regions, h.htif, h.elp, h.triggers, h.misaM,
    h.misaB]

/-- `endStep` changes no register but the pc, the count of retired instructions and the counter
event written. -/
lemma RvState.endStep_regs (s : RvState) (r : Register)
    (hr : r ∉ [Register.PC, .minstret, .written_event_index]) : s.endStep.regs r = s.regs r := by
  have h1 : r ≠ .PC := by rintro rfl; exact hr (by decide)
  have h2 : r ≠ .minstret := by rintro rfl; exact hr (by decide)
  have h3 : r ≠ .written_event_index := by rintro rfl; exact hr (by decide)
  unfold RvState.endStep
  dsimp only
  rw [RvState.set_regs_ne _ _ _ _ h3]
  split <;> simp only [RvState.set_regs_ne _ _ _ _ h1, RvState.set_regs_ne _ _ _ _ h2]

/-- `endStep` moves the pc to the next pc. -/
lemma RvState.endStep_pc (s : RvState) : s.endStep.regs .PC = s.regs .nextPC := by
  unfold RvState.endStep
  dsimp only
  rw [RvState.set_regs_ne _ _ _ _ (by decide)]
  split
  · rw [RvState.set_regs_ne _ _ _ _ (by decide)]; rfl
  · rfl

/-- `endStep` leaves memory as it was. -/
lemma RvState.endStep_mem (s : RvState) : s.endStep.mem = s.mem := by
  unfold RvState.endStep
  dsimp only
  split <;> rfl

/-- `endStep` leaves the general registers as they were. -/
lemma RvState.endStep_x (s : RvState) (j : ℕ) : s.endStep.x j = s.x j := by
  unfold RvState.endStep
  dsimp only
  rw [RvState.x_set _ _ _ (by decide)]
  split
  · rw [RvState.x_set _ _ _ (by decide), RvState.x_set _ _ _ (by decide)]
  · rw [RvState.x_set _ _ _ (by decide)]

/-- `endStep` keeps a state ready. -/
lemma RvState.Ready.endStep {s : RvState} (h : s.Ready) : s.endStep.Ready := by
  unfold RvState.endStep
  dsimp only
  apply RvState.Ready.set _ _ _ (by decide)
  split
  · exact (h.set _ _ (by decide)).set _ _ (by decide)
  · exact h.set _ _ (by decide)
/-- A step of the machine that goes on ends in the state Sail's RISC-V step leaves. -/
lemma step_running {ra0 fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n} {s s' S : RvState}
    {b : Bool} (hra : s.regs .PC ≠ ra0) (hw : ¬ (s.word = ECALL ∧ s.regs .x17 = SYS_EXIT))
    (h : interpret fi pick (try_step 0 false) s = .ok b S)
    (hstep : step ra0 fi pick s = (.running, s')) : s' = S := by
  unfold step at hstep
  rw [ite_eq_right hra, ite_eq_right hw, h] at hstep
  dsimp only at hstep
  split at hstep
  · exact absurd (Prod.mk.inj hstep).1 (fun h => RvStatus.noConfusion h)
  · exact (Prod.mk.inj hstep).2.symm

/-! ## ZisK's Side -/

section
variable {p : ℕ}

/-- The value of a register operand: `r`, or 0 for `x0`. -/
def regVal (regs : ℕ → ℕ) (r : ℕ) : ℕ := if r = 0 then 0 else regs r

/-- A step of ZisK's run on the transpilation of a register operation (`registerOp`), with an
operation `op` the machine does not run itself: the pc 4 bytes on, memory as it was, and `rd`, if
not `x0`, set to `op` on `rs1` and `rs2`. -/
lemma State.step_registerOp (prog : Program) (f : ℕ × ℕ) (z : State p) (w op : ℕ)
    (hext : op ∉ mainOps) (hat : prog.at z.pc = registerOp w op) :
    (State.step prog f z).pc = z.pc + 4 ∧ (State.step prog f z).mem = z.mem ∧
    (State.step prog f z).regs = if rd w = 0 then z.regs else
      Function.update z.regs (rd w)
        (opResult op (regVal z.regs (rs1 w)) (regVal z.regs (rs2 w))) := by
  unfold State.step
  simp only [hat, registerOp, regA, regB, regDst, regVal]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: no jump
  · simp [nextPc, mk]
  -- memory: no store to it
  · split <;> split <;> split <;> simp [mk, Instr.store]
  -- the registers: `rd`, unless `x0`, from `rs1` and `rs2`, each 0 for `x0`
  · split <;> split <;> split <;> simp_all [mk, Instr.storeRegs, Instr.storeValue, Instr.result,
      Instr.srcA, Instr.srcB]
end

/-! ## The Register Operations -/

variable {p : ℕ}

/-- **The simulation of the register operations**. A step of the machine on
a word of `P` that decodes to one of them is matched by one step of ZisK's run on its
transpilation: the states stay related, and the machine keeps its invariant. -/
theorem step_related_reg (op : ROp) (hop : op ∈ regOps) (P : RvProgram) (prog : Program)
    (htr : Translates P prog)
    (hp : 2 ^ 36 < p) (haddr : ∀ r < prog.size, prog.addr r < p)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (pick : (n : ℕ) → 0 < n → Fin n) (s s' : RvState)
    (t : ℕ) (hrel : Related s (State.run (p := p) prog input zfree t)) (hinv : RvInv P s)
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (hdecode : decode w = some (.r op))
    (hstep : step RA0 (fiOf zfree t) pick s = (.running, s')) :
    Related s' (State.run (p := p) prog input zfree (t + 1)) ∧ RvInv P s' := by
  obtain ⟨hlo, hhi, hal⟩ := P.code_in_rom _ _ hcode
  -- the word at the pc is `P`'s
  have hword := hinv.word hcode
  have h51 := decode_reg_opcode hop hdecode
  have hr := hinv.ready
  -- the model's step: the word decodes to `op`, which writes `x rd`
  have hrvc : s.word.extractLsb 1 0 = 0b11#2 := field_eq (by
    rw [hword]; unfold opcode bits at h51; unfold bits; omega)
  have hdec := sail_decode_reg (fi := fiOf zfree t) (pick := pick) op hop s.word
    (hword ▸ hdecode) s.beginStep hr.beginStep.misaM hr.beginStep.misaB
  have hexec := interpret_execute_sailR (fi := fiOf zfree t) (pick := pick) op hop
    (s.word.extractLsb 24 20) (s.word.extractLsb 19 15) (s.word.extractLsb 11 7)
    (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))
  have hs'' : ∀ (i : ℕ) (v : BitVec 64) (r : Register), ¬ IsXReg r → r ≠ .nextPC →
      r ≠ .minstret_increment →
      ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX i v).regs r = s.regs r :=
    fun i v r h1 h2 h3 => Eq.trans (RvState.setX_regs _ i v r h1)
      (Eq.trans (RvState.set_regs_ne s.beginStep .nextPC r _ h2) (RvState.beginStep_regs s r h3))
  have htry := interpret_try_step (fi := fiOf zfree t) (pick := pick) s _ hr ⟨hlo, hhi⟩ hal
    hrvc _ hdec hexec ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.active)
    ((hs'' _ _ _ (by decide) (by decide) (by decide)).trans hr.triggers)
  -- our machine's step: not a return to the BIOS, not the exit call
  have hpc4 : (BitVec.addInt (s.regs .PC) 4).toNat = (s.regs .PC).toNat + 4 := by
    unfold ROM_ADDR ROM_SIZE at hhi
    simp [BitVec.addInt]
    omega
  have hra : s.regs .PC ≠ RA0 := by
    intro h; rw [h] at hlo
    simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR, ROM_ADDR] at hlo
  have hecall : s.word ≠ ECALL := by
    intro h; rw [h] at hword; subst hword
    simp [ECALL, opcode, bits] at h51
  have hs' := step_running hra (fun h => hecall h.1) htry hstep
  -- the state the instruction leaves
  have hrd : (s.word.extractLsb 11 7).toNat = rd w := by rw [extractLsb_toNat, hword]; rfl
  have hrs1 : (s.word.extractLsb 19 15).toNat = rs1 w := by rw [extractLsb_toNat, hword]; rfl
  have hrs2 : (s.word.extractLsb 24 20).toNat = rs2 w := by rw [extractLsb_toNat, hword]; rfl
  have ht1x : ∀ j, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).x j = s.x j := by
    intro j
    rw [RvState.x_set _ _ _ (by decide)]
    exact RvState.x_set _ _ _ (by decide) j
  rw [hrd, hrs1, hrs2, ht1x, ht1x] at hs'
  have hnext := hs'' (rd w) (sailRFun op (s.x (rs1 w)) (s.x (rs2 w)))
  generalize hS : (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).setX (rd w)
    (sailRFun op (s.x (rs1 w)) (s.x (rs2 w))) = s2 at hs' hnext
  subst hs'
  have hnpc : s2.regs .nextPC = BitVec.addInt (s.regs .PC) 4 := by
    rw [← hS, RvState.setX_regs _ _ _ _ (by decide)]
    exact Function.update_self (f := s.beginStep.regs) (a := Register.nextPC) _
  have hmem : s2.mem = s.mem := by rw [← hS, RvState.setX_mem]; rfl
  have hready : s2.Ready := by
    rw [← hS]; exact ((hr.beginStep).set _ _ (by decide)).setX _ _
  -- ZisK's step: the transpiled operation
  have hp' : NeZero p := ⟨by omega⟩
  have hpcp : (s.regs .PC).toNat + 4 < p := by
    unfold ROM_ADDR ROM_SIZE at hhi; omega
  have hzpc : (State.run (p := p) prog input zfree t).pc = ((s.regs .PC).toNat : ZMod p) := by
    rw [hrel.pc, ZMod.natCast_zmod_val]
  have hat : prog.at (State.run (p := p) prog input zfree t).pc = registerOp w op.zop := by
    obtain ⟨ia, l, htl, hl⟩ := htr.code _ _ hcode
    simp only [transpile, hdecode, Option.map_some, Option.some.injEq] at htl
    subst htl
    rw [hzpc, prog.at_natCast haddr (by omega)]
    exact hl ((s.regs .PC).toNat, registerOp w op.zop)
      (by cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;> simp [translate])
  have hext : op.zop ∉ mainOps := by
    cases op <;> simp [regOps, opRegOps, opRegWOps] at hop <;> decide
  obtain ⟨hzpc', hzmem, hzregs⟩ := State.step_registerOp prog (zfree t) _ w _ hext hat
  have hrun : State.run (p := p) prog input zfree (t + 1) =
    State.step prog (zfree t) (State.run (p := p) prog input zfree t) := rfl
  rw [hrun]
  -- the operands: ZisK's registers are the machine's, and `x0` is 0
  have hval : ∀ r, r < 32 →
      regVal (State.run (p := p) prog input zfree t).regs r = (s.x r).toNat := by
    intro r hr32
    unfold regVal
    split
    · subst_vars; rfl
    · exact (hrel.regs r (by omega) hr32).symm
  have hrs1 : rs1 w < 32 := Nat.mod_lt _ (by decide)
  have hrs2 : rs2 w < 32 := Nat.mod_lt _ (by decide)
  have hrd : rd w < 32 := Nat.mod_lt _ (by decide)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hready.endStep, ?_, ?_⟩⟩
  -- the pc: 4 bytes on
  · rw [RvState.endStep_pc, hnpc, hpc4, hzpc', hzpc]
    rw [show ((s.regs .PC).toNat : ZMod p) + 4 = (((s.regs .PC).toNat + 4 : ℕ) : ZMod p) by
      push_cast; rfl]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpcp]
  -- the registers: `rd` the operation's value, the same on both sides; the others as they were
  · intro j hj1 hj32
    rw [RvState.endStep_x, ← hS, hzregs]
    by_cases h0 : rd w = 0
    · rw [h0, RvState.setX_zero, ite_eq_left rfl, ht1x]
      exact hrel.regs j hj1 hj32
    · rw [RvState.x_setX _ _ _ _ ⟨by omega, hrd⟩ ⟨hj1, hj32⟩, ite_eq_right h0]
      by_cases hj : j = rd w
      · subst hj
        rw [ite_eq_left rfl, Function.update_self, hval _ hrs1, hval _ hrs2,
          opResult_sailRFun op hop]
      · rw [ite_eq_right hj, Function.update_of_ne hj, ht1x]
        exact hrel.regs j hj1 hj32
  -- memory: as it was
  · intro a ha hsys
    rw [RvState.endStep_mem, hmem, hzmem]
    exact hrel.mem a ha hsys
  -- `mtvec`: as it was
  · rw [RvState.endStep_regs _ _ (by decide), hnext _ (by decide) (by decide) (by decide)]
    exact hinv.mtvec
  -- the ROM: as it was
  · intro a h1 h2
    rw [RvState.endStep_mem, hmem]
    exact hinv.rom a h1 h2

/-! ## The Halts -/

/-- **The halts**. On a word of `P` that the transpiler makes a halt,
ZisK's run halts, whatever the machine does: a run with an accepted proof never gets
there. -/
theorem step_halt [Fact p.Prime] (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (hp : 2 ^ 36 < p) (haddr : ∀ r < prog.size, prog.addr r < p)
    (input : ℕ → ℕ) (zfree : ℕ → ℕ × ℕ) (s : RvState) (t : ℕ)
    (hrel : Related s (State.run (p := p) prog input zfree t))
    (w : ℕ) (hcode : P.code (s.regs .PC).toNat = some w) (i : Inst) (hdecode : decode w = some i)
    (hi : i.halts = true) :
    (prog.at (State.run (p := p) prog input zfree t).pc).halts = true := by
  obtain ⟨-, hhi, -⟩ := P.code_in_rom _ _ hcode
  have hp' : NeZero p := ⟨by omega⟩
  -- the pc is in the ROM, below `p`
  have hpcp : (s.regs .PC).toNat < p := by
    unfold ROM_ADDR ROM_SIZE at hhi; omega
  have hzpc : (State.run (p := p) prog input zfree t).pc = ((s.regs .PC).toNat : ZMod p) := by
    rw [hrel.pc, ZMod.natCast_zmod_val]
  rw [hzpc, prog.at_natCast haddr hpcp]
  -- the transpilation of the word: one halt
  obtain ⟨ia, l, htl, hl⟩ := htr.code _ _ hcode
  simp only [transpile, hdecode, Option.map_some, Option.some.injEq] at htl
  subst htl
  cases i <;> simp only [Inst.halts, Bool.false_eq_true] at hi <;>
    simp only [translate, List.mem_singleton, forall_eq] at hl <;> rw [hl] <;> decide

/-! ## The Start -/

/-- ZisK's bytes are bytes. -/
lemma _root_.Zisk.Program.dataByte_lt (prog : Program) (a : ℕ) : prog.dataByte a < 256 := by
  unfold Program.dataByte
  split
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

/-- The machine has a start for any program and input: Sail's RISC-V initialisation succeeds. -/
theorem start_exists (P : RvProgram) (input : ℕ → ℕ) :
    ∃ s, IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s :=
  isStart_exists _ _ _

/-- **The start**. A start of the machine, on an input of bytes, is related to ZisK's run once
its BIOS has jumped to the program, six steps in. -/
theorem start_related [Fact p.Prime] (P : RvProgram) (prog : Program) (htr : Translates P prog)
    (hp : 2 ^ 36 < p) (haddr : ∀ r < prog.size, prog.addr r < p)
    (input : ℕ → ℕ) (hinput : ∀ a, input a < 256) (free : ℕ → ℕ × ℕ) (s : RvState)
    (hs : IsStart (BitVec.ofNat 64 P.entry) RA0 (P.mem0 input) s) :
    ∃ k, Related s (State.run (p := p) prog input free k) ∧ RvInv P s := by
  -- the entry is in the ROM, below `2³²`
  obtain ⟨w, hw⟩ := P.entry_code
  obtain ⟨-, hhi, -⟩ := P.code_in_rom _ _ hw
  have he : P.entry < 2 ^ 32 := by unfold ROM_ADDR ROM_SIZE at hhi; omega
  refine ⟨6, ?_, ⟨hs.ready, hs.mtvec, ?_⟩⟩
  swap
  -- the ROM: `P`'s bytes, below the input window
  · intro a h1 _
    rw [hs.mem]
    unfold RvProgram.mem0
    rw [ite_eq_right (by unfold ROM_ADDR at h1; unfold INPUT_ADDR INPUT_WINDOW_SIZE; omega),
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (htr.data a ▸ prog.dataByte_lt a)
  rw [bios_start (htr.hasBios hp haddr) hp he]
  refine ⟨?_, ?_, ?_⟩
  -- the pc: the entry
  · rw [hs.pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  -- the registers: `ra`, `a0` and `a1`, the others 0
  · intro i h1 h2
    rw [hs.x i h1 h2]
    unfold startX
    by_cases e1 : i = 1
    · subst e1; simp [RA0, BIOS_RETURN_ADDR, ENTRY_EXIT_JMP_ADDR, BOOT_ADDR]
    by_cases e10 : i = 10
    · subst e10; simp [INPUT_ADDR]
    by_cases e11 : i = 11
    · subst e11; simp [OUTPUT_ADDR, SYS_ADDR, SYS_SIZE, RAM_ADDR, STACK_SIZE]
    simp [e1, e10, e11]
  -- memory: the program's bytes and the input, but in the system area, where the BIOS writes
  · intro a _ hsys
    unfold InSystemArea OUTPUT_ADDR SYS_SIZE at hsys
    -- the BIOS writes `mtvec` and `marchid`, in the system area
    have h1 : ¬ (MTVEC_ADDR ≤ a ∧ a < MTVEC_ADDR + 8) := by
      unfold MTVEC_ADDR CSR_ADDR; generalize SYS_ADDR = S at *; omega
    have h2 : ¬ (ARCH_ID_CSR_ADDR ≤ a ∧ a < ARCH_ID_CSR_ADDR + 8) := by
      unfold ARCH_ID_CSR_ADDR CSR_ADDR; generalize SYS_ADDR = S at *; omega
    show _ = store8 (store8 (bootMem prog input) ARCH_ID_CSR_ADDR ARCH_ID_ZISK) MTVEC_ADDR
      ECALL_HANDLER_ADDR a
    simp only [hs.mem, RvProgram.mem0, store8, storeN, h1, h2, bootMem, htr.data, ite_false]
    split
    · exact Nat.mod_eq_of_lt (hinput a)
    · exact Nat.mod_eq_of_lt (htr.data a ▸ prog.dataByte_lt a)

end Zisk.RiscV
