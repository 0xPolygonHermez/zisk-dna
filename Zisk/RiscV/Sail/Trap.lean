import Zisk.RiscV.Sail.Step

/-!
# The Model's Traps

An instruction that cannot go on, such as a jump to a target that is not a multiple of 4, does not
retire: it returns a trap (`ExecutionResult.Trap`), and Sail's RISC-V step hands it to the
exception handler. On ZisK's profile, in machine mode, with no supervisor mode and no delegation,
the handler records the cause and returns the address in `mtvec`, which the step makes the pc.

Our machine keeps `mtvec` at `TRAP_ADDR` (`RvInv.mtvec`), where it stops with a failure (`step`).
So whatever the handler writes in the CSRs that record the trap, the step ends at `TRAP_ADDR`
(`interpret_try_step_trap`), and our machine fails there.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Parts of the Handler -/

/-- The event of a trap changes nothing: ZisK counts no event. -/
lemma interpret_generate_trap_event (c : TrapCause) (s : RvState) :
    interpret fi pick (generate_trap_event c) s = .ok () s := by
  unfold generate_trap_event
  split <;> rfl

/-- Tracking a trap into machine mode changes nothing: it only reports the CSRs it wrote. -/
lemma interpret_track_trap (b : Bool) (cause : BitVec 6) (s : RvState) :
    interpret fi pick (track_trap .Machine b cause) s = .ok () s := by
  unfold track_trap read_mstatus
  simp only [currentlyEnabled_h, currentlyEnabled_ssdbltrp]
  rfl

/-- No trigger matches an exception. -/
lemma interpret_match_etrigger_triggers (e : ExceptionType) (p q : Privilege) (s : RvState) :
    interpret fi pick (match_etrigger_triggers e p q) s = .ok () s := by
  unfold match_etrigger_triggers
  simp only [currentlyEnabled_sdtrig]
  rfl

/-- The handler's address in machine mode, with `mtvec` at `TRAP_ADDR`, is `TRAP_ADDR`. -/
lemma interpret_prepare_trap_vector (c : BitVec 64) (s : RvState)
    (hmt : s.regs .mtvec = TRAP_ADDR) :
    interpret fi pick (prepare_trap_vector .Machine c) s = .ok TRAP_ADDR s := by
  unfold prepare_trap_vector
  sail_rfl
  rw [hmt]
  rfl

/-! ## The Handler -/

/-- The handling of an exception in machine mode, from machine mode with `mtvec` at `TRAP_ADDR`,
returns `TRAP_ADDR`. It leaves the hart running and writes no trigger. -/
lemma interpret_trap_handler (ctx : ExceptionContext) (pc : BitVec 64) (s : RvState)
    (hpriv : s.regs .cur_privilege = .Machine) (hmt : s.regs .mtvec = TRAP_ADDR) :
    ∃ s', interpret fi pick (trap_handler .Machine (.Exception ctx) pc) s = .ok TRAP_ADDR s' ∧
      s'.regs .hart_state = s.regs .hart_state ∧
      s'.regs .written_trigger_index = s.regs .written_trigger_index := by
  unfold trap_handler machine_trap_set_mdt trap_handler_inner
  simp only [currentlyEnabled_sdtrig, currentlyEnabled_smdbltrp, freeM_bind_assoc,
    get_config_print_exception, get_config_print_interrupt, hartSupports, Bool.false_eq_true,
    Bool.or_false, ↓reduceIte]
  refine ⟨?w, ?h, ?a, ?b⟩
  case h =>
    repeat sailE_rfl
    rw [show ∀ x : SailM (BitVec 64), liftM x = (monadLift x : SailME (BitVec 64) (BitVec 64))
      from fun _ => rfl, run_lift]
    sail_step interpret_generate_trap_event _ _
    sail_rfl
    rw [hpriv]
    obtain ⟨b, hb⟩ := interpret_prevent_reentrance (fi := fi) (pick := pick) s
    sail_step hb
    sail_step interpret_match_icount_triggers _ _ _
    -- the CSRs that record the trap
    repeat sail_rfl
    sail_step interpret_track_trap _ _ _
    -- the handler's address
    sail_rfl
    sail_step interpret_prepare_trap_vector _ _ (by simpa [RvState.set, Function.update] using hmt)
    sail_step interpret_match_etrigger_triggers _ _ _ _
    rfl
  all_goals simp [Function.update]

/-- **The model's exception handler.** From machine mode with `mtvec` at `TRAP_ADDR`, it handles an
exception in machine mode, as nothing is delegated, and returns `TRAP_ADDR`. It leaves the hart
running and writes no trigger. -/
lemma interpret_exception_handler (ctx : ExceptionContext) (pc : BitVec 64) (s : RvState)
    (hpriv : s.regs .cur_privilege = .Machine) (hmt : s.regs .mtvec = TRAP_ADDR) :
    ∃ s', interpret fi pick (exception_handler .Machine ctx pc) s = .ok TRAP_ADDR s' ∧
      s'.regs .hart_state = s.regs .hart_state ∧
      s'.regs .written_trigger_index = s.regs .written_trigger_index := by
  obtain ⟨s', h, h1, h2⟩ := interpret_trap_handler (fi := fi) (pick := pick) ctx pc s hpriv hmt
  refine ⟨s', ?_, h1, h2⟩
  unfold exception_handler exception_delegatee
  simp only [currentlyEnabled_s, currentlyEnabled_h, freeM_bind_assoc, andM, privLevel_is_virtual,
    inVirtualPrivilege]
  repeat sail_rfl
  split <;> (repeat sail_rfl) <;> exact h

/-! ## The Step -/

/-- **A step that traps.** Sail's RISC-V step from a ready state `s`, with the pc a multiple of 4
in the ROM and the word there decoding to `ins`: if `ins`, executed with the next pc 4 bytes on,
traps in machine mode, in a state with `mtvec` at `TRAP_ADDR`, the hart running and no trigger
written, the step ends with the pc at `TRAP_ADDR`. -/
lemma interpret_try_step_trap (s t' : RvState) (hr : s.Ready)
    (h : ROM_ADDR ≤ (s.regs .PC).toNat ∧ (s.regs .PC).toNat + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hal : (s.regs .PC).toNat % 4 = 0) (hrvc : s.word.extractLsb 1 0 = 0b11#2)
    (ins : instruction)
    (hdec : interpret fi pick (ext_decode s.word) s.beginStep = .ok ins s.beginStep)
    (ctx : ExceptionContext) (pc : BitVec 64)
    (hexec : interpret fi pick (execute ins)
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) = .ok (.Trap (.Machine, ctx, pc)) t')
    (hpriv : t'.regs .cur_privilege = .Machine) (hmt : t'.regs .mtvec = TRAP_ADDR)
    (hact : t'.regs .hart_state = .HART_ACTIVE ())
    (htrig : t'.regs .written_trigger_index = none) :
    ∃ s', interpret fi pick (try_step 0 false) s = .ok false s' ∧ s'.regs .PC = TRAP_ADDR := by
  obtain ⟨t'', hh, hact', htrig'⟩ :=
    interpret_exception_handler (fi := fi) (pick := pick) ctx pc t' hpriv hmt
  refine ⟨?w, ?h, ?pc⟩
  case h =>
    unfold try_step
    -- no interrupt pending; whether to count the instruction
    sail_step interpret_update_mip s hr.mip
    sail_rfl
    rw [hr.priv]
    sail_step interpret_should_inc_minstret s
    sail_step (interpret_writeReg (fi := fi) (pick := pick) .minstret_increment
      (minstretIncrement s) s : _ = EStateM.Result.ok () s.beginStep)
    -- the instruction
    have hb := hr.beginStep
    obtain ⟨info, hrun⟩ := interpret_run_hart_active (fi := fi) (pick := pick) s.beginStep t' hb
      (by rw [s.beginStep_regs _ (by decide)]; exact h)
      (by rw [s.beginStep_regs _ (by decide)]; exact hal) hrvc ins hdec _
      (fun _ h => ExecutionResult.noConfusion h)
      (by rw [s.beginStep_regs _ (by decide)]; exact hexec)
    refine (interpret_bind_ok _ _ _ t' (.Step_Execute (.Trap (.Machine, ctx, pc), info)) ?_).trans
      ?_
    · sail_rfl
      generalize hh : (s.set Register.minstret_increment (minstretIncrement s)).regs .hart_state
        = hs
      obtain rfl : hs = .HART_ACTIVE () := hh.symm.trans hb.active
      exact hrun
    -- it trapped: the handler's address is the next pc
    refine (interpret_bind_ok _ _ _ (t''.set .nextPC TRAP_ADDR) () ?_).trans ?_
    · dsimp only
      unfold transform_exception_context
      simp only [currentlyEnabled_h]
      sail_rfl
      sail_step hh
      rfl
    -- the pc moves; nothing is counted
    sail_rfl
    simp only [RvState.set_regs_ne _ _ _ _ (show Register.hart_state ≠ .nextPC by decide), hact',
      hact]
    sail_step interpret_tick_pc _
    simp only [andM, freeM_bind_assoc]
    sail_rfl
    unfold clear_written_event_index
    sail_rfl
    sail_rfl
    sail_step interpret_update_triggers _ (by simp [RvState.set, Function.update, htrig', htrig])
    rfl
  case pc => simp [RvState.set, Function.update]

/-- A step whose instruction traps where it is and changes nothing, as a jump to a target that is
not a multiple of 4 does, ends with the pc at `TRAP_ADDR`, from a ready state with `mtvec` there. -/
lemma interpret_try_step_trap_here (s : RvState) (hr : s.Ready) (hmt : s.regs .mtvec = TRAP_ADDR)
    (h : ROM_ADDR ≤ (s.regs .PC).toNat ∧ (s.regs .PC).toNat + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hal : (s.regs .PC).toNat % 4 = 0) (hrvc : s.word.extractLsb 1 0 = 0b11#2)
    (ins : instruction)
    (hdec : interpret fi pick (ext_decode s.word) s.beginStep = .ok ins s.beginStep)
    (hexec : ∃ ctx, interpret fi pick (execute ins)
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) =
        .ok (.Trap ((s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .cur_privilege,
          ctx, (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs .PC))
          (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4))) :
    ∃ s', interpret fi pick (try_step 0 false) s = .ok false s' ∧ s'.regs .PC = TRAP_ADDR := by
  obtain ⟨ctx, he⟩ := hexec
  have hT : ∀ r, r ≠ .nextPC → r ≠ .minstret_increment →
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)).regs r = s.regs r :=
    fun r h1 h2 => (RvState.set_regs_ne _ _ _ _ h1).trans (RvState.beginStep_regs s r h2)
  have hp := (hT .cur_privilege (by decide) (by decide)).trans hr.priv
  rw [hp] at he
  exact interpret_try_step_trap s _ hr h hal hrvc ins hdec ctx _ he hp
    ((hT .mtvec (by decide) (by decide)).trans hmt)
    ((hT .hart_state (by decide) (by decide)).trans hr.active)
    ((hT .written_trigger_index (by decide) (by decide)).trans hr.triggers)

end Zisk.RiscV
