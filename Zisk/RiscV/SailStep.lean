import Zisk.RiscV.SailMem

/-!
# The Model's Step

sail-riscv's step (`try_step`) does much around the instruction itself: it refreshes the pending
interrupts, looks for a trap to take (a debug trigger, an interrupt), fetches, decodes, executes,
and then moves the pc and counts. On ZisK's profile, with no interrupt enabled or pending, all but
the fetch, the instruction and the pc do nothing. Here is each of those parts, as what it returns
and the state it leaves, and then the whole step (`interpret_try_step`): from a state that is
`Ready`, it executes the instruction the word at the pc decodes to, with the next pc 4 bytes on,
and then moves the pc there.

Beyond the instruction, a step writes three registers of sail-riscv's bookkeeping: whether to count
the instruction (`beginStep`), then the count of retired instructions and the index of a counter
event written (`endStep`).
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## Interrupts -/

/-- With no interrupt pending, refreshing the pending interrupts changes nothing: the platform has
no interrupt source. -/
lemma interpret_update_mip (s : RvState) (h : s.regs .mip = 0) :
    interpret fi pick (update_mip ()) s = .ok () s := by
  unfold update_mip supported_interrupts_mask
  simp only [currentlyEnabled_h, currentlyEnabled_sscofpmf]
  repeat sail_rfl
  -- the new value of `mip` is 0, as it was
  have e : BitVec.updateSubrange (0 : BitVec 64) 3 3 (0#1 ||| 0#1) = 0 := by decide
  have e' : ∀ x : BitVec 64, Mk_Minterrupts (x &&& 0) = (0 : BitVec 64) := fun x => by
    simp [Mk_Minterrupts]
  simp only [h, e, e']
  have e'' : Function.update s.regs Register.mip 0 = s.regs := by
    rw [← h]; exact Function.update_eq_self _ _
  rw [e'', h]
  rfl

/-- With no interrupt enabled, none is pending and enabled. -/
lemma interpret_getPendingSet (s : RvState) (hmie : s.regs .mie = 0) :
    interpret fi pick (getPendingSet .Machine) s = .ok none s := by
  unfold getPendingSet read_mip supported_interrupts_mask
  simp only [currentlyEnabled_h, currentlyEnabled_s, currentlyEnabled_sscofpmf]
  repeat sail_rfl
  have key : ∀ x y : BitVec 64, ((Mk_Minterrupts x &&& 0 &&& y) != zeros) = false := fun x y => by
    simp [zeros, Mk_Minterrupts]
  simp only [hmie, key, Bool.and_false]
  rfl

/-- With no interrupt enabled, there is none to take. -/
lemma interpret_dispatchInterrupt (s : RvState) (hmie : s.regs .mie = 0) :
    interpret fi pick (dispatchInterrupt .Machine) s = .ok none s := by
  unfold dispatchInterrupt
  sail_step interpret_getPendingSet s hmie
  rfl

/-! ## Debug Triggers -/

/-- No trigger is pending: the triggers are off. -/
lemma interpret_find_highest_priority_pending_trigger (priv : Privilege) (s : RvState) :
    interpret fi pick (find_highest_priority_pending_trigger priv) s = .ok none s := by
  unfold find_highest_priority_pending_trigger
  simp only [currentlyEnabled_sdtrig]
  rfl

/-- No trigger matches a memory access: the triggers are off. -/
lemma interpret_match_memory_trigger_before (priv : Privilege) (payload : MemoryTriggerPayload)
    (gva : Bool) (s : RvState) :
    interpret fi pick (match_memory_trigger_before priv payload gva) s = .ok none s := by
  unfold match_memory_trigger_before
  simp only [currentlyEnabled_sdtrig]
  rfl

/-- No trigger counts instructions: the triggers are off. -/
lemma interpret_match_icount_triggers (priv : Privilege) (reentrance : Bool) (s : RvState) :
    interpret fi pick (match_icount_triggers priv reentrance) s = .ok () s := by
  unfold match_icount_triggers
  simp only [currentlyEnabled_sdtrig]
  rfl

/-- With no trigger written, updating the triggers changes nothing. -/
lemma interpret_update_triggers (s : RvState) (h : s.regs .written_trigger_index = none) :
    interpret fi pick (update_triggers ()) s = .ok () s := by
  unfold update_triggers
  simp only [currentlyEnabled_sdtrig]
  repeat sail_rfl
  rw [h]
  rfl

/-- Whether a breakpoint may fire again, in machine mode, is read off `mstatus`: the state stays
as it was. -/
lemma interpret_prevent_reentrance (s : RvState) :
    ∃ b, interpret fi pick (prevent_reentrance .TA_Breakpoint .Machine) s = .ok b s :=
  ⟨_, rfl⟩

/-! ## The Rest -/

/-- Whether a landing pad is expected is read off `elp`. -/
lemma interpret_is_landing_pad_expected (s : RvState) :
    interpret fi pick (is_landing_pad_expected ()) s =
      .ok (s.regs .elp == landing_pad_bits_backwards .LP_EXPECTED) s := rfl

/-- The pc moves to the next pc. -/
lemma interpret_tick_pc (s : RvState) :
    interpret fi pick (tick_pc ()) s = .ok () (s.set .PC (s.regs .nextPC)) := rfl

/-! ## The Whole Step -/

/-- What a step needs of the state, on ZisK's profile: machine mode, a running hart, no interrupt
pending or enabled, ZisK's regions and no HTIF device, no landing pad expected, no trigger
written, and the extensions M and B on. -/
structure RvState.Ready (s : RvState) : Prop where
  /-- Machine mode. -/
  priv : s.regs .cur_privilege = .Machine
  /-- The hart runs: it is not waiting for an interrupt. -/
  active : s.regs .hart_state = .HART_ACTIVE ()
  /-- No interrupt pending. -/
  mip : s.regs .mip = 0
  /-- No interrupt enabled. -/
  mie : s.regs .mie = 0
  /-- ZisK's memory regions. -/
  regions : s.regs .pma_regions = ziskRegions
  /-- No HTIF device. -/
  htif : s.regs .htif_tohost_base = none
  /-- No landing pad expected. -/
  elp : s.regs .elp = landing_pad_bits_backwards .NO_LP_EXPECTED
  /-- No trigger written. -/
  triggers : s.regs .written_trigger_index = none
  /-- M is on (`misa`), so the model decodes its instructions. -/
  misaM : _get_Misa_M (s.regs .misa) = 1#1
  /-- B (Zba, Zbb, Zbs) is on (`misa`), so the model decodes its instructions. -/
  misaB : _get_Misa_B (s.regs .misa) = 1#1

/-- Whether a step counts its instruction, in machine mode: unless `mcountinhibit` or `minstretcfg`
inhibit it. -/
def minstretIncrement (s : RvState) : Bool :=
  (_get_Counterin_IR (s.regs .mcountinhibit) == 0#1) &&
    (counter_priv_filter_bit (s.regs .minstretcfg) .Machine == 0#1)

/-- The state from which a step decodes and executes: `s`, with whether to count the instruction. -/
def RvState.beginStep (s : RvState) : RvState := s.set .minstret_increment (minstretIncrement s)

/-- The state after a step whose instruction left `s` and retired: the pc at the next pc, the
instruction counted (if it is to be), and no counter event written. -/
def RvState.endStep (s : RvState) : RvState :=
  let s1 := s.set .PC (s.regs .nextPC)
  let s2 := if s1.regs .minstret_increment then
    s1.set .minstret (BitVec.addInt (s1.regs .minstret) 1) else s1
  s2.set .written_event_index none

/-- `beginStep` changes no register but whether to count the instruction. -/
lemma RvState.beginStep_regs (s : RvState) (r : Register) (h : r ≠ .minstret_increment) :
    s.beginStep.regs r = s.regs r := s.set_regs_ne _ _ _ h

/-- `beginStep` keeps a state ready. -/
lemma RvState.Ready.beginStep {s : RvState} (h : s.Ready) : s.beginStep.Ready := by
  constructor <;> rw [RvState.beginStep_regs _ _ (by decide)]
  exacts [h.priv, h.active, h.mip, h.mie, h.regions, h.htif, h.elp, h.triggers, h.misaM,
    h.misaB]

/-- Whether to count the instruction is read off the counters' configuration. -/
lemma interpret_should_inc_minstret (s : RvState) :
    interpret fi pick (should_inc_minstret .Machine) s = .ok (minstretIncrement s) s := by
  unfold should_inc_minstret andM minstretIncrement
  sail_rfl
  cases (_get_Counterin_IR (s.regs Register.mcountinhibit) == 0#1) <;> rfl

/-- The step of a running hart from a ready state `t`, with the pc a multiple of 4 in the ROM and
the word there decoding to `ins`: `ins` executed with the next pc 4 bytes on. If it returns `r`,
the step does, with what it fetched and decoded. -/
lemma interpret_run_hart_active (t t' : RvState) (hr : t.Ready)
    (h : ROM_ADDR ≤ (t.regs .PC).toNat ∧ (t.regs .PC).toNat + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hal : (t.regs .PC).toNat % 4 = 0) (hrvc : t.word.extractLsb 1 0 = 0b11#2)
    (ins : instruction) (hdec : interpret fi pick (ext_decode t.word) t = .ok ins t)
    (r : ExecutionResult) (hr' : ∀ i, r ≠ .ExecuteAs i)
    (hexec : interpret fi pick (execute ins) (t.set .nextPC (BitVec.addInt (t.regs .PC) 4)) =
      .ok r t') :
    ∃ info, interpret fi pick (run_hart_active 0) t = .ok (.Step_Execute (r, info)) t' := by
  obtain ⟨b, hb⟩ := interpret_prevent_reentrance (fi := fi) (pick := pick) t
  apply Exists.intro
  unfold run_hart_active
  simp only [freeM_bind_assoc]
  -- no trigger, no interrupt
  sailE_rfl
  sailE_step interpret_find_highest_priority_pending_trigger _ _
  simp only [sailE_pure_bind]
  sailE_rfl
  rw [hr.priv]
  sailE_step interpret_dispatchInterrupt _ hr.mie
  simp only [sailE_pure_bind]
  iterate 3 sailE_rfl
  sailE_step interpret_match_memory_trigger_before _ _ _ _
  simp only [sailE_pure_bind]
  -- the fetch
  sailE_rfl
  rw [hr.priv]
  sailE_step hb
  sailE_step interpret_fetch t hr.priv hr.regions hr.htif h hal hrvc
  simp only [ext_fetch_hook]
  iterate 3 sailE_rfl
  sailE_step interpret_match_memory_trigger_before _ _ _ _
  -- from here the program holds the decoder and `execute`: no `simp`
  refine (interpret_runE_do_eq _ _ _ () rfl).trans ?_
  -- the decode
  refine (interpret_run_do_ok _ _ _ _ _ hdec).trans ?_
  refine (interpret_runE_do_eq _ _ _ () ?_).trans ?_
  · exact ite_eq_right (by decide)
  -- no landing pad expected
  refine (interpret_run_do_ok _ _ _ _ _ (interpret_is_landing_pad_expected t)).trans ?_
  refine (interpret_runE_ite_neg _ _ _ ?_).trans ?_
  · rw [hr.elp]; simp [landing_pad_bits_backwards]
  -- the next pc, then the instruction
  refine (interpret_run_do_ok _ _ _ _ _ (interpret_readReg .PC t)).trans ?_
  refine (interpret_run_do_ok _ _ _ _ _ (interpret_writeReg _ _ t)).trans ?_
  refine (interpret_run_do_ok _ _ _ _ _ hexec).trans ?_
  refine (interpret_runE_do_eq _ _ _ (some ins, r) ?_).trans ?_
  · cases r <;> first | rfl | exact absurd rfl (hr' _)
  exact rfl

/-- sail-riscv's step from a ready state `s`, with the pc a multiple of 4 in the ROM and the word
there decoding to `ins`: if `ins`, executed with the next pc 4 bytes on, retires in a state `s'`
with the hart running and no trigger written, the step ends in `s'.endStep`, the pc at the next pc.
-/
lemma interpret_try_step (s s' : RvState) (hr : s.Ready)
    (h : ROM_ADDR ≤ (s.regs .PC).toNat ∧ (s.regs .PC).toNat + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hal : (s.regs .PC).toNat % 4 = 0) (hrvc : s.word.extractLsb 1 0 = 0b11#2)
    (ins : instruction)
    (hdec : interpret fi pick (ext_decode s.word) s.beginStep = .ok ins s.beginStep)
    (hexec : interpret fi pick (execute ins)
      (s.beginStep.set .nextPC (BitVec.addInt (s.regs .PC) 4)) = .ok (.Retire_Success ()) s')
    (hact : s'.regs .hart_state = .HART_ACTIVE ())
    (htrig : s'.regs .written_trigger_index = none) :
    interpret fi pick (try_step 0 false) s = .ok false s'.endStep := by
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
  obtain ⟨info, hrun⟩ := interpret_run_hart_active (fi := fi) (pick := pick) s.beginStep s' hb
    (by rw [s.beginStep_regs _ (by decide)]; exact h)
    (by rw [s.beginStep_regs _ (by decide)]; exact hal) hrvc ins hdec (.Retire_Success ())
    (fun _ h => ExecutionResult.noConfusion h) (by rw [s.beginStep_regs _ (by decide)]; exact hexec)
  refine (interpret_bind_ok _ _ _ s' (.Step_Execute (.Retire_Success (), info)) ?_).trans ?_
  · sail_rfl
    generalize hh : (s.set Register.minstret_increment (minstretIncrement s)).regs .hart_state = hs
    obtain rfl : hs = .HART_ACTIVE () := hh.symm.trans hb.active
    exact hrun
  -- it retired: no trigger counts it
  refine (interpret_bind_ok _ _ _ s' () ?_).trans ?_
  · dsimp only
    sail_rfl
    simp only [hact]
    sail_rfl
    exact interpret_match_icount_triggers _ _ _
  -- the pc moves
  sail_rfl
  simp only [hact]
  sail_step interpret_tick_pc s'
  simp only [andM, freeM_bind_assoc]
  sail_rfl
  sail_rfl
  -- the count of retired instructions, the events and the triggers
  have ht1 : (s'.set Register.PC (s'.regs Register.nextPC)).regs .written_trigger_index = none := by
    rw [RvState.set_regs_ne _ _ _ _ (by decide)]; exact htrig
  unfold RvState.endStep clear_written_event_index
  cases hm : (s'.set Register.PC (s'.regs Register.nextPC)).regs .minstret_increment
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    sail_rfl
    sail_rfl
    sail_step interpret_writeReg _ _ _
    sail_step interpret_update_triggers _
      (by rw [RvState.set_regs_ne _ _ _ _ (by decide)]; exact ht1)
    rfl
  · simp only [hm, ↓reduceIte]
    iterate 3 sail_rfl
    sail_step interpret_update_triggers _ (by simpa [RvState.set] using ht1)
    rfl

end Zisk.RiscV
