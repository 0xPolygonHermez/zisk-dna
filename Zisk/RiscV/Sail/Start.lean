import Zisk.RiscV.Sail.Exec

/-!
# The Start

A start of the machine (`IsStart`) runs Sail's initialisation of the model's registers
(`sail_model_init`), its reset (`init_model`), then ZisK's conventions (`ziskStart`), from any
register file. Here is what each stage leaves, and so what every start is
(`IsStart.ready`, `IsStart.mtvec`, `IsStart.mem`, `IsStart.pc`, `IsStart.x`): ready to step, with
traps to `TRAP_ADDR`, the memory it was given, the pc at the entry, and ZisK's registers. There is
a start (`isStart_exists`): the model's configuration is valid on ZisK's profile, so the reset
succeeds.

The stages are long but plain programs, and a proof steps through them (`sail_rfl`). Four things
do not compute on their own, and have lemmas of their own:

* Whether an extension is on (`currentlyEnabled`), and a few helpers of the reset, are defined by
  well-founded recursion: they are unfolded, or rewritten with `Extensions.lean`'s lemmas.
* The names of CSRs are looked up in a table of strings too large to unfold whole
  (`csr_name_map_backwards_misa`, …).
* The PMP entries are reset by a loop over a range (`interpret_reset_pmp`).
* A register read then written (`misa`, `mstatus`) copies the state into the value it writes, and
  the state doubles at each such write: the proof simplifies the state after each step.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Model's Registers -/

/-- Legalizing `senvcfg` reads no state. -/
lemma interpret_legalize_senvcfg (a : SEnvcfg) (b : BitVec 64) :
    ∃ v, ∀ s : RvState, interpret fi pick (legalize_senvcfg a b) s = .ok v s := by
  unfold legalize_senvcfg
  simp only [currentlyEnabled_zicbom, currentlyEnabled_zicboz, currentlyEnabled_ssnpm,
    currentlyEnabled_svukte]
  exact ⟨_, fun _ => rfl⟩

/-- Legalizing `mseccfg` reads no state, and leaves pointer masking as it was in `a`: the profile
has no pointer masking (Smmpm). -/
lemma interpret_legalize_mseccfg (a : Seccfg) (b : BitVec 64) :
    ∃ v, _get_Seccfg_PMM v = _get_Seccfg_PMM a ∧
      ∀ s : RvState, interpret fi pick (legalize_mseccfg a b) s = .ok v s := by
  unfold legalize_mseccfg
  simp only [currentlyEnabled_smmpm, currentlyEnabled_u, currentlyEnabled_zkr,
    currentlyEnabled_s]
  refine ⟨_, ?_, fun _ => rfl⟩
  generalize (if hartSupports extension.Ext_Zicfilp = true then _get_Seccfg_MLPE (Mk_Seccfg b)
    else 0#1) = x
  generalize (if LeanRV64D.not false = true then 0#1 else _get_Seccfg_SSEED (Mk_Seccfg b)) = y
  generalize (if LeanRV64D.not false = true then 0#1 else _get_Seccfg_USEED (Mk_Seccfg b)) = z
  simp only [_get_Seccfg_PMM, _update_Seccfg_USEED, _update_Seccfg_SSEED, _update_Seccfg_MLPE,
    _update_Seccfg_PMM, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    Sail.BitVec.extractLsb]
  bv_decide

/-- Legalizing `menvcfg` reads no state. -/
lemma interpret_legalize_menvcfg (a : MEnvcfg) (b : BitVec 64) :
    ∃ v, ∀ s : RvState, interpret fi pick (legalize_menvcfg a b) s = .ok v s := by
  unfold legalize_menvcfg
  simp only [currentlyEnabled_smcdeleg, currentlyEnabled_smnpm, currentlyEnabled_sstc,
    currentlyEnabled_svadu, currentlyEnabled_svpbmt, currentlyEnabled_zicbom,
    currentlyEnabled_zicboz]
  exact ⟨_, fun _ => rfl⟩

/-- Legalizing `henvcfg` reads no state. -/
lemma interpret_legalize_henvcfg (a : HEnvcfg) (b : BitVec 64) :
    ∃ v, ∀ s : RvState, interpret fi pick (legalize_henvcfg a b) s = .ok v s := by
  unfold legalize_henvcfg
  simp only [currentlyEnabled_ssdbltrp, currentlyEnabled_ssnpm, currentlyEnabled_sstc,
    currentlyEnabled_svadu, currentlyEnabled_svpbmt, currentlyEnabled_zicbom,
    currentlyEnabled_zicboz, currentlyEnabled_zicfiss]
  exact ⟨_, fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1024 in
/-- Sail's initialisation of the model's registers succeeds, from any register file. It sets the
profile's memory regions, no HTIF device, no trigger written and no pointer masking, and leaves
memory as it was. -/
lemma interpret_sail_model_init (regs0 : (r : Register) → RegisterType r) (mem0 : ℕ → BitVec 8) :
    ∃ s, interpret fi pick (sail_model_init ()) ⟨regs0, mem0⟩ = .ok () s ∧ s.mem = mem0 ∧
      s.regs .pma_regions = ziskRegions ∧ s.regs .htif_tohost_base = none ∧
      s.regs .written_trigger_index = none ∧ _get_Seccfg_PMM (s.regs .mseccfg) = 0#2 := by
  obtain ⟨v1, h1⟩ :=
    interpret_legalize_senvcfg (fi := fi) (pick := pick) (Mk_SEnvcfg zeros) zeros
  obtain ⟨v2, p2, h2⟩ := interpret_legalize_mseccfg (fi := fi) (pick := pick) (Mk_Seccfg zeros) zeros
  obtain ⟨v3, h3⟩ :=
    interpret_legalize_menvcfg (fi := fi) (pick := pick) (Mk_MEnvcfg zeros) zeros
  obtain ⟨v4, h4⟩ :=
    interpret_legalize_henvcfg (fi := fi) (pick := pick) (Mk_HEnvcfg zeros) zeros
  refine ⟨?s, ?h, ?m, ?r, ?t, ?w, ?pmm⟩
  case h =>
    unfold sail_model_init
    -- writes of constants and of undefined values, and the four legalized registers
    repeat sail_rfl
    sail_step h1 _
    sail_rfl
    sail_step h2 _
    sail_rfl
    sail_step h3 _
    sail_rfl
    sail_step h4 _
    repeat sail_rfl
    rfl
  case r =>
    simp (disch := decide) only [Function.update_of_ne, Function.update_self]
    rfl
  case pmm =>
    simp (disch := decide) only [Function.update_of_ne, Function.update_self]
    rw [p2]
    rfl
  all_goals rfl

/-! ## The Configuration -/

/-- The configuration of the extensions that `misa` may turn off is valid. -/
lemma check_mutable_misa_eq : check_mutable_misa () = true := by
  unfold check_mutable_misa; simp only [hartSupports]; rfl

/-- The configuration of the vector extensions is valid. -/
lemma check_vext_config_eq : check_vext_config () = true := by
  unfold check_vext_config; simp only [hartSupports]; rfl

set_option maxHeartbeats 4000000 in
/-- The model's configuration is valid, with ZisK's memory regions. -/
lemma interpret_config_is_valid (s : RvState) (h : s.regs .pma_regions = ziskRegions) :
    interpret fi pick (config_is_valid ()) s = .ok true s := by
  unfold config_is_valid
  simp only [check_mutable_misa_eq, check_vext_config_eq]
  -- the regions are read off a state that holds them
  rw [← RvState.set_self s _ _ h]
  rfl

/-! ## The Reset -/

/-- `misa`'s number. -/
lemma csr_name_map_backwards_misa : csr_name_map_backwards "misa" = pure 0x301#12 := by
  unfold csr_name_map_backwards; rfl

/-- `mstatus`'s number. -/
lemma csr_name_map_backwards_mstatus : csr_name_map_backwards "mstatus" = pure 0x300#12 := by
  unfold csr_name_map_backwards; rfl

/-- `mcause`'s number. -/
lemma csr_name_map_backwards_mcause : csr_name_map_backwards "mcause" = pure 0x342#12 := by
  unfold csr_name_map_backwards; rfl

/-- A loop over an integer range whose every iteration goes on and only sets the register `R`
only sets `R`. -/
lemma interpret_intRange_loop (R : Register) (range : IntRange)
    (f : (i : Int) → i ∈ range → Unit → SailM (ForInStep Unit))
    (hf : ∀ i h s, ∃ v, interpret fi pick (f i h ()) s = .ok (.yield ()) (s.set R v)) :
    ∀ i hs s, ∃ v, interpret fi pick (IntRange.forIn'.loop range f () i hs) s =
      .ok () (s.set R v) := by
  intro i hs
  induction (), i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs h ih =>
    -- an iteration, then the rest of the loop
    intro s
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true h)]
    obtain ⟨v, hv⟩ := hf i h s
    obtain ⟨w, hw⟩ := ih () (s.set R v)
    refine ⟨w, ?_⟩
    rw [interpret_bind_ok _ _ _ _ _ hv]
    exact hw.trans (by rw [RvState.set_set])
  | case2 b i hs h =>
    -- the end of the range
    intro s
    refine ⟨s.regs R, ?_⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false h),
      RvState.set_self _ _ _ rfl]
    rfl

/-- Resetting the PMP entries sets only `pmpcfg_n`. -/
lemma interpret_reset_pmp (s : RvState) :
    ∃ v, interpret fi pick (reset_pmp ()) s = .ok () (s.set .pmpcfg_n v) := by
  unfold reset_pmp
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  refine Exists.imp (fun v hv => (interpret_bind_ok _ _ _ _ _ hv).trans rfl)
    (interpret_intRange_loop (fi := fi) (pick := pick) .pmpcfg_n _ _ ?_ _ _ s)
  exact fun _ _ _ => ⟨_, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- Sail's reset succeeds. It leaves the hart running in machine mode, M and B on, no landing pad
expected, `mstatus.MPRV` off, and the memory, the regions, the HTIF device, the triggers and pointer
masking as they were. -/
lemma interpret_reset (s : RvState) :
    ∃ s', interpret fi pick (reset ()) s = .ok () s' ∧ s'.mem = s.mem ∧
      s'.regs .hart_state = .HART_ACTIVE () ∧ s'.regs .cur_privilege = .Machine ∧
      s'.regs .elp = landing_pad_bits_backwards .NO_LP_EXPECTED ∧
      _get_Misa_M (s'.regs .misa) = 1#1 ∧ _get_Misa_B (s'.regs .misa) = 1#1 ∧
      s'.regs .pma_regions = s.regs .pma_regions ∧
      s'.regs .htif_tohost_base = s.regs .htif_tohost_base ∧
      s'.regs .written_trigger_index = s.regs .written_trigger_index ∧
      _get_Mstatus_MPRV (s'.regs .mstatus) = 0#1 ∧
      _get_Seccfg_PMM (s'.regs .mseccfg) = _get_Seccfg_PMM (s.regs .mseccfg) := by
  refine ⟨?s, ?h, ?mem, ?hart, ?priv, ?elp, ?mM, ?mB, ?reg, ?htif, ?trig, ?mprv, ?pmm⟩
  case h =>
    -- the reset's parts, in an order that leaves no part folded
    unfold reset reset_sys reset_tvecs read_mstatus long_csr_write_callback reset_misa
      reset_mideleg cancel_reservation reset_stateen reset_vmem reset_TLB reset_elp
      legalize_mstateen0 legalize_hstateen0 legalize_sstateen0
    unfold get_hstateen_mask get_sstateen_mask
    unfold get_mstateen get_hstateen
    unfold read_mstateen0 is_mstateen_accessible is_hstateen_accessible
    unfold legalize_mstateen0
    simp only [freeM_bind_assoc, hartSupports, Bool.false_eq_true, ↓reduceIte,
      currentlyEnabled_h, currentlyEnabled_s, currentlyEnabled_sdtrig,
      currentlyEnabled_sscsrind, currentlyEnabled_ssqosid, currentlyEnabled_ssdbltrp,
      csr_name_write_callback, csr_name_map_backwards_misa, csr_name_map_backwards_mstatus,
      csr_name_map_backwards_mcause]
    -- each step, then the state simplified, so that a register read is its value
    repeat (sail_rfl; try simp (disch := decide) only [Function.update_self, Function.update_of_ne])
    sail_step (interpret_reset_pmp _).choose_spec
    repeat (sail_rfl; try simp (disch := decide) only [Function.update_self, Function.update_of_ne])
    rfl
  all_goals simp (disch := decide) only [RvState.set, Function.update_self, Function.update_of_ne]
  -- `mstatus.MPRV` cleared, `mseccfg.PMM` as it was
  case mprv =>
    generalize s.regs Register.mstatus = m
    simp only [_get_Mstatus_MPRV, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.extractLsb]
    bv_decide
  case pmm =>
    generalize s.regs Register.mseccfg = m
    simp only [_get_Seccfg_PMM, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      Sail.BitVec.extractLsb, bool_to_bit, bool_bit_forwards]
    bv_decide
  -- `misa`'s bits M and B, written whatever it held
  all_goals
    generalize s.regs Register.misa = m
    simp only [_get_Misa_M, _get_Misa_B, _get_Misa_E, Sail.BitVec.updateSubrange,
      Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb, bool_to_bit, bool_bit_forwards]
    bv_decide

/-- Sail's initialisation of the model, with ZisK's memory regions: the configuration is valid,
then the reset. -/
lemma interpret_init_model (s : RvState) (h : s.regs .pma_regions = ziskRegions) :
    ∃ s', interpret fi pick (init_model "") s = .ok () s' ∧ s'.mem = s.mem ∧
      s'.regs .hart_state = .HART_ACTIVE () ∧ s'.regs .cur_privilege = .Machine ∧
      s'.regs .elp = landing_pad_bits_backwards .NO_LP_EXPECTED ∧
      _get_Misa_M (s'.regs .misa) = 1#1 ∧ _get_Misa_B (s'.regs .misa) = 1#1 ∧
      s'.regs .pma_regions = s.regs .pma_regions ∧
      s'.regs .htif_tohost_base = s.regs .htif_tohost_base ∧
      s'.regs .written_trigger_index = s.regs .written_trigger_index ∧
      _get_Mstatus_MPRV (s'.regs .mstatus) = 0#1 ∧
      _get_Seccfg_PMM (s'.regs .mseccfg) = _get_Seccfg_PMM (s.regs .mseccfg) := by
  obtain ⟨s', hs', rest⟩ := interpret_reset (fi := fi) (pick := pick) s
  refine ⟨s', ?_, rest⟩
  unfold init_model
  sail_step interpret_config_is_valid s h
  sail_rfl
  exact hs'

/-! ## ZisK's Conventions -/

/-- ZisK's general registers at the start of a program that returns to `ra0`: `ra` = `ra0`, `a0`
the input's address, `a1` the output's, the others 0. -/
def startX (ra0 : BitVec 64) (j : ℕ) : BitVec 64 :=
  if j = 1 then ra0 else if j = 10 then BitVec.ofNat 64 INPUT_ADDR
  else if j = 11 then BitVec.ofNat 64 OUTPUT_ADDR else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- ZisK's conventions set the general registers, the pc, `mtvec`, `mie` and `mip`, and nothing
else. -/
lemma interpret_ziskStart (entry ra0 : BitVec 64) (s : RvState) :
    ∃ s', interpret fi pick (ziskStart entry ra0) s = .ok () s' ∧ s'.mem = s.mem ∧
      s'.regs .PC = entry ∧ s'.regs .mtvec = TRAP_ADDR ∧ s'.regs .mie = 0 ∧ s'.regs .mip = 0 ∧
      (∀ r, r ∉ [Register.PC, .nextPC, .mtvec, .mie, .mip] → ¬ IsXReg r → s'.regs r = s.regs r) ∧
      ∀ j, 1 ≤ j → j < 32 → s'.x j = startX ra0 j := by
  refine ⟨?s, ?h, ?mem, ?pc, ?mtvec, ?mie, ?mip, ?frame, ?x⟩
  case h =>
    unfold ziskStart
    repeat sail_rfl
    rfl
  case x =>
    intro j h1 h2
    interval_cases j <;> rfl
  case frame =>
    intro r h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    unfold IsXReg at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    simp only [Function.update_of_ne, h1, h2, ne_eq, not_false_eq_true]
  all_goals rfl

/-! ## The Start -/

/-- The start's program succeeds from any register file, and leaves a state ready to step, with
traps to `TRAP_ADDR`, the memory it was given, the pc at the entry, and ZisK's registers. -/
lemma interpret_start (entry ra0 : BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n)
    (regs0 : (r : Register) → RegisterType r) (mem0 : ℕ → BitVec 8) :
    ∃ s, interpret 0 pick (do sail_model_init (); init_model ""; ziskStart entry ra0)
        ⟨regs0, mem0⟩ = .ok () s ∧
      s.Ready ∧ s.regs .mtvec = TRAP_ADDR ∧ s.mem = mem0 ∧ s.regs .PC = entry ∧
      ∀ j, 1 ≤ j → j < 32 → s.x j = startX ra0 j := by
  obtain ⟨s1, h1, m1, r1, t1, w1, pm1⟩ :=
    interpret_sail_model_init (fi := 0) (pick := pick) regs0 mem0
  obtain ⟨s2, h2, m2, a2, p2, e2, mM, mB, r2, t2, w2, mp2, pm2⟩ :=
    interpret_init_model (fi := 0) (pick := pick) s1 r1
  obtain ⟨s3, h3, m3, pc3, mt3, mie3, mip3, fr3, x3⟩ :=
    interpret_ziskStart (fi := 0) (pick := pick) entry ra0 s2
  refine ⟨s3, ?_, ⟨?_, ?_, mip3, mie3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, mt3,
    m3.trans (m2.trans m1), pc3, x3⟩
  · rw [interpret_bind_ok _ _ _ _ _ h1, interpret_bind_ok _ _ _ _ _ h2]; exact h3
  -- what ZisK's conventions leave as the reset left it
  all_goals rw [fr3 _ (by decide) (by decide)]
  exacts [p2, a2, r2.trans r1, t2.trans t1, e2, w2.trans w1, mM, mB, mp2, pm2.trans pm1]

/-- What every start is. -/
lemma IsStart.facts {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) :
    s.Ready ∧ s.regs .mtvec = TRAP_ADDR ∧ s.mem = mem0 ∧ s.regs .PC = entry ∧
      ∀ j, 1 ≤ j → j < 32 → s.x j = startX ra0 j := by
  obtain ⟨pick, regs0, h⟩ := hs
  obtain ⟨s', h', facts⟩ := interpret_start entry ra0 pick regs0 mem0
  rw [h'] at h
  cases h
  exact facts

/-- A start is ready to step. -/
lemma IsStart.ready {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) : s.Ready := hs.facts.1

/-- A start traps to `TRAP_ADDR`. -/
lemma IsStart.mtvec {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) : s.regs .mtvec = TRAP_ADDR := hs.facts.2.1

/-- A start holds the memory it was given. -/
lemma IsStart.mem {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) : s.mem = mem0 := hs.facts.2.2.1

/-- A start is at the entry. -/
lemma IsStart.pc {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) : s.regs .PC = entry := hs.facts.2.2.2.1

/-- A start has ZisK's general registers. -/
lemma IsStart.x {entry ra0 : BitVec 64} {mem0 : ℕ → BitVec 8} {s : RvState}
    (hs : IsStart entry ra0 mem0 s) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < 32) :
    s.x j = startX ra0 j := hs.facts.2.2.2.2 j h1 h2

/-- The machine has a start: Sail's initialisation succeeds, whatever the register file it starts
from. -/
lemma isStart_exists (entry ra0 : BitVec 64) (mem0 : ℕ → BitVec 8) :
    ∃ s, IsStart entry ra0 mem0 s := by
  obtain ⟨s, h, -⟩ :=
    interpret_start entry ra0 (fun _ h => ⟨0, h⟩) (fun r => by cases r <;> exact default) mem0
  exact ⟨s, _, _, h⟩

end Zisk.RiscV
