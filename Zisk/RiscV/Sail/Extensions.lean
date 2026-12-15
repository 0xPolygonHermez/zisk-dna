import Zisk.RiscV.Sail.Interpret

/-!
# The Extensions, Off and On

The model asks whether an extension is enabled (`currentlyEnabled`) wherever it matters.
ZisK's profile leaves some out, so the answer is no, whatever the state. It
supports the others, and those of them that `misa` can turn off (M, and B with Zba, Zbb and Zbs)
are on when its bits say so.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## The Extensions that are Off -/

/-- Zihintpause (the `pause` hint) is off. -/
lemma currentlyEnabled_zihintpause : currentlyEnabled .Ext_Zihintpause = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Zihintntl (the non-temporal access hints) is off. -/
lemma currentlyEnabled_zihintntl : currentlyEnabled .Ext_Zihintntl = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Zicfilp (landing pads) is off. -/
lemma currentlyEnabled_zicfilp : currentlyEnabled .Ext_Zicfilp = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM, currentlyEnabled]; rfl

/-- Ziccif (aligned instruction fetches are atomic) is off: Sail's RISC-V model fetches an instruction in two
halves. -/
lemma currentlyEnabled_ziccif : currentlyEnabled .Ext_Ziccif = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- The hypervisor extension is off. -/
lemma currentlyEnabled_h : currentlyEnabled .Ext_H = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM]; rfl

/-- Supervisor mode is off. -/
lemma currentlyEnabled_s : currentlyEnabled .Ext_S = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM]; rfl

/-- The debug triggers (Sdtrig) are off. -/
lemma currentlyEnabled_sdtrig : currentlyEnabled .Ext_Sdtrig = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Sscofpmf (counter overflow interrupts) is off. -/
lemma currentlyEnabled_sscofpmf : currentlyEnabled .Ext_Sscofpmf = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM]; rfl

/-- Smcsrind (indirect access to the machine's CSRs) is off. -/
lemma currentlyEnabled_smcsrind : currentlyEnabled .Ext_Smcsrind = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Sscsrind (indirect access to the supervisor's CSRs) is off. -/
lemma currentlyEnabled_sscsrind : currentlyEnabled .Ext_Sscsrind = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports, currentlyEnabled_smcsrind]; rfl

/-- Smcdeleg (delegating the counters to supervisor mode) is off. -/
lemma currentlyEnabled_smcdeleg : currentlyEnabled .Ext_Smcdeleg = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Smmpm (pointer masking in machine mode) is off. -/
lemma currentlyEnabled_smmpm : currentlyEnabled .Ext_Smmpm = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Smnpm (pointer masking in the next mode down) is off. -/
lemma currentlyEnabled_smnpm : currentlyEnabled .Ext_Smnpm = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Ssnpm (pointer masking in supervisor mode) is off. -/
lemma currentlyEnabled_ssnpm : currentlyEnabled .Ext_Ssnpm = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Ssdbltrp (double traps in supervisor mode) is off. -/
lemma currentlyEnabled_ssdbltrp : currentlyEnabled .Ext_Ssdbltrp = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Smdbltrp (double traps in machine mode) is off. -/
lemma currentlyEnabled_smdbltrp : currentlyEnabled .Ext_Smdbltrp = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Zca (the compressed instructions) is off. -/
lemma currentlyEnabled_zca : currentlyEnabled .Ext_Zca = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM]; rfl

/-- Ssqosid (quality-of-service identifiers) is off. -/
lemma currentlyEnabled_ssqosid : currentlyEnabled .Ext_Ssqosid = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Sstc (supervisor timer compare) is off. -/
lemma currentlyEnabled_sstc : currentlyEnabled .Ext_Sstc = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Svadu (hardware updates of the accessed and dirty bits) is off. -/
lemma currentlyEnabled_svadu : currentlyEnabled .Ext_Svadu = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Svpbmt (page-based memory types) is off. -/
lemma currentlyEnabled_svpbmt : currentlyEnabled .Ext_Svpbmt = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Svukte (address-sensitive user mode) is off. -/
lemma currentlyEnabled_svukte : currentlyEnabled .Ext_Svukte = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports, Bool.false_and, Bool.and_false]; rfl

/-- User mode is off. -/
lemma currentlyEnabled_u : currentlyEnabled .Ext_U = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Zicbom (cache-block management) is off. -/
lemma currentlyEnabled_zicbom : currentlyEnabled .Ext_Zicbom = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Zicbop (cache-block prefetches) is off. -/
lemma currentlyEnabled_zicbop : currentlyEnabled .Ext_Zicbop = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Svinval (fine-grained address-translation cache invalidation) is off. -/
lemma currentlyEnabled_svinval : currentlyEnabled .Ext_Svinval = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Zicboz (cache-block zeroing) is off. -/
lemma currentlyEnabled_zicboz : currentlyEnabled .Ext_Zicboz = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-- Zicfiss (shadow stacks) is off. -/
lemma currentlyEnabled_zicfiss : currentlyEnabled .Ext_Zicfiss = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Zkr (the entropy source) is off. -/
lemma currentlyEnabled_zkr : currentlyEnabled .Ext_Zkr = pure false := by
  rw [currentlyEnabled]; simp only [hartSupports]

/-! ## The Extensions that are On -/

/-- M is on when `misa` says so. -/
lemma ce_M (s : RvState) (hM : _get_Misa_M (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_M) s = .ok true s := by
  rw [currentlyEnabled]; simp only [andM, hartSupports]
  sail_rfl; sail_rfl; rw [hM]; rfl

/-- B is on when `misa` says so. -/
lemma ce_B (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_B) s = .ok true s := by
  rw [currentlyEnabled]; simp only [andM, hartSupports]
  sail_rfl; sail_rfl; rw [hB]; rfl

/-- Zmmul is on with M. -/
lemma ce_Zmmul (s : RvState) (hM : _get_Misa_M (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_Zmmul) s = .ok true s := by
  rw [currentlyEnabled]; simp only [orM, hartSupports]
  sail_rfl; exact ce_M s hM

/-- Zba is on with B. -/
lemma ce_Zba (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_Zba) s = .ok true s := by
  rw [currentlyEnabled]; simp only [orM, hartSupports]
  sail_rfl; exact ce_B s hB

/-- Zbb is on with B. -/
lemma ce_Zbb (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_Zbb) s = .ok true s := by
  rw [currentlyEnabled]; simp only [orM, hartSupports]
  sail_rfl; exact ce_B s hB

/-- Zbs is on with B. -/
lemma ce_Zbs (s : RvState) (hB : _get_Misa_B (s.regs .misa) = 1#1) :
    interpret fi pick (currentlyEnabled .Ext_Zbs) s = .ok true s := by
  rw [currentlyEnabled]; simp only [orM, hartSupports]
  sail_rfl; exact ce_B s hB

/-- Zbkb is on: the profile supports it. -/
lemma ce_Zbkb (s : RvState) :
    interpret fi pick (currentlyEnabled .Ext_Zbkb) s = .ok true s := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

/-- Zifencei is on: the profile supports it. -/
lemma ce_Zifencei (s : RvState) :
    interpret fi pick (currentlyEnabled .Ext_Zifencei) s = .ok true s := by
  rw [currentlyEnabled]; simp only [hartSupports]; rfl

end Zisk.RiscV
