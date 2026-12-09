import Zisk.RiscV.Interpret

/-!
# The Extensions that are Off

The model asks whether an extension is enabled (`currentlyEnabled`) wherever it matters: in the
decoder, in a step. ZisK's profile leaves these out, so the answer is no, whatever the state.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

/-- Zihintpause (the `pause` hint) is off. -/
lemma currentlyEnabled_zihintpause : currentlyEnabled .Ext_Zihintpause = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Zihintntl (the non-temporal access hints) is off. -/
lemma currentlyEnabled_zihintntl : currentlyEnabled .Ext_Zihintntl = pure false := by
  rw [currentlyEnabled]; simp [hartSupports]

/-- Zicfilp (landing pads) is off. -/
lemma currentlyEnabled_zicfilp : currentlyEnabled .Ext_Zicfilp = pure false := by
  rw [currentlyEnabled]; simp [hartSupports, andM, currentlyEnabled]; rfl

/-- Ziccif (aligned instruction fetches are atomic) is off: sail-riscv fetches an instruction in two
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

end Zisk.RiscV
