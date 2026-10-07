import PilLean.Security.Air
import PilLean.Examples.Std.Lookup
import PilLean.Examples.Zisk.Operations
import PilLean.Examples.Utils.ZMod

/-!
# The ROM

A reduced ZisK ROM: the program, one operation per step, as a table that Main looks up by
program counter.

```
airtemplate Rom(const int N, const int program[N]) {
    col fixed PC = [0..N-1];
    col fixed OP = program;
    col witness multiplicity;
    lookup_proves(ROM_BUS_ID, [PC, OP], multiplicity);
}
```

Row `r` proves `[r, program r]`: step `r` of the program runs operation `program r`.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

variable {p : ℕ}

/-- Messages `[pc, op]` of the ROM of `program`, which has `size` steps: `pc` is a step of the
program and `op` its operation. -/
def romChannel (program : ℕ → ℕ) (size : ℕ) : Channel (ZMod p) where
  name := "rom"
  arity := 2
  Guarantees _ v := v[0].val < size ∧ v[1] = (program v[0].val : ZMod p)

/-! ## Looking up the ROM -/

/-- `lookup_assumes(ROM_BUS_ID, [pc, op])` -/
@[simp] def romLookup (pc op : Expr) : BusTerm :=
  lookupAssumes ROM_BUS_ID [pc, op]

/-- What a ROM lookup lets its AIR assume: `pc` is a step of the program and `op` its
operation. -/
theorem romLookup_guarantees {program : ℕ → ℕ} {size : ℕ} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw)
    {pc op : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((romLookup pc op).eval env i).Guarantees (channels (romLookup pc op).busId) publics) :
    (pc.eval env i).val < size ∧ op.eval env i = (program (pc.eval env i).val : ZMod p) := by
  simp only [romLookup, lookupAssumes] at g
  rw [h_rom] at g
  simpa [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, romChannel,
    Interaction.msgVector, Interaction.SameSize] using g

/-- A lookup is a pull: it adds no requirement. -/
theorem romLookup_requirements {program : ℕ → ℕ} {size : ℕ} {channels : Channels (ZMod p)}
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw)
    (pc op : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((romLookup pc op).eval env i).Requirements (channels (romLookup pc op).busId) publics := by
  simp only [romLookup, lookupAssumes]
  rw [h_rom]
  intro _ hne
  simp [BusTerm.eval, BusKind.sign] at hne

/-! ## The table -/

/-- The ROM of `program`, which has `size` steps: one row per step. -/
def romAir (program : ℕ → ℕ) (size : ℕ) : Air where
  name := "Rom"
  N := size
  witness := ["multiplicity"]
  fixed := [{ name := "PC", value := fun r => (r : ℤ) },
    { name := "OP", value := fun r => (program r : ℤ) }]
  busTerms := [lookupProves ROM_BUS_ID [.fixed 0 0, .fixed 1 0] (.witness 0 0)]

/-- The ROM is sound in every system that gives its bus the meaning `romChannel program size`,
when every step number is below `p`. -/
theorem romAir_soundness (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw) (hsize : size ≤ p) :
    (romAir program size).Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, romAir] at hx
    subst hx
    show Interaction.Requirements (channels ROM_BUS_ID) _ _
    rw [h_rom]
    intro _ _ _
    have hi : i < size := hi
    have r : rowAt size i 0 = i := rowAt_zero hi
    simp [BusTerm.eval, Channel.toRaw, romChannel, Interaction.msgVector, Air.env, r,
      val_natCast_of_lt (show i < p by omega), hi]
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, romAir] at hx
  · intros
    trivial

/-- The ROM as a formal AIR of any system that gives its bus the meaning
`romChannel program size`. -/
def romFormal (program : ℕ → ℕ) (size : ℕ) (channels : Channels (ZMod p))
    (h_rom : channels ROM_BUS_ID = (romChannel program size).toRaw) (hsize : size ≤ p) :
    FormalAir (ZMod p) channels where
  air := romAir program size
  guaranteeBuses := []
  soundness := romAir_soundness program size channels h_rom hsize

end PilLean.Examples.Zisk
