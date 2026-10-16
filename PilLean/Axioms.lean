import PilLean.Security.System
import PilLean.Std.RangeTable

/-!
# The trust base

The framework's main theorems depend only on Lean's standard axioms. Each check below fails the
build if a theorem starts to depend on anything else: a `sorry` shows up as `sorryAx`, and a new
axiom by its name.
-/

/-- info: 'PilLean.Air.soundness_of_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Air.soundness_of_rows

/-- info: 'PilLean.FormalSystem.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.FormalSystem.soundness

/-- info: 'PilLean.Std.rangeTableAir_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Std.rangeTableAir_soundness
