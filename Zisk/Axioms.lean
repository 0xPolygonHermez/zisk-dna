import Zisk.Correct
import Zisk.Programs.Examples

/-!
# The Trust Base

The final theorem, and what it gives for concrete programs, depend only on Lean's standard axioms.
Each check below fails the build if a theorem starts to depend on anything else: a `sorry` shows up
as `sorryAx`, and a new axiom by its name.

`ziskSystem_run` uses every theorem of the proof that leads to it, so its check covers them too.
The framework's own theorems are checked in `PilLean/Axioms.lean`.
-/

/-- info: 'Zisk.ziskSystem_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.ziskSystem_run

/-- info: 'Zisk.outputs_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.outputs_of_run

/-- info: 'Zisk.Programs.sumProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.sumProg_outputs

/-- info: 'Zisk.Programs.maxProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.maxProg_outputs

/-- info: 'Zisk.Programs.jumpProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.jumpProg_outputs

/-- info: 'Zisk.Programs.echoProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.echoProg_outputs

/-- info: 'Zisk.Programs.dataProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.dataProg_outputs

/-- info: 'Zisk.Programs.guardProg_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Zisk.Programs.guardProg_outputs
