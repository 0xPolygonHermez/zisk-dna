import PilLean.Security.System
import PilLean.Examples.Zisk.System
import PilLean.Examples.FibonacciSq.System

/-!
# The trust base

The main theorems depend only on Lean's standard axioms. Each check below fails the build if a
theorem starts to depend on anything else: a `sorry` shows up as `sorryAx`, and a new axiom by
its name. Together these theorems use the soundness proof of every AIR of the examples.
-/

/-- info: 'PilLean.FormalSystem.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.FormalSystem.soundness

/-- info: 'PilLean.Examples.Zisk.ziskSystem_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_ordered

/-- info: 'PilLean.Examples.Zisk.ziskSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_sound

/-- info: 'PilLean.Examples.Zisk.ziskSystem_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_add

/-- info: 'PilLean.Examples.Zisk.ziskSystem_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_xor

/-- info: 'PilLean.Examples.Zisk.ziskSystem_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_and

/-- info: 'PilLean.Examples.Zisk.ziskSystem_fib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_fib

/-- info: 'PilLean.Examples.Zisk.ziskSystem_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.Zisk.ziskSystem_correct

/-- info: 'PilLean.Examples.FibonacciSq.fibonacciSqSystem_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.FibonacciSq.fibonacciSqSystem_ordered

/-- info: 'PilLean.Examples.FibonacciSq.fibonacciSq_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.Examples.FibonacciSq.fibonacciSq_correct
