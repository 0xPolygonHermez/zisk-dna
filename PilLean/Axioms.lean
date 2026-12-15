import PilLean.Security.System
import PilLean.Arguments.Chain
import PilLean.Arguments.Links
import PilLean.Arguments.Memory
import PilLean.Arguments.Clock
import PilLean.Arguments.Relay
import PilLean.Std.RangeTable

/-!
# The Trust Base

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

/-- info: 'PilLean.pushesOn_perm_pullsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.pushesOn_perm_pullsOn

/-- info: 'PilLean.chain_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.chain_of_counts

/-- info: 'PilLean.chain_of_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.chain_of_links

/-- info: 'PilLean.keyed_chains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.keyed_chains

/-- info: 'PilLean.reads_of_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.reads_of_log

/-- info: 'PilLean.chain_of_counts_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.chain_of_counts_open

/-- info: 'PilLean.exists_perm_of_segments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PilLean.exists_perm_of_segments

/-- info: 'PilLean.reads_of_logFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.reads_of_logFrom

/-- info: 'PilLean.loads_of_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.loads_of_log

/-- info: 'PilLean.chain_of_counts_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.chain_of_counts_mod

/-- info: 'PilLean.reads_lastWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.reads_lastWrite

/-- info: 'PilLean.reads_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.reads_of_rows

/-- info: 'PilLean.steps_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.steps_distinct

/-- info: 'PilLean.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.resolve

/-- info: 'PilLean.closed_no_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PilLean.closed_no_store
