-- IR: an AIR as data (expressions, columns, constraints, bus terms)
import PilLean.IR.Expr
import PilLean.IR.Air

-- Semantics: interactions and bus balance, evaluating an AIR on an instance (constraints and the
-- interactions it adds), and what the verifier accepts from a system of AIRs
import PilLean.Semantics.Interaction
import PilLean.Semantics.Air
import PilLean.Semantics.System

-- Security: channels (guarantees and requirements), ranks, soundness of one AIR, and of a system
-- of AIRs
import PilLean.Security.Channel
import PilLean.Security.Air
import PilLean.Security.System
import PilLean.Security.BusTerm

-- Arguments: proof arguments that need no AIR: chains of segments by counting, the offline
-- memory check, a clock that does not repeat, relays on a counted bus, and chains of links
import PilLean.Arguments.Chain
import PilLean.Arguments.Links
import PilLean.Arguments.Memory
import PilLean.Arguments.Clock
import PilLean.Arguments.Relay

-- Std: the PIL std library (lookups, permutations, direct updates, range checks, range tables)
import PilLean.Std.Lookup
import PilLean.Std.Permutation
import PilLean.Std.Direct
import PilLean.Std.RangeCheck
import PilLean.Std.RangeTable
import PilLean.Std.Fixed

-- Utils: arithmetic in `ZMod p` and on bytes, and flat maps of lists
import PilLean.Utils.ZMod
import PilLean.Utils.Bytes
import PilLean.Utils.ByteRuns
import PilLean.Utils.Windows
import PilLean.Utils.List

-- The trust base: the framework's theorems depend only on Lean's standard axioms
import PilLean.Axioms

/-!
# PIL Lean

The framework, in one import: AIRs as data (`IR`), what the verifier checks (`Semantics`), what a
proof adds (`Security`), proof arguments on lists (`Arguments`), the PIL std library with its
range tables (`Std`), and arithmetic lemmas (`Utils`).
-/
