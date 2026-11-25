-- Isolated AIRs: local soundness only
-- IsZero: pure constraints, sound over any field
import Examples.IsZero
-- Padding: a once-per-instance term that is a push in disguise
import Examples.Padding
-- A counter: constraints across rows, proved by induction over the rows
import Examples.Counter
-- Limbs: from equations in the field to equations on numbers, by range checks
import Examples.Limbs
-- Selector: an `assumes` whose selector is not boolean is a push in disguise
import Examples.Selector

-- Systems
-- Doubling: the smallest system, one AIR proving facts on a bus and another assuming them
import Examples.Doubling
-- The Liar AIR: locally sound in the naive sense, but sound for no rank; its system is not sound
import Examples.Liar
-- FibonacciSq: squares modulo a public module, with inputs and output through a global term
import Examples.FibonacciSq.System
-- SharedBus: an AIR relies on some messages of a bus and proves others, of higher rank
import Examples.SharedBus
-- Permutation: a counted bus, whose meaning comes from counting: one column permutes another
import Examples.Permutation
-- Segments: a run split into segments, chained by counting on a continuation bus
import Examples.Segments
