-- Isolated AIRs: local soundness only
-- IsZero: pure constraints, sound over any field
import Examples.IsZero
-- Padding: a once-per-instance term that is a push in disguise
import Examples.Padding
-- A counter: constraints across rows, proved by induction over the rows
import Examples.Counter

-- Systems
-- The Liar AIR: locally sound, but not ordered, and its system is not sound
import Examples.Liar
-- A running sum across instances: a state bus with ranks, continuations in miniature
import Examples.RunningSum
-- FibonacciSq: squares modulo a public module, with inputs and output through a global term
import Examples.FibonacciSq.System
