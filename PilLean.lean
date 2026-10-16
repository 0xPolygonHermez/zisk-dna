-- IR: an AIR as data (expressions, columns, constraints, bus terms)
import PilLean.IR.Expr
import PilLean.IR.Air

-- Semantics: interactions and bus balance, evaluating an AIR on an instance (constraints and the
-- interactions it adds), and what the verifier accepts from a system of AIRs
import PilLean.Semantics.Interaction
import PilLean.Semantics.Air
import PilLean.Semantics.System

-- Security: channels (guarantees and requirements), soundness of one AIR, and of an ordered
-- system of AIRs
import PilLean.Security.Channel
import PilLean.Security.Air
import PilLean.Security.System

-- Examples: the ZisK system
import PilLean.Examples.Zisk.System

-- Examples: FibonacciSq, squares modulo a public module
import PilLean.Examples.FibonacciSq.System

-- The trust base: the main theorems depend only on Lean's standard axioms
import PilLean.Axioms
