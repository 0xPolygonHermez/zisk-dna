import Mathlib.Data.Nat.Notation

/-!
# Shared definitions

Names the AIRs and the system of FibonacciSq share: the buses, and the public inputs by index
in declaration order. The public inputs belong to the proof as a whole: every instance of every AIR
sees the same ones, and the AIRs read them in their constraints, so they are defined here, below the
AIRs.

```
public in1;
public in2;
public out;
public module;
```
-/

namespace PilLean.Examples.FibonacciSq

/-- The bus ID of the module bus, `MODULE_ID` in the PIL. -/
def MODULE_BUS_ID : ℕ := 1

/-- The bus ID of the input/output bus, `IO_ID` in the PIL. -/
def IO_BUS_ID : ℕ := 2

/-! ## Public inputs -/

/-- `in1`: the first value of the sequence. -/
def IN1 : ℕ := 0
/-- `in2`: the second value of the sequence. -/
def IN2 : ℕ := 1
/-- `out`: the last value of the sequence. -/
def OUT : ℕ := 2
/-- `module`: the modulus every step reduces by. -/
def MODULE : ℕ := 3

end PilLean.Examples.FibonacciSq
