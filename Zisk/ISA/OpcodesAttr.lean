import Mathlib.Tactic.Basic

/-!
# The `opcodes` Simp Set

The definitions of the op codes (`Zisk.ISA.Opcodes`), unfolded together to decide which operation
an op code is: `simp [opcodes]` turns `OP_LTU = OP_MINU` into `6 = 2`, and so into `False`.
-/

/-- The definitions of the op codes. -/
register_simp_attr opcodes
