import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Channel
import Zisk.Operations
import Zisk.ISA.Operations
import PilLean.Utils.ZMod
import PilLean.Utils.Bytes

/-!
# The Meaning of the Operation Bus

What a message on `OPERATION_BUS_ID` means. Every ZisK AIR that proves or assumes operations
(Main, Binary, BinaryAdd, Arith, …) is checked against this one channel.

A message means something only for the supported operations (`supportedOps`), the ones a
valid program may run: on 32-bit operand limbs, such an operation has 32-bit result limbs, and
`OpSpec` says what it computes and the flag it returns. A message of any other operation promises
nothing, so an AIR that may push one has nothing to prove about it until it is supported.
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-! ## The Channel -/

/-- What the operation computes, the flag it returns, and what it says about the public outputs. -/
def OpSpec (publics : ℕ → ZMod p) (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p) ∧ OpPublic publics op.val a b

/-- What a supported operation computes, read off its op code. -/
lemma opSpec_iff (hp : 2 ^ 8 < p) {publics : ℕ → ZMod p} {o : ℕ} (ho : o ∈ supportedOps)
    {a b c : ℕ} {flag : ZMod p} :
    OpSpec publics (o : ZMod p) a b c flag ↔
      c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) ∧ OpPublic publics o a b := by
  have := lt_of_mem_supportedOps ho
  simp [OpSpec, val_natCast_of_lt (show o < p by omega)]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]`: if the operation is supported and its
operands are 32-bit limbs, so is its result, and it is what the operation computes. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate publics v :=
    v[0].val ∈ supportedOps →
      v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
        v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
          OpSpec publics v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk
