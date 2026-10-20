import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Channel
import Zisk.Operations
import PilLean.Utils.ZMod
import PilLean.Utils.Bytes

/-!
# The meaning of the operation bus

What a message on `OPERATION_BUS_ID` means. Every ZisK AIR that proves or assumes operations
(Main, Binary, BinaryAdd, Arith, …) is checked against this one channel.

The meaning is split in two:

* the bus's conventions, common to every operation: operands and result are 64-bit values in
  two 32-bit limbs, and if the operand limbs are 32-bit so are the result limbs;
* `OpSpec`, what each operation computes, and the flag it returns.
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- The external operations modelled so far. -/
def modelledOps : List ℕ := [OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ]

/-- What operation `op` computes on 64-bit values, for the operations modelled so far. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_ADD then (a + b) % 2 ^ 64
  else if op = OP_XOR then a ^^^ b
  else if op = OP_AND then a &&& b
  else if op = OP_LTU then (if a < b then 1 else 0)
  else if op = OP_LT then (if toSigned64 a < toSigned64 b then 1 else 0)
  else if op = OP_EQ then (if a = b then 1 else 0)
  else 0

/-- The flag operation `op` returns. -/
def opFlag (op a b : ℕ) : ℕ :=
  if op = OP_LTU ∨ op = OP_LT ∨ op = OP_EQ then opResult op a b else 0

/-- What operation `op` computes, for 64-bit operands `a`, `b`, result `c` and flag `flag`. -/
def OpSpec (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  op.val ∈ modelledOps → c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p)

/-- What a modelled operation computes, read off its op code. -/
theorem opSpec_iff (hp : 2 ^ 8 < p) {o : ℕ} (ho : o ∈ modelledOps) {a b c : ℕ}
    {flag : ZMod p} :
    OpSpec (o : ZMod p) a b c flag ↔ c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) := by
  have : o < 2 ^ 8 := by
    simp [modelledOps, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ] at ho
    omega
  simp [OpSpec, val_natCast_of_lt (show o < p by omega), ho]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]` channel. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate _ v :=
    v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
    v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
      OpSpec v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk
