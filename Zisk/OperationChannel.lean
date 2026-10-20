import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Channel
import Zisk.Operations
import PilLean.Utils.ZMod

/-!
# The meaning of the operation bus

What a message on `OPERATION_BUS_ID` means. Every ZisK AIR that proves or assumes operations
(Main, Binary, BinaryAdd, Arith, …) is checked against this one channel.

The meaning is split in two:

* the bus's conventions, common to every operation: operands and result are 64-bit values in
  two 32-bit limbs, and if the operand limbs are 32-bit so are the result limbs;
* `OpSpec`, what each operation computes.
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- What operation `op` computes, for 64-bit operands `a`, `b` and result `c`.

Operations not modelled yet carry no meaning (`True`): an AIR that assumes one learns nothing
from it. -/
def OpSpec (op : ZMod p) (a b c : ℕ) : Prop :=
  if op = (OP_ADD : ZMod p) then c = (a + b) % 2 ^ 64
  else if op = (OP_XOR : ZMod p) then c = a ^^^ b
  else if op = (OP_AND : ZMod p) then c = a &&& b
  else True

theorem opSpec_add {a b c : ℕ} :
    OpSpec (OP_ADD : ZMod p) a b c ↔ c = (a + b) % 2 ^ 64 := by
  simp [OpSpec]

/-- Reading `OpSpec` for xor needs the op codes to be different field elements. -/
theorem opSpec_xor (hp : OP_XOR < p) {a b c : ℕ} :
    OpSpec (OP_XOR : ZMod p) a b c ↔ c = a ^^^ b := by
  have hne : (OP_XOR : ZMod p) ≠ OP_ADD := by
    intro h
    have := natCast_inj hp (by simp [OP_ADD, OP_XOR] at hp ⊢; omega) h
    simp [OP_ADD, OP_XOR] at this
  simp [OpSpec, hne]

/-- The and and xor op codes are different field elements. -/
theorem opAnd_ne_opXor (hp : OP_XOR < p) : (OP_AND : ZMod p) ≠ OP_XOR := by
  intro h
  have := natCast_inj (by simp [OP_AND, OP_XOR] at hp ⊢; omega) hp h
  simp [OP_AND, OP_XOR] at this

/-- Reading `OpSpec` for and needs its op code to differ, as a field element, from the ones
checked before it. -/
theorem opSpec_and (hp : OP_XOR < p) {a b c : ℕ} :
    OpSpec (OP_AND : ZMod p) a b c ↔ c = a &&& b := by
  have hadd : (OP_AND : ZMod p) ≠ OP_ADD := by
    intro h
    have := natCast_inj (by simp [OP_AND, OP_XOR] at hp ⊢; omega)
      (by simp [OP_ADD, OP_XOR] at hp ⊢; omega) h
    simp [OP_ADD, OP_AND] at this
  have hxor : (OP_AND : ZMod p) ≠ OP_XOR := by
    intro h
    have := natCast_inj (by simp [OP_AND, OP_XOR] at hp ⊢; omega) hp h
    simp [OP_AND, OP_XOR] at this
  simp [OpSpec, hadd, hxor]

/-- What operation `op` computes on 64-bit values, for the operations modelled so far. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_ADD then (a + b) % 2 ^ 64
  else if op = OP_XOR then a ^^^ b
  else if op = OP_AND then a &&& b
  else 0

/-- For a modelled operation, `OpSpec` says the result is `opResult`. -/
theorem opSpec_iff (hp : OP_XOR < p) {o : ℕ} (ho : o = OP_ADD ∨ o = OP_XOR ∨ o = OP_AND)
    {a b c : ℕ} : OpSpec (o : ZMod p) a b c ↔ c = opResult o a b := by
  rcases ho with rfl | rfl | rfl
  · rw [opSpec_add]; simp [opResult]
  · rw [opSpec_xor hp]; simp [opResult, OP_ADD, OP_XOR]
  · rw [opSpec_and hp]; simp [opResult, OP_ADD, OP_XOR, OP_AND]

/-- The flag operation `op` returns. -/
def OpFlag (op flag : ZMod p) : Prop :=
  if op = (OP_ADD : ZMod p) then flag = 0
  else if op = (OP_XOR : ZMod p) then flag = 0
  else if op = (OP_AND : ZMod p) then flag = 0
  else True

/-- A flag of 0 is right for every operation modelled so far, and says nothing about the
others. -/
@[simp] theorem opFlag_zero (op : ZMod p) : OpFlag op 0 := by
  unfold OpFlag
  split_ifs <;> trivial

/-- The flag of a modelled operation is 0. -/
theorem opFlag_eq_zero {o : ℕ} (ho : o = OP_ADD ∨ o = OP_XOR ∨ o = OP_AND) {flag : ZMod p}
    (h : OpFlag (o : ZMod p) flag) : flag = 0 := by
  unfold OpFlag at h
  rcases ho with rfl | rfl | rfl <;> split_ifs at h <;> first | exact h | exact absurd rfl ‹_›

/-- What operation `op` returns as its flag, on 64-bit values: 0 for the operations modelled so
far. -/
def opFlag (_op _a _b : ℕ) : ℕ := 0

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]` channel. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate _ v :=
    v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
    v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
      OpSpec v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) ∧ OpFlag v[0] v[7]

end Zisk
