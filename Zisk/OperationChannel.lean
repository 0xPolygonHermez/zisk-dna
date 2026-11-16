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
def modelledOps : List ℕ :=
  [OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_PUBOUT,
    OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W]

/-- A 32-bit value sign-extended to 64 bits: `x as i32 as u64`. -/
def sext32 (x : ℕ) : ℕ := if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32)

/-- The high 64 bits of a 128-bit integer, as an unsigned value: `(x >> 64) as u64`, with an
arithmetic shift. -/
def high64 (x : ℤ) : ℕ := (x / 2 ^ 64 % 2 ^ 64).toNat

/-- The number of public outputs. -/
def NUM_PUBLIC_OUTPUTS : ℕ := 32

/-- The `i`-th public output. -/
def publicOutput (publics : ℕ → ZMod p) (i : ℕ) : ℕ := limbs (publics (2 * i)) (publics (2 * i + 1))

/-- What operation `op` on `a`, `b` says about the public outputs: a `PUBOUT` writes, to an index
`a` below `NUM_PUBLIC_OUTPUTS`, the public output `b`. -/
def OpPublic (publics : ℕ → ZMod p) (op a b : ℕ) : Prop :=
  op = OP_PUBOUT → a < NUM_PUBLIC_OUTPUTS ∧ b = publicOutput publics a

/-- Operations other than `PUBOUT` say nothing about the public outputs. -/
theorem opPublic_of_ne {publics : ℕ → ZMod p} {op a b : ℕ} (h : op ≠ OP_PUBOUT) :
    OpPublic publics op a b :=
  fun h' => absurd h' h

/-- What multiplication `op` computes on 64-bit values. The low 64 bits of a product are the same,
signed or unsigned. -/
def mulResult (op a b : ℕ) : ℕ :=
  if op = OP_MULU then a * b % 2 ^ 64
  else if op = OP_MULUH then a * b / 2 ^ 64
  else if op = OP_MULSUH then high64 (toSigned64 a * b)
  else if op = OP_MUL then a * b % 2 ^ 64
  else if op = OP_MULH then high64 (toSigned64 a * toSigned64 b)
  else if op = OP_MUL_W then sext32 (a * b % 2 ^ 32)
  else 0

/-- What operation `op` computes on 64-bit values, for the operations modelled so far. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_ADD then (a + b) % 2 ^ 64
  else if op = OP_XOR then a ^^^ b
  else if op = OP_AND then a &&& b
  else if op = OP_LTU then (if a < b then 1 else 0)
  else if op = OP_LT then (if toSigned64 a < toSigned64 b then 1 else 0)
  else if op = OP_GT then (if toSigned64 b < toSigned64 a then 1 else 0)
  else if op = OP_EQ then (if a = b then 1 else 0)
  else if op = OP_LT_ABS_NP then (if 2 ^ 64 - a < b then 1 else 0)
  else if op = OP_LT_ABS_PN then (if a < 2 ^ 64 - b then 1 else 0)
  else if op = OP_PUBOUT then b
  else mulResult op a b

/-- The flag operation `op` returns. -/
def opFlag (op a b : ℕ) : ℕ :=
  if op = OP_LTU ∨ op = OP_LT ∨ op = OP_GT ∨ op = OP_EQ ∨ op = OP_LT_ABS_NP ∨ op = OP_LT_ABS_PN then
    opResult op a b
  else 0

/-- What the operation computes. -/
def OpSpec (publics : ℕ → ZMod p) (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  op.val ∈ modelledOps → c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p) ∧
    OpPublic publics op.val a b

/-- Every modelled op code fits in a byte. -/
theorem lt_of_mem_modelledOps {o : ℕ} (ho : o ∈ modelledOps) : o < 2 ^ 8 := by
  simp [modelledOps, OP_ADD, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP,
    OP_LT_ABS_PN, OP_PUBOUT, OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W] at ho
  omega

/-- What a modelled operation computes, read off its op code. -/
theorem opSpec_iff (hp : 2 ^ 8 < p) {publics : ℕ → ZMod p} {o : ℕ} (ho : o ∈ modelledOps)
    {a b c : ℕ} {flag : ZMod p} :
    OpSpec publics (o : ZMod p) a b c flag ↔
      c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) ∧ OpPublic publics o a b := by
  have := lt_of_mem_modelledOps ho
  simp [OpSpec, val_natCast_of_lt (show o < p by omega), ho]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]` channel. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate publics v :=
    v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
    v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
      OpSpec publics v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk
