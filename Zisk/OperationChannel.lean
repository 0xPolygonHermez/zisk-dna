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

/-- Reverses the bits of a byte: `x.reverse_bits()`. -/
def revByte (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, x / 2 ^ j % 2 * 2 ^ (7 - j)

/-- Reverses the bits of each of the `n` low bytes of `x`. -/
def brevBytes (n x : ℕ) : ℕ := ∑ k ∈ Finset.range n, revByte (x / 256 ^ k % 256) * 256 ^ k

/-- What binary operation `op` computes on `w`-bit values `a` and `b`. Signed operations read
their operands in two's complement (`toSignedW`). -/
def aluResult (w op a b : ℕ) : ℕ :=
  if op = OP_MINU then (if a < b then a else b)
  else if op = OP_MIN then (if toSignedW w a < toSignedW w b then a else b)
  else if op = OP_MAXU then (if b < a then a else b)
  else if op = OP_MAX then (if toSignedW w b < toSignedW w a then a else b)
  else if op = OP_LTU then (if a < b then 1 else 0)
  else if op = OP_LT then (if toSignedW w a < toSignedW w b then 1 else 0)
  else if op = OP_GT then (if toSignedW w b < toSignedW w a then 1 else 0)
  else if op = OP_EQ then (if a = b then 1 else 0)
  else if op = OP_ADD then (a + b) % 2 ^ w
  else if op = OP_SUB then (a + 2 ^ w - b) % 2 ^ w
  else if op = OP_LEU then (if a ≤ b then 1 else 0)
  else if op = OP_LE then (if toSignedW w a ≤ toSignedW w b then 1 else 0)
  else if op = OP_AND then a &&& b
  else if op = OP_OR then a ||| b
  else if op = OP_XOR then a ^^^ b
  else if op = OP_LT_ABS_NP then (if 2 ^ w - a < b then 1 else 0)
  else if op = OP_LT_ABS_PN then (if a < 2 ^ w - b then 1 else 0)
  else if op = OP_BREV8 then brevBytes (w / 8) b
  else if op = OP_ANDN then a &&& (b ^^^ (2 ^ w - 1))
  else if op = OP_ORN then a ||| (b ^^^ (2 ^ w - 1))
  else if op = OP_XNOR then (a ^^^ b) ^^^ (2 ^ w - 1)
  else if op = OP_SH1ADD then (a * 2 + b) % 2 ^ w
  else if op = OP_SH2ADD then (a * 4 + b) % 2 ^ w
  else if op = OP_SH3ADD then (a * 8 + b) % 2 ^ w
  else if op = OP_UNAL8 then (if (a ||| b) % 8 = 0 then 0 else 1)
  else 0

/-- The binary operations on 64-bit values. -/
def aluOps : List ℕ :=
  [OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE,
    OP_AND, OP_OR, OP_XOR, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_BREV8, OP_ANDN, OP_ORN, OP_XNOR,
    OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_UNAL8]

/-- The binary operations with a 32-bit variant. -/
def wOps : List ℕ :=
  [OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE]

/-- The binary operations whose result is a comparison, 0 or 1, returned as their flag too. -/
def cmpOps : List ℕ :=
  [OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LEU, OP_LE, OP_LT_ABS_NP, OP_LT_ABS_PN, OP_UNAL8]

/-- What the 32-bit variant of `op` computes: `op` on the low 32 bits of `a` and `b`, the result
sign-extended to 64 bits unless it is a comparison. -/
def wResult (op a b : ℕ) : ℕ :=
  if op ∈ cmpOps then aluResult 32 op (a % 2 ^ 32) (b % 2 ^ 32)
  else sext32 (aluResult 32 op (a % 2 ^ 32) (b % 2 ^ 32))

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

/-- The multiplications. -/
def mulOps : List ℕ := [OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W]

/-- An integer as a `w`-bit unsigned number, in two's complement: `x as uW`. -/
def toUnsignedW (w : ℕ) (x : ℤ) : ℕ := (x % 2 ^ w).toNat

/-- What division `op` computes on 64-bit values, as ZisK's emulator does. Signed divisions
truncate (`Int.tdiv`, `Int.tmod`), so `MIN / -1` is `MIN` and `MIN % -1` is 0, wrapping around as
in two's complement. By zero, a quotient is all ones and a remainder the dividend. The 32-bit
variants divide the low 32 bits and sign-extend their result. -/
def divResult (op a b : ℕ) : ℕ :=
  if op = OP_DIVU then (if b = 0 then 2 ^ 64 - 1 else a / b)
  else if op = OP_REMU then (if b = 0 then a else a % b)
  else if op = OP_DIV then
    (if b = 0 then 2 ^ 64 - 1 else toUnsignedW 64 ((toSigned64 a).tdiv (toSigned64 b)))
  else if op = OP_REM then
    (if b = 0 then a else toUnsignedW 64 ((toSigned64 a).tmod (toSigned64 b)))
  else if op = OP_DIVU_W then
    (if b % 2 ^ 32 = 0 then 2 ^ 64 - 1 else sext32 (a % 2 ^ 32 / (b % 2 ^ 32)))
  else if op = OP_REMU_W then
    (if b % 2 ^ 32 = 0 then sext32 (a % 2 ^ 32) else sext32 (a % 2 ^ 32 % (b % 2 ^ 32)))
  else if op = OP_DIV_W then
    (if b % 2 ^ 32 = 0 then 2 ^ 64 - 1 else
      sext32 (toUnsignedW 32 ((toSignedW 32 (a % 2 ^ 32)).tdiv (toSignedW 32 (b % 2 ^ 32)))))
  else if op = OP_REM_W then
    (if b % 2 ^ 32 = 0 then sext32 (a % 2 ^ 32) else
      sext32 (toUnsignedW 32 ((toSignedW 32 (a % 2 ^ 32)).tmod (toSignedW 32 (b % 2 ^ 32)))))
  else 0

/-- The divisions. -/
def divOps : List ℕ :=
  [OP_DIVU, OP_REMU, OP_DIV, OP_REM, OP_DIVU_W, OP_REMU_W, OP_DIV_W, OP_REM_W]

/-- The flag of a division: 1 if it divides by zero, the low 32 bits of the divisor for the 32-bit
variants. -/
def divFlag (op b : ℕ) : ℕ :=
  if op = OP_DIVU ∨ op = OP_REMU ∨ op = OP_DIV ∨ op = OP_REM then (if b = 0 then 1 else 0)
  else if b % 2 ^ 32 = 0 then 1 else 0

/-- The external operations modelled so far. -/
def modelledOps : List ℕ := aluOps ++ wOps.map (· + 0x10) ++ [OP_PUBOUT] ++ mulOps ++ divOps

/-- What operation `op` computes on 64-bit values, for the operations modelled so far. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_PUBOUT then b
  else if op ∈ aluOps then aluResult 64 op a b
  else if 0x10 ≤ op ∧ op - 0x10 ∈ wOps then wResult (op - 0x10) a b
  else if op ∈ divOps then divResult op a b
  else mulResult op a b

/-- The flag operation `op` returns: its result for a comparison, or the 32-bit variant of one,
whether it divides by zero for a division, and 0 otherwise. -/
def opFlag (op a b : ℕ) : ℕ :=
  if op ∈ cmpOps ∨ (0x10 ≤ op ∧ op - 0x10 ∈ wOps ∧ op - 0x10 ∈ cmpOps) then opResult op a b
  else if op ∈ divOps then divFlag op b
  else 0

/-- On a multiplication, the operation computes `mulResult` and returns flag 0. -/
theorem opResult_of_mul {op a b : ℕ} (h : op ∈ mulOps) :
    opResult op a b = mulResult op a b ∧ opFlag op a b = 0 := by
  simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false] at h
  have h1 : ¬ op = OP_PUBOUT := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ (0x10 ≤ op ∧ op - 0x10 ∈ wOps) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (0x10 ≤ op ∧ op - 0x10 ∈ wOps ∧ op - 0x10 ∈ cmpOps)) := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h5 : ¬ op ∈ divOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, h4, h5, ite_false, and_self]

/-- On a division, the operation computes `divResult` and returns `divFlag`. -/
theorem opResult_of_div {op a b : ℕ} (h : op ∈ divOps) :
    opResult op a b = divResult op a b ∧ opFlag op a b = divFlag op b := by
  have h' := h
  simp only [divOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ (0x10 ≤ op ∧ op - 0x10 ∈ wOps) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (0x10 ≤ op ∧ op - 0x10 ∈ wOps ∧ op - 0x10 ∈ cmpOps)) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, h4, h, ite_false, ite_true, and_self]

/-- On a 64-bit binary operation, the operation computes `aluResult 64`, and returns it as its
flag if it is a comparison. -/
theorem opResult_of_alu {op a b : ℕ} (h : op ∈ aluOps) :
    opResult op a b = aluResult 64 op a b ∧
      opFlag op a b = if op ∈ cmpOps then aluResult 64 op a b else 0 := by
  have h' := h
  simp only [aluOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : ¬ (0x10 ≤ op ∧ op - 0x10 ∈ wOps ∧ op - 0x10 ∈ cmpOps) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd : ¬ op ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have e : opResult op a b = aluResult 64 op a b := by simp only [opResult, h1, h, ite_false, ite_true]
  refine ⟨e, ?_⟩
  by_cases hc : op ∈ cmpOps <;> simp only [opFlag, h3, hc, hd, or_false, e, ite_true, ite_false]

/-- On the 32-bit variant of a binary operation, the operation computes `wResult`, and returns
it as its flag if it is a comparison. -/
theorem opResult_of_w {op a b : ℕ} (h : op ∈ wOps) :
    opResult (op + 0x10) a b = wResult op a b ∧
      opFlag (op + 0x10) a b = if op ∈ cmpOps then wResult op a b else 0 := by
  have h' := h
  simp only [wOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op + 0x10 = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2 : ¬ op + 0x10 ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h4 : ¬ op + 0x10 ∈ cmpOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h3 : 0x10 ≤ op + 0x10 ∧ op + 0x10 - 0x10 ∈ wOps := ⟨by omega, by simpa using h⟩
  have e : opResult (op + 0x10) a b = wResult op a b := by
    simp only [opResult, h1, h2, ite_false, Nat.add_sub_cancel, h, and_true,
      show 0x10 ≤ op + 0x10 by omega, ite_true]
  have hd : ¬ op + 0x10 ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨e, ?_⟩
  by_cases hc : op ∈ cmpOps <;>
    simp only [opFlag, h4, hd, hc, false_or, Nat.add_sub_cancel, e, show 0x10 ≤ op + 0x10 by omega,
      h, true_and, ite_true, ite_false]

/-- What the operation computes. -/
def OpSpec (publics : ℕ → ZMod p) (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  op.val ∈ modelledOps → c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p) ∧
    OpPublic publics op.val a b

/-- Every modelled op code fits in a byte. -/
theorem lt_of_mem_modelledOps {o : ℕ} (ho : o ∈ modelledOps) : o < 2 ^ 8 := by
  simp [modelledOps, aluOps, wOps, mulOps, divOps, OP_DIVU, OP_REMU, OP_DIV, OP_REM, OP_DIVU_W,
    OP_REMU_W, OP_DIV_W, OP_REM_W, OP_PUBOUT, OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU,
    OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE, OP_AND, OP_OR, OP_XOR, OP_LT_ABS_NP,
    OP_LT_ABS_PN, OP_BREV8, OP_ANDN, OP_ORN, OP_XNOR, OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_UNAL8,
    OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W] at ho
  omega

/-- What a modelled operation computes, read off its op code. -/
theorem opSpec_iff (hp : 2 ^ 8 < p) {publics : ℕ → ZMod p} {o : ℕ} (ho : o ∈ modelledOps)
    {a b c : ℕ} {flag : ZMod p} :
    OpSpec publics (o : ZMod p) a b c flag ↔
      c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) ∧ OpPublic publics o a b := by
  have := lt_of_mem_modelledOps ho
  simp [OpSpec, val_natCast_of_lt (show o < p by omega), ho]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]`: if the operands are 32-bit limbs, so
is the result, and it is what the operation computes. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate publics v :=
    v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
      v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
        OpSpec publics v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk
