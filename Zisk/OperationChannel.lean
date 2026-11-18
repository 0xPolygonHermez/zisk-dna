import Mathlib.Algebra.Field.ZMod
import PilLean.Security.Channel
import Zisk.Operations
import PilLean.Utils.ZMod
import PilLean.Utils.Bytes

/-!
# The meaning of the operation bus

What a message on `OPERATION_BUS_ID` means. Every ZisK AIR that proves or assumes operations
(Main, Binary, BinaryAdd, Arith, …) is checked against this one channel.

A message means something only for the operations modelled so far (`modelledOps`), the ones a
valid program may run: on 32-bit operand limbs, such an operation has 32-bit result limbs, and
`OpSpec` says what it computes and the flag it returns. A message of any other operation promises
nothing, so an AIR that may push one has nothing to prove about it until it is modelled.
-/

namespace Zisk

open PilLean

open PilLean.Utils

variable {p : ℕ}

/-! ## Values on the bus

Operands and results travel as two 32-bit limbs. A 32-bit result is sign-extended to 64 bits, by
every AIR that returns one. -/

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- A 32-bit value sign-extended to 64 bits: `x as i32 as u64`. -/
def sext32 (x : ℕ) : ℕ := if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32)

/-! ## Public outputs

`PUBOUT` is the only operation that says something about the public outputs: Main runs it, and the
system's global terms prove it. -/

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

/-! ## Binary

The operations Binary proves byte by byte: the 64-bit ones, and the 32-bit variants of some, whose
op codes are `0x10` above. A variant reads the low 32 bits of its operands and sign-extends its
result, unless it is a comparison, whose result is 0 or 1. -/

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

/-! ## Binary Extension

What ZisK's emulator computes for the operations of Binary Extension (`ops_core.rs`), on 64-bit
values. The shifts and the single-bit operations read the low 6 bits of `b` (5 for the 32-bit
shifts); the single-input operations read `b`. -/

/-- The low `n` bits of `x`, sign-extended to 64 bits: `x as iN as u64`. -/
def sextBits (n x : ℕ) : ℕ :=
  if x % 2 ^ n < 2 ^ (n - 1) then x % 2 ^ n else x % 2 ^ n + (2 ^ 64 - 2 ^ n)

/-- The arithmetic shift right of a `w`-bit value `x` by `s`: the logical one, with the top `s`
bits set if `x` is negative. -/
def sraBits (w x s : ℕ) : ℕ := x / 2 ^ s + if 2 ^ (w - 1) ≤ x then 2 ^ w - 2 ^ (w - s) else 0

/-- The rotation left of a `w`-bit value `x` by `s < w`. -/
def rolBits (w x s : ℕ) : ℕ := x * 2 ^ s % 2 ^ w + x / 2 ^ (w - s)

/-- The rotation right of a `w`-bit value `x` by `s < w`. -/
def rorBits (w x s : ℕ) : ℕ := x / 2 ^ s + x * 2 ^ (w - s) % 2 ^ w

/-- The number of zero bits of `x` below its lowest set bit, among its low `w` bits. -/
def trailingZeros (w x : ℕ) : ℕ := ((List.range w).takeWhile fun k => !x.testBit k).length

/-- The number of zero bits of `x` above its highest set bit, among its low `w` bits. -/
def leadingZeros (w x : ℕ) : ℕ := ((List.range w).reverse.takeWhile fun k => !x.testBit k).length

/-- The number of set bits among the low `w` bits of `x`. -/
def popCount (w x : ℕ) : ℕ := ((List.range w).filter fun k => x.testBit k).length

/-- The bytes of `x` in the opposite order, on 8 bytes. -/
def rev8 (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, x / 256 ^ j % 256 * 256 ^ (7 - j)

/-- Each byte of `x` made `0xFF` if it is not zero, on 8 bytes. -/
def orcBytes (x : ℕ) : ℕ := ∑ j ∈ Finset.range 8, (if x / 256 ^ j % 256 = 0 then 0 else 255) * 256 ^ j

/-- What a Binary Extension operation computes on 64-bit values. -/
def extResult (op a b : ℕ) : ℕ :=
  if op = OP_SLL then a * 2 ^ (b % 64) % 2 ^ 64
  else if op = OP_SRL then a / 2 ^ (b % 64)
  else if op = OP_SRA then sraBits 64 a (b % 64)
  else if op = OP_SLL_W then sext32 (a % 2 ^ 32 * 2 ^ (b % 32) % 2 ^ 32)
  else if op = OP_SRL_W then sext32 (a % 2 ^ 32 / 2 ^ (b % 32))
  else if op = OP_SRA_W then sext32 (sraBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_SIGNEXTEND_B then sextBits 8 b
  else if op = OP_SIGNEXTEND_H then sextBits 16 b
  else if op = OP_SIGNEXTEND_W then sextBits 32 b
  else if op = OP_REV8 then rev8 b
  else if op = OP_PACK then a % 2 ^ 32 + b % 2 ^ 32 * 2 ^ 32
  else if op = OP_PACK_H then a % 2 ^ 8 + b % 2 ^ 8 * 2 ^ 8
  else if op = OP_PACK_W then sextBits 32 (a % 2 ^ 16 + b % 2 ^ 16 * 2 ^ 16)
  else if op = OP_ROL then rolBits 64 a (b % 64)
  else if op = OP_ROL_W then sext32 (rolBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_ROR then rorBits 64 a (b % 64)
  else if op = OP_ROR_W then sext32 (rorBits 32 (a % 2 ^ 32) (b % 32))
  else if op = OP_CLZ then leadingZeros 64 b
  else if op = OP_CLZ_W then leadingZeros 32 b
  else if op = OP_CTZ then trailingZeros 64 b
  else if op = OP_CTZ_W then trailingZeros 32 b
  else if op = OP_CPOP then popCount 64 b
  else if op = OP_CPOP_W then popCount 32 b
  else if op = OP_ORC_B then orcBytes b
  else if op = OP_BCLR then (if a.testBit (b % 64) then a - 2 ^ (b % 64) else a)
  else if op = OP_BEXT then a / 2 ^ (b % 64) % 2
  else if op = OP_BINV then (if a.testBit (b % 64) then a - 2 ^ (b % 64) else a + 2 ^ (b % 64))
  else if op = OP_BSET then (if a.testBit (b % 64) then a else a + 2 ^ (b % 64))
  else (a % 2 ^ 32) * 2 ^ (b % 64) % 2 ^ 64

/-- The operations of Binary Extension. -/
def extOps : List ℕ :=
  [OP_SLL, OP_SRL, OP_SRA, OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_B, OP_SIGNEXTEND_H,
    OP_SIGNEXTEND_W, OP_REV8, OP_PACK, OP_PACK_H, OP_PACK_W, OP_ROL, OP_ROL_W, OP_ROR, OP_ROR_W,
    OP_CLZ, OP_CLZ_W, OP_CTZ, OP_CTZ_W, OP_CPOP, OP_CPOP_W, OP_ORC_B, OP_BCLR, OP_BEXT, OP_BINV,
    OP_BSET, OP_SLL_U_W]

/-! ## Arith

The multiplications and divisions Arith proves chunk by chunk. `MUL_W` and the 32-bit divisions read
the low 32 bits of their operands and sign-extend their result. -/

/-! ### Multiplications -/

/-- The high 64 bits of a 128-bit integer, as an unsigned value: `(x >> 64) as u64`, with an
arithmetic shift. -/
def high64 (x : ℤ) : ℕ := (x / 2 ^ 64 % 2 ^ 64).toNat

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

/-! ### Divisions -/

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

/-! ## Every modelled operation

What an operation computes and the flag it returns, dispatched on its op code to the AIR that proves
it. The lemmas `opResult_of_…` pick out each AIR's part. -/

/-- The operations of Binary Extension modelled so far: the shifts and the sign extensions. -/
def extModelledOps : List ℕ :=
  [OP_SLL, OP_SRL, OP_SRA, OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_B, OP_SIGNEXTEND_H,
    OP_SIGNEXTEND_W, OP_SLL_U_W]

/-- The external operations modelled so far. -/
def modelledOps : List ℕ :=
  aluOps ++ wOps.map (· + 0x10) ++ [OP_PUBOUT] ++ mulOps ++ divOps ++ extModelledOps

/-- What operation `op` computes on 64-bit values, for the operations modelled so far. -/
def opResult (op a b : ℕ) : ℕ :=
  if op = OP_PUBOUT then b
  else if op ∈ aluOps then aluResult 64 op a b
  else if 0x10 ≤ op ∧ op - 0x10 ∈ wOps then wResult (op - 0x10) a b
  else if op ∈ divOps then divResult op a b
  else if op ∈ extOps then extResult op a b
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
  have h6 : ¬ op ∈ extOps := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, h4, h5, h6, ite_false, and_self]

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

/-- On an operation of Binary Extension, the operation computes `extResult` and returns flag 0. -/
theorem opResult_of_ext {op a b : ℕ} (h : op ∈ extOps) :
    opResult op a b = extResult op a b ∧ opFlag op a b = 0 := by
  have h' := h
  simp only [extOps, List.mem_cons, List.not_mem_nil, or_false] at h'
  have h1 : ¬ op = OP_PUBOUT := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h2 : ¬ op ∈ aluOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h3 : ¬ (0x10 ≤ op ∧ op - 0x10 ∈ wOps) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h4 : ¬ (op ∈ cmpOps ∨ (0x10 ≤ op ∧ op - 0x10 ∈ wOps ∧ op - 0x10 ∈ cmpOps)) := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  have h5 : ¬ op ∈ divOps := by
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide
  simp only [opResult, opFlag, h1, h2, h3, h4, h5, h, ite_false, ite_true, and_self]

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

/-! ## The channel -/

/-- What the operation computes, the flag it returns, and what it says about the public outputs. -/
def OpSpec (publics : ℕ → ZMod p) (op : ZMod p) (a b c : ℕ) (flag : ZMod p) : Prop :=
  c = opResult op.val a b ∧ flag = (opFlag op.val a b : ZMod p) ∧ OpPublic publics op.val a b

/-- The 64-bit operations of Binary are modelled. -/
theorem mem_modelledOps_of_alu {op : ℕ} (h : op ∈ aluOps) : op ∈ modelledOps := by
  simp [modelledOps, h]

/-- Every modelled op code fits in a byte. -/
theorem lt_of_mem_modelledOps {o : ℕ} (ho : o ∈ modelledOps) : o < 2 ^ 8 := by
  simp [modelledOps, aluOps, wOps, mulOps, divOps, OP_DIVU, OP_REMU, OP_DIV, OP_REM, OP_DIVU_W,
    OP_REMU_W, OP_DIV_W, OP_REM_W, OP_PUBOUT, OP_MINU, OP_MIN, OP_MAXU, OP_MAX, OP_LTU,
    OP_LT, OP_GT, OP_EQ, OP_ADD, OP_SUB, OP_LEU, OP_LE, OP_AND, OP_OR, OP_XOR, OP_LT_ABS_NP,
    OP_LT_ABS_PN, OP_BREV8, OP_ANDN, OP_ORN, OP_XNOR, OP_SH1ADD, OP_SH2ADD, OP_SH3ADD, OP_UNAL8,
    OP_MULU, OP_MULUH, OP_MULSUH, OP_MUL, OP_MULH, OP_MUL_W, extModelledOps, OP_SLL, OP_SRL, OP_SRA,
    OP_SLL_W, OP_SRL_W, OP_SRA_W, OP_SIGNEXTEND_B, OP_SIGNEXTEND_H, OP_SIGNEXTEND_W,
    OP_SLL_U_W] at ho
  omega

/-- What a modelled operation computes, read off its op code. -/
theorem opSpec_iff (hp : 2 ^ 8 < p) {publics : ℕ → ZMod p} {o : ℕ} (ho : o ∈ modelledOps)
    {a b c : ℕ} {flag : ZMod p} :
    OpSpec publics (o : ZMod p) a b c flag ↔
      c = opResult o a b ∧ flag = (opFlag o a b : ZMod p) ∧ OpPublic publics o a b := by
  have := lt_of_mem_modelledOps ho
  simp [OpSpec, val_natCast_of_lt (show o < p by omega)]

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag]`: if the operation is modelled and its
operands are 32-bit limbs, so is its result, and it is what the operation computes. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 8
  Predicate publics v :=
    v[0].val ∈ modelledOps →
      v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
        v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
          OpSpec publics v[0] (limbs v[1] v[2]) (limbs v[3] v[4]) (limbs v[5] v[6]) v[7]

end Zisk
