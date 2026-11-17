import PilLean.Std.Lookup
import PilLean.Std.Direct
import Zisk.Buses
import Zisk.OpcodesAttr

/-!
# Operations

The op codes of the operations modelled so far, and the helpers that put operations on the operation bus.

The op codes are grouped as follows:

* `0x00`, `0x01`: `FLAG` and `COPYB`, run by Main itself;
* `0x02`–`0x10`: Binary's 64-bit operations, and `0x12`–`0x20` their 32-bit variants;
* `0x21`–`0x43`: Binary Extension;
* `0x50`–`0x5a`: Binary's absolute value comparisons, bit manipulation, shift-and-add and
  alignment, with their 32-bit shadows `0x60`–`0x6a` left empty;
* `0xa0`: `PUBOUT`;
* `0xb0`–`0xbf`: Arith's multiplications and divisions.
-/

namespace Zisk

open PilLean

open PilLean.Std

/-! ## Miscellaneous -/

/-- The operation ID for the flag operation. -/
def OP_FLAG : ℕ := 0

/-- The operation ID for the copy-b operation. -/
def OP_COPYB : ℕ := 1

/-! ## Binary, 64-bit operations -/

/-- The operation ID for the unsigned minimum. -/
def OP_MINU : ℕ := 0x02

/-- The operation ID for the signed minimum. -/
def OP_MIN : ℕ := 0x03

/-- The operation ID for the unsigned maximum. -/
def OP_MAXU : ℕ := 0x04

/-- The operation ID for the signed maximum. -/
def OP_MAX : ℕ := 0x05

/-- The operation ID for unsigned less-than. -/
def OP_LTU : ℕ := 0x06

/-- The operation ID for signed less-than. -/
def OP_LT : ℕ := 0x07

/-- The operation ID for signed greater-than: internal, assumed by Arith on divisions. -/
def OP_GT : ℕ := 0x08

/-- The operation ID for equality. -/
def OP_EQ : ℕ := 0x09

/-- The operation ID for addition. -/
def OP_ADD : ℕ := 0x0a

/-- The operation ID for subtraction. -/
def OP_SUB : ℕ := 0x0b

/-- The operation ID for unsigned less-or-equal. -/
def OP_LEU : ℕ := 0x0c

/-- The operation ID for signed less-or-equal. -/
def OP_LE : ℕ := 0x0d

/-- The operation ID for bitwise and. -/
def OP_AND : ℕ := 0x0e

/-- The operation ID for bitwise or. -/
def OP_OR : ℕ := 0x0f

/-- The operation ID for bitwise xor. -/
def OP_XOR : ℕ := 0x10

/-! ## Binary, 32-bit operations

Their op code is that of the 64-bit operation plus `0x10`. `GT_W` is internal, like `GT`. -/

/-- The operation ID for the 32-bit unsigned minimum, sign-extended. -/
def OP_MINU_W : ℕ := 0x12

/-- The operation ID for the 32-bit signed minimum, sign-extended. -/
def OP_MIN_W : ℕ := 0x13

/-- The operation ID for the 32-bit unsigned maximum, sign-extended. -/
def OP_MAXU_W : ℕ := 0x14

/-- The operation ID for the 32-bit signed maximum, sign-extended. -/
def OP_MAX_W : ℕ := 0x15

/-- The operation ID for 32-bit unsigned less-than. -/
def OP_LTU_W : ℕ := 0x16

/-- The operation ID for 32-bit signed less-than. -/
def OP_LT_W : ℕ := 0x17

/-- The operation ID for 32-bit signed greater-than: internal. -/
def OP_GT_W : ℕ := 0x18

/-- The operation ID for 32-bit equality. -/
def OP_EQ_W : ℕ := 0x19

/-- The operation ID for 32-bit addition, sign-extended. -/
def OP_ADD_W : ℕ := 0x1a

/-- The operation ID for 32-bit subtraction, sign-extended. -/
def OP_SUB_W : ℕ := 0x1b

/-- The operation ID for 32-bit unsigned less-or-equal. -/
def OP_LEU_W : ℕ := 0x1c

/-- The operation ID for 32-bit signed less-or-equal. -/
def OP_LE_W : ℕ := 0x1d

/-! ## Absolute value comparisons

Assumed by Arith on divisions and proven by Binary. They are not ZisK op codes, but they live in
the Binary space and reserve their 32-bit shadows (`0x60`, `0x61`) just the same. -/

/-- The operation ID for `|a| < |b|` with `a` negative and `b` non-negative: internal, assumed by
Arith on divisions. -/
def OP_LT_ABS_NP : ℕ := 0x50

/-- The operation ID for `|a| < |b|` with `a` non-negative and `b` negative: internal, assumed by
Arith on divisions. -/
def OP_LT_ABS_PN : ℕ := 0x51

/-! ## Binary, bit manipulation and shift-and-add

Zbb/Zbkb bitwise operations and Zba shift-and-add (`c = b + (a << shift)`), proven by Binary.
None has a 32-bit variant, so their shadows (`0x62`–`0x68`) stay empty. -/

/-- The operation ID for reversing the bits of every byte of `b`. -/
def OP_BREV8 : ℕ := 0x52

/-- The operation ID for `a & !b`. -/
def OP_ANDN : ℕ := 0x53

/-- The operation ID for `a | !b`. -/
def OP_ORN : ℕ := 0x54

/-- The operation ID for `!(a ^ b)`. -/
def OP_XNOR : ℕ := 0x55

/-- The operation ID for `b + (a << 1)`. -/
def OP_SH1ADD : ℕ := 0x56

/-- The operation ID for `b + (a << 2)`. -/
def OP_SH2ADD : ℕ := 0x57

/-- The operation ID for `b + (a << 3)`. -/
def OP_SH3ADD : ℕ := 0x58

/-! ## Alignment

A ZisK-only predicate, proven by Binary: `c = flag = 1` iff `a` or `b` is not a multiple of 8.
No 32-bit variant, so its shadow (`0x6a`) stays empty. -/

/-- The operation ID for "`a` or `b` is not a multiple of 8". -/
def OP_UNAL8 : ℕ := 0x5a

/-! ## Public outputs -/

/-- The operation ID for writing a public output. -/
def OP_PUBOUT : ℕ := 0xa0

/-! ## Arithmetic

Proven by Arith. -/

/-- The operation ID for the low 64 bits of a product. -/
def OP_MULU : ℕ := 0xb0

/-- The operation ID for the high 64 bits of an unsigned product. -/
def OP_MULUH : ℕ := 0xb1

/-- The operation ID for the high 64 bits of a signed-by-unsigned product. -/
def OP_MULSUH : ℕ := 0xb3

/-- The operation ID for the low 64 bits of a signed product. -/
def OP_MUL : ℕ := 0xb4

/-- The operation ID for the high 64 bits of a signed product. -/
def OP_MULH : ℕ := 0xb5

/-- The operation ID for the 32-bit product, sign-extended to 64 bits. -/
def OP_MUL_W : ℕ := 0xb6

/-- The operation ID for the unsigned quotient. -/
def OP_DIVU : ℕ := 0xb8

/-- The operation ID for the unsigned remainder. -/
def OP_REMU : ℕ := 0xb9

/-- The operation ID for the signed quotient, truncated. -/
def OP_DIV : ℕ := 0xba

/-- The operation ID for the signed remainder, with the sign of the dividend. -/
def OP_REM : ℕ := 0xbb

/-- The operation ID for the 32-bit unsigned quotient, sign-extended. -/
def OP_DIVU_W : ℕ := 0xbc

/-- The operation ID for the 32-bit unsigned remainder, sign-extended. -/
def OP_REMU_W : ℕ := 0xbd

/-- The operation ID for the 32-bit signed quotient, sign-extended. -/
def OP_DIV_W : ℕ := 0xbe

/-- The operation ID for the 32-bit signed remainder, sign-extended. -/
def OP_REM_W : ℕ := 0xbf

attribute [opcodes] OP_FLAG OP_COPYB OP_MINU OP_MIN OP_MAXU OP_MAX OP_LTU OP_LT
  OP_GT OP_EQ OP_ADD OP_SUB OP_LEU OP_LE OP_AND OP_OR
  OP_XOR OP_MINU_W OP_MIN_W OP_MAXU_W OP_MAX_W OP_LTU_W OP_LT_W OP_GT_W
  OP_EQ_W OP_ADD_W OP_SUB_W OP_LEU_W OP_LE_W OP_LT_ABS_NP OP_LT_ABS_PN OP_BREV8
  OP_ANDN OP_ORN OP_XNOR OP_SH1ADD OP_SH2ADD OP_SH3ADD OP_UNAL8 OP_PUBOUT
  OP_MULU OP_MULUH OP_MULSUH OP_MUL OP_MULH OP_MUL_W OP_DIVU OP_REMU
  OP_DIV OP_REM OP_DIVU_W OP_REMU_W OP_DIV_W OP_REM_W

/-! ## On the operation bus -/

/-- `[op, ...a, ...b, ...c, flag]`: with two-limb operands, 8 fields. -/
@[simp] def operationMsg (op : Expr) (a b c : List Expr) (flag : Expr) : List Expr :=
  [op] ++ a ++ b ++ c ++ [flag]

/-- `proves_operation(op, a, b, c, flag)` -/
@[simp] def provesOperation (op : Expr) (a b c : List Expr) (flag : Expr := .const 0) : BusTerm :=
  lookupProves OPERATION_BUS_ID (operationMsg op a b c flag)

/-- `assumes_operation(op, a, b, c, flag, sel)` -/
@[simp] def assumesOperation (op : Expr) (a b c : List Expr) (flag : Expr := .const 0)
    (sel : Expr := 1) : BusTerm :=
  lookupAssumes OPERATION_BUS_ID (operationMsg op a b c flag) sel

/-- `assumes_padding_operation(op, padding_size)`: `padding_size` copies of `op(0, 0) = 0` with
flag 0, once per instance. -/
@[simp] def assumesPaddingOperation (op : Expr) (paddingSize : Expr) : BusTerm :=
  directUpdateAssumes OPERATION_BUS_ID
    (operationMsg op [.const 0, .const 0] [.const 0, .const 0] [.const 0, .const 0] (.const 0))
    paddingSize

end Zisk
