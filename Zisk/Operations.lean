import PilLean.Std.Lookup
import PilLean.Std.Direct

/-!
# The operation bus

ZisK's `pil/opids.pil` and the operation-bus helpers of `pil/operations.pil`.
-/

namespace Zisk

open PilLean

open PilLean.Std

/-- The bus ID for operation messages. -/
def OPERATION_BUS_ID : ℕ := 5000

/-- The bus ID of the ROM. -/
def ROM_BUS_ID : ℕ := 7890

/-- The bus ID of the binary table. -/
def BINARY_TABLE_BUS_ID : ℕ := 125

/-- The bus ID of Main's continuations. -/
def MAIN_CONTINUATION_ID : ℕ := 1000

/-- The operation ID for the flag operation. -/
def OP_FLAG : ℕ := 0

/-- The operation ID for the copy-b operation. -/
def OP_COPYB : ℕ := 1

/-- The bus ID of memory accesses. -/
def MEMORY_ID : ℕ := 10

/-- The bus ID of the memory's continuations. -/
def MEMORY_CONTINUATION_ID : ℕ := 11

/-- The operation ID for unsigned less-than. -/
def OP_LTU : ℕ := 0x06

/-- The operation ID for signed less-than. -/
def OP_LT : ℕ := 0x07

/-- The operation ID for signed greater-than: internal, assumed by Arith on divisions. -/
def OP_GT : ℕ := 0x08

/-- The operation ID for equality. -/
def OP_EQ : ℕ := 0x09

/-- The operation ID for `|a| < |b|` with `a` negative and `b` non-negative: internal, assumed by
Arith on divisions. -/
def OP_LT_ABS_NP : ℕ := 0x50

/-- The operation ID for `|a| < |b|` with `a` non-negative and `b` negative: internal, assumed by
Arith on divisions. -/
def OP_LT_ABS_PN : ℕ := 0x51

/-- The operation ID for writing a public output. -/
def OP_PUBOUT : ℕ := 0xa0

/-- The operation ID for addition. -/
def OP_ADD : ℕ := 0x0a

/-- The operation ID for bitwise and. -/
def OP_AND : ℕ := 0x0e

/-- The operation ID for bitwise xor. -/
def OP_XOR : ℕ := 0x10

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

/-- The bus ID of the arithmetic range table. -/
def ARITH_RANGE_TABLE_ID : ℕ := 330

/-- The bus ID of the arithmetic table. -/
def ARITH_TABLE_ID : ℕ := 331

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
