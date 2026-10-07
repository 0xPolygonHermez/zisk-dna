import PilLean.Examples.Std.Lookup
import PilLean.Examples.Std.Direct

/-!
# The operation bus

ZisK's `pil/opids.pil` and the operation-bus helpers of `pil/operations.pil`.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Std

/-- The bus ID for operation messages. -/
def OPERATION_BUS_ID : ℕ := 5000

/-- The bus ID of the ROM. -/
def ROM_BUS_ID : ℕ := 7890

/-- The bus ID of the binary table. -/
def BINARY_TABLE_BUS_ID : ℕ := 125

/-- The bus ID of Main's state. -/
def MAIN_STATE_BUS_ID : ℕ := 6000

/-- The operation ID for addition. -/
def OP_ADD : ℕ := 0x0a

/-- The operation ID for bitwise and. -/
def OP_AND : ℕ := 0x0e

/-- The operation ID for bitwise xor. -/
def OP_XOR : ℕ := 0x10

/-- `[op, ...a, ...b, ...c]`: with two-limb operands, 7 fields. ZisK's message also carries
`flag`, `main_step`, `extended_arg` and `extra_args`, which nothing here uses. -/
@[simp] def operationMsg (op : Expr) (a b c : List Expr) : List Expr :=
  [op] ++ a ++ b ++ c

/-- `proves_operation(op, a, b, c)` -/
@[simp] def provesOperation (op : Expr) (a b c : List Expr) : BusTerm :=
  lookupProves OPERATION_BUS_ID (operationMsg op a b c)

/-- `assumes_operation(op, a, b, c)` -/
@[simp] def assumesOperation (op : Expr) (a b c : List Expr) : BusTerm :=
  lookupAssumes OPERATION_BUS_ID (operationMsg op a b c)

/-- `assumes_padding_operation(op, padding_size)`: `padding_size` copies of `op(0, 0) = 0`, once
per instance. -/
@[simp] def assumesPaddingOperation (op : Expr) (paddingSize : Expr) : BusTerm :=
  directUpdateAssumes OPERATION_BUS_ID
    (operationMsg op [.const 0, .const 0] [.const 0, .const 0] [.const 0, .const 0]) paddingSize

end PilLean.Examples.Zisk
