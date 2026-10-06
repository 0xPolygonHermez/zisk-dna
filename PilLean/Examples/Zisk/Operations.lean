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

/-- The bus ID of the binary table. -/
def BINARY_TABLE_BUS_ID : ℕ := 125

/-- The operation ID for addition. -/
def OP_ADD : ℕ := 0x0a

/-- The operation ID for bitwise and. -/
def OP_AND : ℕ := 0x0e

/-- The operation ID for bitwise xor. -/
def OP_XOR : ℕ := 0x10

/-- `[op, ...a, ...b, ...c, flag, main_step, extended_arg, ...extra_args]`: with two-limb
operands and one extra argument, 11 fields. -/
@[simp] def operationMsg (op : Expr) (a b c : List Expr) (flag mainStep extendedArg : Expr)
    (extraArgs : List Expr) : List Expr :=
  [op] ++ a ++ b ++ c ++ [flag, mainStep, extendedArg] ++ extraArgs

/-- `proves_operation(op, a, b, c, flag, main_step, extended_arg, mul, extra_args)` -/
@[simp] def provesOperation (op : Expr) (a b c : List Expr := [.const 0, .const 0])
    (flag mainStep extendedArg : Expr := .const 0) (mul : Expr := 1)
    (extraArgs : List Expr := [.const 0]) : BusTerm :=
  lookupProves OPERATION_BUS_ID (operationMsg op a b c flag mainStep extendedArg extraArgs) mul

/-- `assumes_operation(op, a, b, c, flag, main_step, extended_arg, sel, extra_args)` -/
@[simp] def assumesOperation (op : Expr) (a b c : List Expr := [.const 0, .const 0])
    (flag mainStep extendedArg : Expr := .const 0) (sel : Expr := 1)
    (extraArgs : List Expr := [.const 0]) : BusTerm :=
  lookupAssumes OPERATION_BUS_ID (operationMsg op a b c flag mainStep extendedArg extraArgs) sel

/-- `assumes_padding_operation(op, a, b, c, flag, main_step, extended_arg, extra_args,
padding_size)`: `padding_size` copies of one operation, once per instance. -/
@[simp] def assumesPaddingOperation (op : Expr) (a b c : List Expr := [.const 0, .const 0])
    (flag mainStep extendedArg : Expr := .const 0) (extraArgs : List Expr := [.const 0])
    (paddingSize : Expr := 1) : BusTerm :=
  directUpdateAssumes OPERATION_BUS_ID
    (operationMsg op a b c flag mainStep extendedArg extraArgs) paddingSize

end PilLean.Examples.Zisk
