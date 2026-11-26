import PilLean.Std.Lookup
import PilLean.Std.Direct
import Zisk.Buses
import Zisk.ISA.Opcodes

/-!
# The Operation Bus

The helpers that put operations on the operation bus, as ZisK's PIL writes them. The op codes are in
`Zisk.ISA.Opcodes`.
-/

namespace Zisk

open PilLean

open PilLean.Std

/-! ## On the Operation Bus -/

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
