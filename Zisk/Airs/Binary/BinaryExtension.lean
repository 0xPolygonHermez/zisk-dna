import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.RangeTable
import Zisk.OperationChannel
import Zisk.Airs.Binary.BinaryExtensionTable

/-!
# Binary Extension

Shifts, sign extensions and bit manipulation: the operations `0x21`–`0x43`, proven byte by byte
against the binary extension table.

A row proves one operation on its main operand `a`, held in eight bytes `free_in_a[j]`. Each byte
looks up its part of the result, `free_in_c[j][0] + 2³² · free_in_c[j][1]`, at its offset `j`, with
the low 6 bits of the shift amount `free_in_b`; the result is the sum of the parts. The bus
operands are rebuilt from the bytes and the columns `b[0]`, `b[1]` as the operation's family says:

* shift: `a` is the value, `b` the shift amount, whose low byte is `free_in_b` and two bit columns,
  and whose bits 8 to 31 are `b[0]`, range-checked below `2²⁴`;
* combine (the packs): `a` and `b` are the two operands, their low halves in the bytes;
* the others: the single operand is `b`, in the bytes, and `a` is free.

The byte chains (`CLZ`, `CTZ`) carry the count entering each byte in `free_in_c[j][1]`, which the
constraints tie from byte to byte; on the bus that half of the result is 0.

## Differences from ZisK

* One lane per row: ZisK's `BinaryExtension(N: 2**22)`. Its `BinaryExtensionLarge` packs two lanes
  per row, the same constraints repeated, and is not modelled yet.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

namespace BinaryExtension

/-! Witness columns: `op` (0), `free_in_a` (1–8), `free_in_b` (9), `free_in_c` (10–25, two per
byte), `op_is_shift` (26), `op_is_combine` (27), `free_in_b_bit6` (28), `free_in_b_bit7` (29),
`op_is_chain` (30), `op_is_chain_rev` (31) and `b` (32–33). -/

/-- `op` -/
def op : Expr := .witness 0 0
/-- `free_in_a[j]` -/
def freeA (j : ℕ) : Expr := .witness (1 + j) 0
/-- `free_in_b` -/
def freeB : Expr := .witness 9 0
/-- `free_in_c[j][k]` -/
def freeC (j k : ℕ) : Expr := .witness (10 + 2 * j + k) 0
/-- `op_is_shift` -/
def isShift : Expr := .witness 26 0
/-- `op_is_combine` -/
def isCombine : Expr := .witness 27 0
/-- `free_in_b_bit6` -/
def bit6 : Expr := .witness 28 0
/-- `free_in_b_bit7` -/
def bit7 : Expr := .witness 29 0
/-- `op_is_chain` -/
def isChain : Expr := .witness 30 0
/-- `op_is_chain_rev` -/
def isChainRev : Expr := .witness 31 0
/-- `b[k]` -/
def bHalf (k : ℕ) : Expr := .witness (32 + k) 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `flags`: the operation's family, as the lookups encode it. -/
def flags : Expr := isShift + 2 * isChain + 4 * isChainRev + 8 * isCombine

/-- The lookup of byte `j`. -/
def lookupByte (j : ℕ) : BusTerm :=
  extLookup op ((j : Expr) + 8 * flags) (freeA j) freeB (freeC j 0) (freeC j 1)

/-- The forward byte chain: the count entering byte `j` is that entering byte `j - 1` plus its
increment, from 0 at byte 0. -/
def chainFwd : List Expr :=
  (isChain * freeC 0 1) ::
    (List.range 7).map fun j => isChain * (freeC (j + 1) 1 - freeC j 1 - freeC j 0)

/-- The reverse byte chain: the count entering byte `j` is that entering byte `j + 1` plus its
increment, from 0 at byte 7. -/
def chainRev : List Expr :=
  (isChainRev * freeC 7 1) ::
    (List.range 7).map fun j => isChainRev * (freeC j 1 - freeC (j + 1) 1 - freeC (j + 1) 0)

/-- `a[k]`: half `k` of the bytes, as a 32-bit value. -/
def aHalf (k : ℕ) : Expr :=
  freeA (4 * k) + 256 * freeA (4 * k + 1) + 65536 * freeA (4 * k + 2) +
    16777216 * freeA (4 * k + 3)

/-- `c[k]`: the sum of the halves `k` of the parts. -/
def cSum (k : ℕ) : Expr :=
  freeC 0 k + freeC 1 k + freeC 2 k + freeC 3 k + freeC 4 k + freeC 5 k + freeC 6 k + freeC 7 k

/-- `c_res[1]`: the high half of the result, 0 for the byte chains. -/
def cRes1 : Expr := (1 - isChain - isChainRev) * cSum 1

/-- `shift_mode_b`: the shift amount, from its low 6 bits, bits 6 and 7, and bits 8 to 31. -/
def shiftModeB : Expr := freeB + bit6 * 64 + bit7 * 128 + 256 * bHalf 0

/-- `op_a[0]` -/
def opA0 : Expr := (isShift + isCombine) * (aHalf 0 - bHalf 0) + bHalf 0
/-- `op_a[1]` -/
def opA1 : Expr := isShift * (aHalf 1 - bHalf 1) + isCombine * (bHalf 0 - bHalf 1) + bHalf 1
/-- `op_b[0]` -/
def opB0 : Expr := isShift * (shiftModeB - aHalf 0) + isCombine * (aHalf 1 - aHalf 0) + aHalf 0
/-- `op_b[1]` -/
def opB1 : Expr := (isShift + isCombine) * (bHalf 1 - aHalf 1) + aHalf 1

/-- `proves_operation(op:, a: op_a, b: op_b, c: c_res)` -/
def proveOp : BusTerm := provesOperation op [opA0, opA1] [opB0, opB1] [cSum 0, cRes1]

/-- `range_check(b[0], 0, 2²⁴ - 1, sel: op_is_shift)`: bits 8 to 31 of a shift amount. -/
def rangeB0 : BusTerm := rangeCheck (bHalf 0) 0 (2 ^ 24 - 1) isShift

/-- `assumes_padding_operation(op: OP_SIGNEXTEND_B, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_SIGNEXTEND_B) (paddingSize := .airval 0)

end BinaryExtension

open BinaryExtension in
/-- ZisK's Binary Extension, one lane per row. -/
def binaryExtensionAir : Air where
  name := "BinaryExtension"
  N := 2 ^ 22
  witness := ["op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++ ["free_in_b"] ++
    (List.range 8).flatMap (fun j => [s!"free_in_c[{j}][0]", s!"free_in_c[{j}][1]"]) ++
    ["op_is_shift", "op_is_combine", "free_in_b_bit6", "free_in_b_bit7", "op_is_chain",
      "op_is_chain_rev", "b[0]", "b[1]"]
  airvals := ["padding_size"]
  constraints := [boolean isShift, boolean isCombine, boolean bit6, boolean bit7,
    boolean isChain, boolean isChainRev] ++ chainFwd ++ chainRev
  busTerms := (List.range 8).map lookupByte ++ [rangeB0, proveOp, padding]

end Zisk
