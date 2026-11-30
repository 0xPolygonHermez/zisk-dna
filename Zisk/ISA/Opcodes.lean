import Mathlib.Data.Nat.Notation
import Zisk.ISA.OpcodesAttr

/-!
# Op Codes

The op codes of the supported operations.

The op codes are grouped as follows:

* `0x00`, `0x01`: `FLAG` and `COPYB`, which the machine runs itself.
* `0x02`–`0x10`: 64-bit comparisons, additions, subtractions, minimums, maximums and bitwise
  operations, and `0x12`–`0x1D` the 32-bit variants of `0x02`–`0x0D`.
* `0x21`–`0x43`: shifts, sign extensions and bit manipulation.
* `0x50`–`0x5A`: absolute value comparisons, bit manipulation, shift-and-add and alignment.
* `0xA0`: `PUBOUT`.
* `0xB0`–`0xBF`: multiplications and divisions.
* `0xF6`–`0xF8`: the free-input calls `FCALL_PARAM`, `FCALL` and `FCALL_GET`.
* `0xFF`: the `HALT` operation.
-/

namespace Zisk

/-! ## Miscellaneous -/

/-- The operation ID for the flag operation. -/
def OP_FLAG : ℕ := 0x00

/-- The operation ID for the copy-b operation. -/
def OP_COPYB : ℕ := 0x01

/-! ## 64-Bit Operations -/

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

/-- The operation ID for signed greater-than. -/
def OP_GT : ℕ := 0x08

/-- The operation ID for equality. -/
def OP_EQ : ℕ := 0x09

/-- The operation ID for addition. -/
def OP_ADD : ℕ := 0x0A

/-- The operation ID for subtraction. -/
def OP_SUB : ℕ := 0x0B

/-- The operation ID for unsigned less-or-equal. -/
def OP_LEU : ℕ := 0x0C

/-- The operation ID for signed less-or-equal. -/
def OP_LE : ℕ := 0x0D

/-- The operation ID for bitwise and. -/
def OP_AND : ℕ := 0x0E

/-- The operation ID for bitwise or. -/
def OP_OR : ℕ := 0x0F

/-- The operation ID for bitwise xor. -/
def OP_XOR : ℕ := 0x10

/-! ## 32-Bit Operations -/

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

/-- The operation ID for 32-bit signed greater-than. -/
def OP_GT_W : ℕ := 0x18

/-- The operation ID for 32-bit equality. -/
def OP_EQ_W : ℕ := 0x19

/-- The operation ID for 32-bit addition, sign-extended. -/
def OP_ADD_W : ℕ := 0x1A

/-- The operation ID for 32-bit subtraction, sign-extended. -/
def OP_SUB_W : ℕ := 0x1B

/-- The operation ID for 32-bit unsigned less-or-equal. -/
def OP_LEU_W : ℕ := 0x1C

/-- The operation ID for 32-bit signed less-or-equal. -/
def OP_LE_W : ℕ := 0x1D

/-! ## Shifts, Sign Extensions and Bit Manipulation -/

/-- The operation ID for shift left logical, by the low 6 bits of `b`. -/
def OP_SLL : ℕ := 0x21

/-- The operation ID for shift right logical, by the low 6 bits of `b`. -/
def OP_SRL : ℕ := 0x22

/-- The operation ID for shift right arithmetic, by the low 6 bits of `b`. -/
def OP_SRA : ℕ := 0x23

/-- The operation ID for 32-bit shift left logical, sign-extended. -/
def OP_SLL_W : ℕ := 0x24

/-- The operation ID for 32-bit shift right logical, sign-extended. -/
def OP_SRL_W : ℕ := 0x25

/-- The operation ID for 32-bit shift right arithmetic, sign-extended. -/
def OP_SRA_W : ℕ := 0x26

/-- The operation ID for sign extension of the low byte of `b`. -/
def OP_SIGNEXTEND_B : ℕ := 0x27

/-- The operation ID for sign extension of the low 16 bits of `b`. -/
def OP_SIGNEXTEND_H : ℕ := 0x28

/-- The operation ID for sign extension of the low 32 bits of `b`. -/
def OP_SIGNEXTEND_W : ℕ := 0x29

/-- The operation ID for byte reversal of `b`. -/
def OP_REV8 : ℕ := 0x30

/-- The operation ID for the low 32 bits of `a` and of `b`, packed. -/
def OP_PACK : ℕ := 0x31

/-- The operation ID for the low bytes of `a` and of `b`, packed. -/
def OP_PACK_H : ℕ := 0x32

/-- The operation ID for the low 16 bits of `a` and of `b`, packed and sign-extended. -/
def OP_PACK_W : ℕ := 0x33

/-- The operation ID for rotate left, by the low 6 bits of `b`. -/
def OP_ROL : ℕ := 0x34

/-- The operation ID for 32-bit rotate left, sign-extended. -/
def OP_ROL_W : ℕ := 0x35

/-- The operation ID for rotate right, by the low 6 bits of `b`. -/
def OP_ROR : ℕ := 0x36

/-- The operation ID for 32-bit rotate right, sign-extended. -/
def OP_ROR_W : ℕ := 0x37

/-- The operation ID for count of the leading zeros of `b`. -/
def OP_CLZ : ℕ := 0x38

/-- The operation ID for count of the leading zeros of the low 32 bits of `b`. -/
def OP_CLZ_W : ℕ := 0x39

/-- The operation ID for count of the trailing zeros of `b`. -/
def OP_CTZ : ℕ := 0x3A

/-- The operation ID for count of the trailing zeros of the low 32 bits of `b`. -/
def OP_CTZ_W : ℕ := 0x3B

/-- The operation ID for count of the set bits of `b`. -/
def OP_CPOP : ℕ := 0x3C

/-- The operation ID for count of the set bits of the low 32 bits of `b`. -/
def OP_CPOP_W : ℕ := 0x3D

/-- The operation ID for each byte of `b` made all ones if it is not zero. -/
def OP_ORC_B : ℕ := 0x3E

/-- The operation ID for `a` with one bit cleared. -/
def OP_BCLR : ℕ := 0x3F

/-- The operation ID for one bit of `a`. -/
def OP_BEXT : ℕ := 0x40

/-- The operation ID for `a` with one bit inverted. -/
def OP_BINV : ℕ := 0x41

/-- The operation ID for `a` with one bit set. -/
def OP_BSET : ℕ := 0x42

/-- The operation ID for shift left logical of the low 32 bits of `a`, zero-extended. -/
def OP_SLL_U_W : ℕ := 0x43

/-! ## Absolute Value Comparisons -/

/-- The operation ID for `|a| < |b|` with `a` negative and `b` non-negative. -/
def OP_LT_ABS_NP : ℕ := 0x50

/-- The operation ID for `|a| < |b|` with `a` non-negative and `b` negative. -/
def OP_LT_ABS_PN : ℕ := 0x51

/-! ## Bit Manipulation and Shift-and-Add

Zbb/Zbkb bitwise operations and Zba shift-and-add (`c = b + (a << shift)`). -/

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

A ZisK-only predicate: `c = flag = 1` iff `a` or `b` is not a multiple of 8. -/

/-- The operation ID for "`a` or `b` is not a multiple of 8". -/
def OP_UNAL8 : ℕ := 0x5A

/-! ## Public Outputs -/

/-- The operation ID for writing a public output. -/
def OP_PUBOUT : ℕ := 0xA0

/-! ## Multiplications and Divisions -/

/-- The operation ID for the low 64 bits of a product. -/
def OP_MULU : ℕ := 0xB0

/-- The operation ID for the high 64 bits of an unsigned product. -/
def OP_MULUH : ℕ := 0xB1

/-- The operation ID for the high 64 bits of a signed-by-unsigned product. -/
def OP_MULSUH : ℕ := 0xB3

/-- The operation ID for the low 64 bits of a signed product. -/
def OP_MUL : ℕ := 0xB4

/-- The operation ID for the high 64 bits of a signed product. -/
def OP_MULH : ℕ := 0xB5

/-- The operation ID for the 32-bit product, sign-extended to 64 bits. -/
def OP_MUL_W : ℕ := 0xB6

/-- The operation ID for the unsigned quotient. -/
def OP_DIVU : ℕ := 0xB8

/-- The operation ID for the unsigned remainder. -/
def OP_REMU : ℕ := 0xB9

/-- The operation ID for the signed quotient, truncated. -/
def OP_DIV : ℕ := 0xBA

/-- The operation ID for the signed remainder, with the sign of the dividend. -/
def OP_REM : ℕ := 0xBB

/-- The operation ID for the 32-bit unsigned quotient, sign-extended. -/
def OP_DIVU_W : ℕ := 0xBC

/-- The operation ID for the 32-bit unsigned remainder, sign-extended. -/
def OP_REMU_W : ℕ := 0xBD

/-- The operation ID for the 32-bit signed quotient, sign-extended. -/
def OP_DIV_W : ℕ := 0xBE

/-- The operation ID for the 32-bit signed remainder, sign-extended. -/
def OP_REM_W : ℕ := 0xBF

/-! ## Free-Input Calls and Halting -/

/-- The operation ID for passing a parameter to a free-input call. -/
def OP_FCALL_PARAM : ℕ := 0xF6

/-- The operation ID for a free-input call. -/
def OP_FCALL : ℕ := 0xF7

/-- The operation ID for getting the next result of a free-input call. -/
def OP_FCALL_GET : ℕ := 0xF8

/-- The operation ID for halting with an error. -/
def OP_HALT : ℕ := 0xFF

attribute [opcodes] OP_FLAG OP_COPYB OP_MINU OP_MIN OP_MAXU OP_MAX OP_LTU OP_LT
  OP_GT OP_EQ OP_ADD OP_SUB OP_LEU OP_LE OP_AND OP_OR
  OP_XOR OP_MINU_W OP_MIN_W OP_MAXU_W OP_MAX_W OP_LTU_W OP_LT_W OP_GT_W
  OP_EQ_W OP_ADD_W OP_SUB_W OP_LEU_W OP_LE_W OP_LT_ABS_NP OP_LT_ABS_PN OP_BREV8
  OP_ANDN OP_ORN OP_XNOR OP_SH1ADD OP_SH2ADD OP_SH3ADD OP_UNAL8 OP_PUBOUT
  OP_MULU OP_MULUH OP_MULSUH OP_MUL OP_MULH OP_MUL_W OP_DIVU OP_REMU
  OP_DIV OP_REM OP_DIVU_W OP_REMU_W OP_DIV_W OP_REM_W
  OP_SLL OP_SRL OP_SRA OP_SLL_W OP_SRL_W OP_SRA_W OP_SIGNEXTEND_B OP_SIGNEXTEND_H OP_SIGNEXTEND_W
  OP_REV8 OP_PACK OP_PACK_H OP_PACK_W OP_ROL OP_ROL_W OP_ROR OP_ROR_W OP_CLZ OP_CLZ_W OP_CTZ
  OP_CTZ_W OP_CPOP OP_CPOP_W OP_ORC_B OP_BCLR OP_BEXT OP_BINV OP_BSET OP_SLL_U_W
  OP_FCALL_PARAM OP_FCALL OP_FCALL_GET OP_HALT

end Zisk
