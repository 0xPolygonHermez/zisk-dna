import Mathlib.Data.Nat.Notation

/-!
# Bus IDs

The IDs of the buses the AIRs use.
-/

namespace Zisk

/-- The bus ID for operation messages. -/
def OPERATION_BUS_ID : ℕ := 5000

/-- The bus ID of Main's continuations. -/
def MAIN_CONTINUATION_BUS_ID : ℕ := 1000

/-- The bus ID of the memory's continuations. -/
def MEMORY_CONTINUATION_BUS_ID : ℕ := 11

/-- The bus ID of RomData's continuations. -/
def ROM_DATA_CONTINUATION_BUS_ID : ℕ := 12

/-- The bus ID of the ROM. -/
def ROM_BUS_ID : ℕ := 7890

/-- The bus ID of memory accesses. -/
def MEMORY_BUS_ID : ℕ := 10

/-- The bus ID of the arithmetic table. -/
def ARITH_TABLE_BUS_ID : ℕ := 331

/-- The bus ID of the arithmetic range table. -/
def ARITH_RANGE_TABLE_BUS_ID : ℕ := 330

/-- The bus ID of the binary table. -/
def BINARY_TABLE_BUS_ID : ℕ := 125

/-- The bus ID of the binary extension table. -/
def BINARY_EXTENSION_TABLE_BUS_ID : ℕ := 124

/-- The bus ID of MemAlign's program ROM. -/
def MEMORY_ALIGN_ROM_BUS_ID : ℕ := 133

/-- The bus ID of the table of pairs of bytes. -/
def DUAL_RANGE_BYTE_BUS_ID : ℕ := 88

end Zisk
