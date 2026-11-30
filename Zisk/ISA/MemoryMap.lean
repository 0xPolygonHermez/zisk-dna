import Mathlib.Data.Nat.Notation

/-!
# The Memory Map

ZisK's memory has three regions: the input data, which the program only reads; the ROM, which
holds its instructions and its read-only data; and the RAM, which it reads and writes. Each is held
by a memory machine of its own, and an access outside them has no machine to prove it.
-/

namespace Zisk

/-- The first byte of the input data. -/
def INPUT_ADDR : ℕ := 0x1000_0000

/-- The word of free input, the first of the input data: each read of it returns a value the
prover chooses, such as a result of a free-input call. -/
def FREE_INPUT_ADDR : ℕ := INPUT_ADDR

/-- The bytes of the input data: 2 GB. -/
def MAX_INPUT_SIZE : ℕ := 0x8000_0000

/-- The first byte of the ROM. -/
def ROM_ADDR : ℕ := 0x9000_0000

/-- The bytes of the ROM: 128 MB. -/
def ROM_SIZE : ℕ := 0x0800_0000

/-- The first byte of the RAM. -/
def RAM_ADDR : ℕ := 0xA000_0000

/-- The bytes of the RAM: 512 MB. -/
def RAM_SIZE : ℕ := 0x2000_0000

end Zisk
