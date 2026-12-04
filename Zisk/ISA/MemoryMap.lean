import Mathlib.Data.Nat.Notation

/-!
# The Memory Map

ZisK's memory has three regions: the input data, which the program only reads; the ROM, which
holds its instructions and its read-only data; and the RAM, which it reads and writes. Each is held
by a memory machine of its own, and an access outside them has no machine to prove it.

The regions are ZisK's (`core/src/mem.rs`): addresses have 33 bits, and the RAM ends past `2³²`. The
sizes are those of the memory machines, which is what a proof can use; ZisK's executors reserve
less of the input data and of the RAM unless built with the features `input_2gb` and `ram_2gb`.
-/

namespace Zisk

/-- The first byte of the input data. -/
def INPUT_ADDR : ℕ := 0x2000_0000

/-- The word of free input, the first of the input data: each read of it returns a value the
prover chooses, such as a result of a free-input call. -/
def FREE_INPUT_ADDR : ℕ := INPUT_ADDR

/-- The bytes of the input data: 2 GB . -/
def MAX_INPUT_SIZE : ℕ := 0x8000_0000

/-- The first byte of the ROM. -/
def ROM_ADDR : ℕ := 0xA800_0000

/-- The bytes of the ROM: 128 MB. -/
def ROM_SIZE : ℕ := 0x0800_0000

/-- The first byte of the RAM. -/
def RAM_ADDR : ℕ := 0xC000_0000

/-- The bytes of the RAM: 2 GB. -/
def RAM_SIZE : ℕ := 0x8000_0000

/-- The bytes of the stack, the first part of the RAM: 4 MB. -/
def STACK_SIZE : ℕ := 0x40_0000

/-- The first byte of the system area, after the stack: the registers' slots, the CSRs and the
precompiles' parameters. -/
def SYS_ADDR : ℕ := RAM_ADDR + STACK_SIZE

/-- The bytes of the system area: 64 KB. -/
def SYS_SIZE : ℕ := 0x1_0000

/-- The CSRs' slots, in the system area: 8 bytes each. -/
def CSR_ADDR : ℕ := SYS_ADDR + 0x8000

/-- The slot of `mtvec`, CSR `0x305`. -/
def MTVEC_ADDR : ℕ := CSR_ADDR + 0x305 * 8

/-- The slot of `marchid`, CSR `0xF12`. -/
def ARCH_ID_CSR_ADDR : ℕ := CSR_ADDR + 0xF12 * 8

/-- The first byte of the output, after the system area: the words a successful run publishes. -/
def OUTPUT_ADDR : ℕ := SYS_ADDR + SYS_SIZE

end Zisk
