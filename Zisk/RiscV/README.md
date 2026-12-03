# ZisK and RISC-V

The end-to-end theorem says that what ZisK proves for a program is what
the program does as RISC-V; every difference below either makes that false for some programs, or is
a convention the theorem has to state. So each one is handled in one of four ways:

- **Profile**: sail-riscv's configuration for ZisK
  ([sail-riscv-zisk-lean](https://github.com/hecmas/sail-riscv-zisk-lean), `config/zisk_profile.py`)
  makes RISC-V behave as ZisK does.
- **Machine**: our machine (`Zisk/RiscV/Machine.lean`) states it as a convention of the execution
  environment, as any RISC-V platform states its own (where a program starts, how it ends).
- **Precondition**: the theorem assumes the program does not do it. Compiled programs normally do
  not, but the user carries the assumption.
- **Out of scope**: not handled yet.

How RISC-V is defined here: sail-riscv, the official model, generated to Lean, on ZisK's profile;
run by our machine, which answers the model's effects (see `Zisk/RiscV/Machine.lean`). ZisK's side
is its transpiler (`Zisk/RiscV/Transpile.lean`, checked against ZisK's Rust) and its machine
(`Zisk/ISA/`).

## Summary

| # | Difference | Handled by | Could ZisK change it? |
|---|---|---|---|
| 1 | Extensions ZisK does not implement | Profile | Not needed |
| 2 | A trap ends the run | Machine | Possibly: trap to a handler |
| 3 | `ecall` overwrites `ra` | Precondition | **Yes**: keep `ra`, use `mepc` |
| 4 | Where a run starts and how it ends | Machine | Not needed: a convention |
| 5 | Memory: three regions | Profile | Not needed |
| 6 | ZisK's registers live in the RAM | Precondition (or profile) | **Yes**: keep them out of the program's RAM |
| 7 | CSRs are plain memory cells | Precondition | Partly |
| 8 | ZisK's calls hijack CSR numbers | Out of scope | **Yes**: a custom extension, or `ecall` |
| 9 | The free input | Machine | Not needed: an input device |
| 10 | `lr`/`sc` keep no reservation | Out of scope | **Yes**: one reservation register |
| 11 | Code runs only from what was transpiled | Precondition | Partly |
| 12 | Execute-only code is not readable | Precondition | **Yes**: copy code into the ROM data |

## The Differences

### 1. Extensions ZisK does not implement

- **RISC-V**: an implementation chooses its extensions; an instruction of one it does not implement
  raises an illegal-instruction exception.
- **ZisK**: its transpiler, in its default build, translates RV64I, M, A, Zba, Zbb, Zbs, Zbkb,
  Zicsr and Zifencei. Compressed instructions (C), floats (F, D), Zbc, Zbkc, Zbkx and Zicond are
  behind features off by default; a word it does not translate becomes a halt with an error.
- **Handled by**: the profile enables exactly these extensions, so RISC-V's illegal instruction and
  ZisK's halt are both a failure of the run (with 2).
- **Status**: verified (`transpilers/riscv/Cargo.toml`, features; `riscv2zisk_context.rs`,
  `Reserved => halt_with_error`).

### 2. A trap ends the run

- **RISC-V**: an exception (a fault, an illegal instruction) traps: the hart jumps to the handler at
  `mtvec`, which may handle it and resume the program.
- **ZisK**: there is no trap; a fault or an illegal instruction is a halt with an error, a run that
  cannot be proved.
- **Handled by**: the machine. It points `mtvec` outside every region, and a step that traps ends
  the run in failure. A program that relies on a trap handler (to emulate misaligned accesses, say)
  is not one ZisK can run.
- **Could ZisK change it?** Possibly: ZisK already keeps `mtvec` in a CSR cell; a trap could jump
  there, as RISC-V does. Whether it is worth it depends on whether programs need handlers.
- **Status**: verified for halts (`halt_with_error`); the machine's convention is ours.

### 3. `ecall` overwrites `ra`

- **RISC-V**: `ecall` raises an environment-call exception and changes no general register; the
  handler returns with `mret` to `mepc`.
- **ZisK**: `ecall` jumps to the BIOS's handler and stores the return address `pc + 4` in `ra`
  (`x1`), which the program loses.
- **Handled by**: a precondition, for now: the program makes no `ecall` but the exit system call
  (`a7 = 93`), which does not return, so `ra` does not matter. The machine ends the run there.
- **Could ZisK change it?** **Yes**: store the return address where RISC-V does (`mepc`, a CSR
  cell), or in one of ZisK's own registers (`r32`–`r39`), and leave `ra` alone. Then every `ecall`
  is RISC-V's, and the precondition goes.
- **Status**: verified (`riscv2zisk_context.rs`, `ecall`; `Zisk/RiscV/Transpile.lean`, `ecall`,
  checked against the Rust).

### 4. Where a run starts and how it ends

- **RISC-V**: the standard says neither; a platform does (a reset address, a boot loader, a test
  device that stops the simulation).
- **ZisK**: its BIOS starts the program at its entry with `a0` = the input's address, `a1` = the
  output's, `ra` = a return address into the BIOS; the run ends in success when the program returns
  there, or makes the exit system call (`ecall`, `a7 = 93`) with `a0 = 0`; the output is the words
  at `OUTPUT_ADDR`.
- **Handled by**: the machine, as conventions of the execution environment (`IsStart`, `step`).
- **Status**: verified (`core/src/rom_layout.rs`: `store("reg", 10)`, `store("reg", 11)`,
  `store_pc("reg", 1)`, `CAUSE_EXIT = 93`).

### 5. Memory: three regions

- **RISC-V**: a platform declares its memory regions and what each allows (PMAs).
- **ZisK**: the input (read-only), the ROM (read-only: the program's code and constants) and the RAM
  (read and write); an access outside them, or against them, cannot be proved.
- **Handled by**: the profile declares exactly these regions, with these permissions, so an access
  outside them is an access fault (a failure, with 2) on both sides.
- **Status**: verified (`core/src/mem.rs`; `config/zisk_profile.py` and the generated
  `initialize_registers`, which sets `pma_regions`).

### 6. ZisK's registers live in the RAM

- **RISC-V**: the registers are not memory.
- **ZisK**: its registers `r0`–`r39` have slots at the start of the system area, in the RAM
  (`SYS_ADDR`); the CSRs and the output follow.
- **Handled by**: a precondition: the program accesses none of the system area but the output. Or,
  better, the profile: leave the system area out of the regions, so an access there faults on the
  RISC-V side too.
- **Could ZisK change it?** **Yes**: put the system area outside the program's RAM, or make the
  memory machines refuse program accesses there.
- **Status**: the layout is verified (`core/src/mem.rs`); what ZisK does when a program accesses a
  register slot is to verify.

### 7. CSRs are plain memory cells

- **RISC-V**: each CSR has a meaning: `mstatus`, `mtvec`, the counters (`cycle`, `instret`, `time`),
  read-only and WARL fields.
- **ZisK**: a CSR is an 8-byte cell at `CSR_ADDR + 8·csr`; `csrrw` and friends read and write it,
  with none of those meanings (`cycle` reads what the cell holds).
- **Handled by**: a precondition: the program accesses no CSR (bar reading `marchid`, which ZisK's
  BIOS sets to ZisK's ID, as the profile does).
- **Could ZisK change it?** Partly: give the CSRs programs use (`cycle`, `instret`) their meaning,
  or refuse the others.
- **Status**: verified (`riscv2zisk_context.rs`, `csrrw`: a store to `CSR_ADDR + csr·8`).

### 8. ZisK's calls hijack CSR numbers

- **RISC-V**: vendor-specific instructions go in the opcode space reserved for them (custom-0 to
  custom-3), or through `ecall`.
- **ZisK**: precompiles (hashes, elliptic curves, big integers, DMA) and the free-input calls
  (`fcall`) are accesses to particular CSR numbers (from `0x800`; `0x8C0`, `0x8F0`, `0xFFE`), some
  followed by instructions that carry more operands.
- **Handled by**: out of scope: the first theorem is about programs that make no such call.
- **Could ZisK change it?** **Yes**: a custom extension (an `Xzisk` in custom opcode space), which
  RISC-V tools and models can describe; or calls through `ecall`, as SP1 does. Either gives the
  calls a standard place.
- **Status**: verified (`riscv2zisk_context.rs`: `CSR_PRECOMPILED`, `CSR_FCALL_ADDR_START = 0x8C0`,
  `CSR_FCALL_PARAM_ADDR_START = 0x8F0`, `CSR_FCALL_GET_ADDR = 0xFFE`).

### 9. The free input

- **RISC-V**: nothing to say: it is a device.
- **ZisK**: an 8-byte load of `FREE_INPUT_ADDR` returns a value the prover chooses, at each read
  (the answer of the last `fcall`, in an honest run).
- **Handled by**: the machine: such a read returns the step's free input, a value the theorem
  quantifies over, as ZisK's own theorem (`ziskSystem_run`) does. It is how RISC-V platforms
  describe a device register.
- **Status**: verified (`core/src/mem.rs`; `Zisk/ISA/MemoryMap.lean`, `FREE_INPUT_ADDR`).

### 10. `lr`/`sc` keep no reservation

- **RISC-V**: `lr` makes a reservation; `sc` succeeds only if it holds, and must fail without one
  (an `sc` with no `lr` before it, for one).
- **ZisK**: `lr` is a plain load; `sc` always stores and writes 0 (success) to `rd`.
- **Handled by**: out of scope for now (the atomics come after the base instructions). sail-riscv's
  Lean leaves its reservation functions undefined (axioms), so the machine will have to give them a
  meaning.
- **Could ZisK change it?** **Yes**: one reservation, an address, set by `lr`, checked and cleared
  by `sc`. Compiled code pairs `lr` and `sc`, so it is a corner case, but a cheap one.
- **Status**: verified (`riscv2zisk_context.rs`: `LrD => load_op`, `sc_w`: the store, then 0 to
  `rd`).

### 11. Code runs only from what was transpiled

- **RISC-V**: any executable address can run, whatever bytes it holds.
- **ZisK**: only the instructions the transpiler made of the program's code exist; the ROM's other
  bytes (constants), the BIOS and ZisK's library are not the program's code.
- **Handled by**: the profile makes the RAM and the input not executable, so a jump there faults on
  both sides. Within the ROM region, a precondition: the program jumps only to its code.
- **Could ZisK change it?** Partly: the regions are fixed by the profile, not by the program, so
  the ROM's constants stay executable to RISC-V.
- **Status**: the transpiler's side is verified (`Zisk/RiscV/Transpile.lean`); the rest follows
  from the ROM machine (`Zisk/Airs/Rom.lean`), which holds only the program's instructions.

### 12. Execute-only code is not readable

- **RISC-V**: a load from the code reads its bytes, if the region is readable (the ROM is).
- **ZisK**: the transpiler copies a code segment's bytes into the ROM's data only when the segment
  is readable; an execute-only one reads as nothing.
- **Handled by**: a precondition: the program reads none of its code.
- **Could ZisK change it?** **Yes**: copy every code segment's bytes into the ROM's data.
- **Status**: to verify (`transpilers/riscv/src/elf_extraction.rs`).
