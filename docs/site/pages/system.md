# The ZisK System

`Zisk/System.lean` assembles the pieces: it gives every bus a meaning, lists the AIRs in an order that the framework accepts, and adds the global terms. Each AIR is proved sound in its own file, for any channel assignment that gives its buses their meanings; this file fixes one assignment and checks it.

## The Buses

| Bus | ID | Meaning | Provided by | Used by |
|---|---|---|---|---|
| Operation | 5000 | [[Zisk.operation]]: `op(a, b) = (c, flag)` | BinaryAdd, Binary, BinaryExtension, Arith; global terms for `PUBOUT` | Main; Arith (comparisons) |
| ROM | 7890 | [[Zisk.romChannel]]: the instruction at `pc` | ROM | Main |
| Binary table | 125 | [[Zisk.binaryTable]] rows | binary table | Binary |
| Binary extension table | 124 | its rows | binary extension table | BinaryExtension |
| Arith table, range table | 331, 330 | flag combinations, chunk ranges | the two tables | Arith |
| MemAlign ROM | 133 | the lines of its programs | MemAlign's ROM | MemAlign |
| Dual byte | 88 | pairs of bytes | dual range table | MemAlign, MemAlignByte |
| Ranges | `2²⁰ + pair(min, max)` | a value in `[min, max]` | range tables | BinaryAdd, BinaryExtension, Mem, Main, MemAlignByte |
| Memory | 10 | **counted** | Mem; MemAlign, MemAlignByte relay | Main; MemAlign, MemAlignByte |
| Main continuation | 1000 | **counted** | Main, global start | Main, global end |
| Mem continuation | 11 | **counted** | Mem, global start | Mem |

The assignment is [[Zisk.channel]]. On the operation bus, a message promises something only for an operation that is modelled ([[Zisk.modelledOps]]) and whose operands are 32-bit limbs. An AIR that might push an unmodelled operation has nothing to prove about it until that operation is modelled.

{{decl Zisk.operation source}}

## The AIRs, in Order

The framework needs an order in which no AIR relies on a fact that it, or a later AIR, establishes ([[Zisk.ziskSystem_ordered]]). Providers come first:

1. **Tables.** Five range tables, the dual byte table, the binary and binary extension tables, the arithmetic table and range table, and the ROM. They rely on nothing; every row they push is true by construction.
2. **Operations.** [[Zisk.binaryAddAir]] (64-bit additions), [[Zisk.binaryAir]] (comparisons, bitwise operations, `SH*ADD`, min/max, and the 32-bit variants, byte by byte), [[Zisk.binaryExtensionAir]] (shifts, rotations, bit operations, sign extensions, counts) and [[Zisk.arithAir]] (multiplications and divisions in 16-bit chunks). Arith relies on Binary's comparisons to check a remainder against its divisor, so it comes after Binary; the order is per message, which lets it prove multiplications on the same bus.
3. **Mem**, the memory log, with `M` rows per instance.
4. **Main**, with `N` rows per instance. It relies on the operation bus and the ROM, and counts the memory and continuation buses.
5. **MemAlignByte**, **MemAlign's ROM** and **MemAlign**, the relays of the memory bus.

{{decl Zisk.ziskSystem_ordered}}

## What Each AIR Proves

Each soundness theorem says, for every instance that satisfies the AIR's constraints and gets its guarantees, that every message it pushes is true, plus its spec.

{{list Zisk.binaryAddAir_soundness Zisk.binaryAir_soundness Zisk.binaryExtensionAir_soundness Zisk.arithAir_soundness Zisk.romAir_soundness Zisk.memAir_soundness Zisk.mainAir_soundness Zisk.memAlignByteAir_soundness Zisk.memAlignAir_soundness}}

Main's spec is the heart of the proof: every row is one step of the machine, from any memory its loads agree with ([[Zisk.MainSpec]]). The row's operands are the step's, its result is the step's result in 32-bit limbs, and the store is the step's store. Main proves this from the guarantees of the operation bus (the result of an external operation is [[Zisk.opResult]]) and of the ROM (its columns are the instruction at `pc`).

{{decl Zisk.MainSpec}}

Arith is the most involved operation AIR. Its module docstring works a full example, `MULH(-2, 3)`, column by column, and explains how the carries cancel and why each chunk equation holds over the integers, not only in the field.

## System Soundness, Applied

The framework's theorem gives three facts about an accepted witness of the ZisK system:

- every Main instance meets [[Zisk.MainSpec]] ([[Zisk.ziskSystem_main_spec]]);
- every Mem instance meets its range, region and last-step bounds ([[Zisk.ziskSystem_mem_bounds]]);
- on the memory and continuation buses, the messages pushed are the messages pulled, up to order ([[Zisk.ziskSystem_matched]]).

It also shows that every public output is pulled: some row of Main runs a `PUBOUT` of it ([[Zisk.ziskSystem_outputs_pulled]]).

## The Segments Form Chains

On Main's continuation bus, counting gives a single chain ([[Zisk.ziskSystem_segments]]). The Main instances are numbered `0, …, n - 1`, one each. Segment 0 starts at `BOOT_ADDR` with `c = 0`, each segment starts where the one before ended, and only the last ends, at `END_PC_ADDR` with `c = 0`.

{{decl Zisk.ziskSystem_segments}}

Mem's segments chain the same way, from the empty log ([[Zisk.ziskSystem_memSegments]]). Their numbers are not range-checked: [[PilLean.chain_of_counts_mod]] counts them modulo `p`. Chained, their accesses form one log from the start ([[Zisk.ziskSystem_memLog]]), which [Memory, End to End](#memory) picks up.
