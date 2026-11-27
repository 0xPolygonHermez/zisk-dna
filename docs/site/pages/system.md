# The ZisK System

The ZisK system assembles the pieces: it gives every bus a meaning, ranks every message, lists the AIRs, and adds the global terms. Each AIR is proved sound in its own file, for any channel assignment that gives its buses their meanings; the system fixes one assignment and checks it.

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
| Ranges | `2²⁰ + pair(min, max)` | a value in `[min, max]` | range tables | BinaryAdd, BinaryExtension, Mem, InputData, Main, MemAlignByte |
| Memory | 10 | **counted** | Mem, InputData, RomData; MemAlign, MemAlignByte relay | Main, ROM (data rows); MemAlign, MemAlignByte |
| Main continuation | 1000 | **counted** | Main, global start | Main, global end |
| Memory continuation | 11 | **counted** | Mem, InputData, a global start for each | Mem, InputData |
| ROM data continuation | 12 | **counted** | RomData, global start | RomData |

The assignment is [[Zisk.channel]]. On the operation bus, a message promises something only for an operation that is supported ([[Zisk.supportedOps]]) and whose operands are 32-bit limbs.
<!-- An AIR that might push an unmodelled operation has nothing to prove about it until that operation is modelled. -->

{{decl Zisk.operation source}}

## The AIRs and Their Ranks

The framework needs a rank on messages under which every AIR proves its facts from facts of lower rank only. The order of the AIRs in the list does not matter. The AIRs are:

1. **Tables.** Five range tables, the dual byte table, the binary and binary extension tables, the arithmetic table and range table, and the ROM. They rely on nothing; every row they push is true by construction. The ROM's columns are cached: on instances that open the commitment of `prog` ([[Zisk.Program.romCommitment]]), it pushes rows of `prog` ([[Zisk.romAir_soundness]]), and its data rows pull the program's data on the memory bus. The verifier holds that commitment, so the system does not depend on the program ([[Zisk.ziskSystem_system]]).
2. **Operations.** [[Zisk.binaryAddAir]] (64-bit additions), [[Zisk.binaryAir]] (comparisons, bitwise operations, `SH*ADD`, min/max, and the 32-bit variants, byte by byte), [[Zisk.binaryExtensionAir]] (shifts, rotations, bit operations, sign extensions, counts) and [[Zisk.arithAir]] (multiplications and divisions in 16-bit chunks). They prove operations from their tables and ranges. Arith also relies on Binary's comparisons to check a remainder against its divisor, on the same bus where it proves multiplications ([[Zisk.ArithRanks]]).
3. **Mem**, **InputData** and **RomData**. The RAM's log, the reads of the inputs and the reads of the program's read-only data, with `M` rows per instance.
4. **Main**. The main processor, with `N` rows per instance. It relies on the operation bus and the ROM, and counts the memory and continuation buses.
5. **MemAlignByte**, **MemAlign's ROM** and **MemAlign**. They are the relays of the memory bus.

The rank follows the providers: every message off the operation bus (tables, ROM, ranges) has rank 0, an operation rank 1, and a multiplication or division rank 2, above the comparisons Arith uses ([[Zisk.ziskRank]]). Mem, InputData, RomData, Main and the relays need nothing of the rank: what they push follows from their constraints, or is counted rather than predicated.

{{decl Zisk.ziskRank}}

## What Each AIR Proves

Each soundness theorem says, for every instance that satisfies the AIR's constraints and gets its guarantees, that every message it pushes is true, plus its spec.

{{list Zisk.binaryAddAir_soundness Zisk.binaryAir_soundness Zisk.binaryExtensionAir_soundness Zisk.arithAir_soundness Zisk.romAir_soundness Zisk.memAir_soundness Zisk.mainAir_soundness Zisk.memAlignByteAir_soundness Zisk.memAlignAir_soundness}}

Main's spec is the heart of the proof: every row is one step of the machine, from any memory its loads agree with ([[Zisk.MainSpec]]). The row's operands are the step's, its result is the step's result in 32-bit limbs, and the store is the step's store. Main proves this from the guarantees of the operation bus (the result of an external operation is [[Zisk.opResult]]) and of the ROM (its columns are the instruction at `pc`).

{{decl Zisk.MainSpec}}

TODO: Complete

## System Soundness

The framework's theorem gives three facts about an accepted witness of the ZisK system:

- Every Main instance meets [[Zisk.MainSpec]] ([[Zisk.ziskSystem_main_spec]]).
- Every Mem instance meets its range, region and last-step bounds ([[Zisk.ziskSystem_mem_bounds]]), and every InputData instance its range and region bounds ([[Zisk.ziskSystem_input_bounds]]).
- On the memory and continuation buses, the messages pushed are the messages pulled, up to order ([[Zisk.ziskSystem_matched]]).
- So the segments chain. Main's instances are segments `0, …, n - 1`, one each, from `BOOT_ADDR` with `c = 0` to `END_PC_ADDR` with `c = 0` ([[Zisk.ziskSystem_segments]]). Mem's are a chain from the empty log, whose accesses form one memory log ([[Zisk.ziskSystem_memSegments]], [[Zisk.ziskSystem_memLog]]); InputData's a chain from the inputs' first word, whose reads at one address all return one value ([[Zisk.ziskSystem_inputSegments]], [[Zisk.ziskSystem_inputs]]). The two share the memory continuation bus, apart by their `base_address`. RomData's are a chain on their own bus, whose rows all repeat an initialization ([[Zisk.ziskSystem_romDataSegments]], [[Zisk.ziskSystem_romData]]). Why counting gives a chain, where a predicate cannot, is in [Arguments on Lists](#arguments).

It also shows that every public output is pulled: some row of Main runs a `PUBOUT` of it ([[Zisk.ziskSystem_outputs_pulled]]).

TODO: Complete
