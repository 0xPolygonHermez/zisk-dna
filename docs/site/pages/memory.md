# Memory

Main reads and writes memory through the memory bus. Three memories hold it, as aligned 8-byte words: Mem the RAM, as a log; InputData the inputs of the run, and RomData the program's read-only data, which it only reads. The ROM's data rows put the program's data in: read-only words into RomData, read-write words into the RAM. MemAlign and MemAlignByte prove every other access, of 1, 2 or 4 bytes or at an offset in its word, from the words it touches. This page follows a load or a store from Main down to the memories.

## Mem: The Memory as a Log

[[Zisk.memAir]] is a cut-down version of ZisK's `mem.pil`: one mutable region of 64-bit words, ZisK's RAM: byte addresses from `0xC000_0000`, 2 GB, so word addresses from `0x1800_0000` to `0x27FF_FFFF`. Its rows are the accesses of the run, sorted by address and then by step. Each read returns the value of the access before it at the same address, or 0 at an address's first access. On the memory bus it pushes each access at the byte address of its word, `addr · 8`, with width 8.

Mem runs in segments, like Main. A segment pulls where the log stands when it starts and pushes where it stands when it ends, on its continuation bus. One instance establishes that its rows follow on from where the log stood ([[Zisk.Mem.memAir_segment]]), and chained, the segments form one log ([[Zisk.ziskSystem_memLog]]).

{{decl Zisk.ziskSystem_memLog}}

Three checks keep the log honest. They are ZisK's, with ZisK's parameters:

- **Increments.** Each row's increment of address or step is a 22-bit and a 16-bit chunk, range-checked, so it is below `2³⁸` ([[Zisk.MemBounds]]).
- **Region.** Each segment starts at most `2³²` words above the region's first word and ends at most at its last word ([[Zisk.MemRegion]]). Addresses only go up within a segment, so every address is in the region.
- **Last step.** The step a segment hands on to the next is below `2³⁸` ([[Zisk.MemLastStep]]). With [[PilLean.steps_distinct]] this keeps any address from repeating a step.

Mem's soundness theorem states all three as its spec ([[Zisk.memAir_soundness]]).

The RAM's region, `0xC000_0000` to `0x1_3FFF_FFFF`, the inputs' and the ROM's lie apart: every address of Mem is a word of the RAM ([[Zisk.Mem.addr_le]]).

### Reads the Log Drops

Steps are field elements. Main's accesses are all below `2³⁹`, but MemAlign's ops can pull words at any step, as the next sections show. So the proof keeps only the accesses below step `2³⁹` ([[Zisk.Mem.Kept]], [[Zisk.Mem.keptAccesses]]). Every write is kept, because the memory bus ties every write to one of Main's stores. A run of reads past `2³⁹` at one address either comes first at its address and reads 0, or comes after the accesses kept there with none kept after it ([[Zisk.Mem.Mode]]). It cannot reach the next segment, which starts below `2³⁸`.

## InputData: The Inputs

[[Zisk.inputDataAir]] is ZisK's `Mem` template instantiated for the inputs: the read-only region of 64-bit words from `INPUT_ADDR = 0x2000_0000`, 2 GB, so word addresses from `0x0400_0000` to `0x13FF_FFFF`. The inputs are free: the prover chooses them, and the verifier never sees them. Its rows are the reads of the run there, sorted by address: the first read of an address returns any 64-bit value, range-checked in 16-bit chunks, and every other returns the value before it. Its steps are not ordered: the values never change, so the order of the reads at an address does not matter.

InputData runs in segments too, on the same continuation bus as Mem. Its messages start with its region's `base_address`, so the two chains never meet ([[Zisk.ziskSystem_contCounts]], [[Zisk.segments_of_counts]]). One instance establishes that each of its rows either repeats the row before it, address and value, is at a higher address, or is a free read of the region's first word ([[Zisk.inputDataAir_segment]]). Chained, all the reads of an address but the first word return one value: the input there ([[Zisk.ziskSystem_inputs]]).

{{decl Zisk.ziskSystem_inputs}}

The region's first word, at `FREE_INPUT_ADDR`, is the free input. A read of it marked `is_free_read` returns any 64-bit value, whatever the reads before it returned: it is how a program gets the results of its `fcall`s. So the reads of the first word are left out of the log, and the run takes, at each step, the value each of its loads sees there ([[Zisk.withFree]], [[Zisk.rowFree]]). One of ZisK's features is left out for now: the proof value `enable_input_data`, so the chain is always opened.

## The Program's Data

A program comes with data, in rows of four 64-bit words, as ZisK packs it into its ROM ([[Zisk.DataRow]]): read-only data in the ROM's region, from `0xA800_0000`, and read-write data, the RAM's initial contents. The ROM has a row for each, after the instructions, and the commitment binds them with the program. On the memory bus, a data row pulls its four words at step `MEMORY_INIT_STEP = 3` ([[Zisk.Program.dataMsgs]]): a read-only word as an initialization (`MEMORY_ROM_INIT_OP`), a read-write word as a store. Step 3 is the store of the run's first step, after its loads; the program's first instruction makes no memory access ([[Zisk.Program.Valid]]), so nothing reads memory before the data is there.

A read-write word is a store like Main's: a tree of Mem's writes, which is a single write since the word is aligned. So the RAM's log has the program's data written at step 3.

### RomData: The Read-Only Data

[[Zisk.romDataAir]] is ZisK's `RomData`: the reads of the ROM's region, in groups of rows at one word address. A group starts with an initialization at step 3, which RomData pushes and only the ROM's data rows pull, and every other row of the group repeats its address and value, as a load. One instance establishes that each of its rows either starts a group or repeats the row before it ([[Zisk.romDataAir_segment]]); chained on its own continuation bus, every row repeats an initialization ([[Zisk.ziskSystem_romData]]). The ROM pulls each initialization once, so every read of the ROM's region returns a word of the program's data.

{{decl Zisk.ziskSystem_romData}}

RomData deviates from ZisK in its padding: ZisK cancels padding rows with a lookup of multiplicity `-padding_size`, which a counted bus does not allow, so a padding row has `sel = 0`, reaches no bus, and cannot start a group.

## MemAlignByte: One Byte

A byte op reads the word that holds its byte at its step. If it writes, it writes the word back one step later with the byte replaced ([[Zisk.ByteOp.Valid]]). On the memory bus it pulls the word, or the word and its new value, and pushes the access of one byte.

{{decl Zisk.ByteOp.Valid}}

## MemAlign: Anything Else

MemAlign proves an access of width 1, 2, 4 or 8 at any byte of a word, from the one or two words it touches. It runs one of four short programs from its ROM, one line per row:

| Program | Lines | Used for |
|---|---|---|
| `RV` | read the word, give the value | a read within one word |
| `RWV` | read, write it back with the value in it, give the value | a write within one word |
| `RVR` | read the first word, give the value, read the second | a read across two words |
| `RWVWR` | read and write the first, give the value, write and read the second | a write across two words |

<figure class="fig">
<svg viewBox="0 0 760 170" role="img" aria-label="A 4-byte read at offset 6 of word a takes bytes 6 and 7 of word a and bytes 0 and 1 of word a+1">
<text x="10" y="34" class="code">word a</text>
<text x="10" y="94" class="code">word a + 1</text>
<g>
<rect class="box" x="100" y="14" width="56" height="32"/><rect class="box" x="156" y="14" width="56" height="32"/><rect class="box" x="212" y="14" width="56" height="32"/><rect class="box" x="268" y="14" width="56" height="32"/><rect class="box" x="324" y="14" width="56" height="32"/><rect class="box" x="380" y="14" width="56" height="32"/><rect class="accent" x="436" y="14" width="56" height="32"/><rect class="accent" x="492" y="14" width="56" height="32"/>
<text x="128" y="35" text-anchor="middle" class="code">0</text><text x="184" y="35" text-anchor="middle" class="code">1</text><text x="240" y="35" text-anchor="middle" class="code">2</text><text x="296" y="35" text-anchor="middle" class="code">3</text><text x="352" y="35" text-anchor="middle" class="code">4</text><text x="408" y="35" text-anchor="middle" class="code">5</text><text x="464" y="35" text-anchor="middle" class="code">6</text><text x="520" y="35" text-anchor="middle" class="code">7</text>
</g>
<g>
<rect class="accent" x="100" y="74" width="56" height="32"/><rect class="accent" x="156" y="74" width="56" height="32"/><rect class="box" x="212" y="74" width="56" height="32"/><rect class="box" x="268" y="74" width="56" height="32"/><rect class="box" x="324" y="74" width="56" height="32"/><rect class="box" x="380" y="74" width="56" height="32"/><rect class="box" x="436" y="74" width="56" height="32"/><rect class="box" x="492" y="74" width="56" height="32"/>
<text x="128" y="95" text-anchor="middle" class="code">0</text><text x="184" y="95" text-anchor="middle" class="code">1</text><text x="240" y="95" text-anchor="middle" class="code">2</text><text x="296" y="95" text-anchor="middle" class="code">3</text><text x="352" y="95" text-anchor="middle" class="code">4</text><text x="408" y="95" text-anchor="middle" class="code">5</text><text x="464" y="95" text-anchor="middle" class="code">6</text><text x="520" y="95" text-anchor="middle" class="code">7</text>
</g>
<text x="572" y="30" class="sub">R: pulls word a at step s</text>
<text x="572" y="90" class="sub">R: pulls word a + 1 at step s</text>
<text x="572" y="60" class="sub">V: pushes 4 bytes at 8a + 6</text>
<text x="100" y="140" class="sub">The value is bytes 6, 7 of word a, then bytes 0, 1 of word a + 1, little-endian. A write (RWVWR)</text>
<text x="100" y="158" class="sub">also pulls both words one step later, s + 1, with those bytes replaced and the others unchanged.</text>
</svg>
<figcaption>An RVR program: a 4-byte read at offset 6 spans two words.</figcaption>
</figure>

A row holds the 8 bytes of a word. The ROM's selectors say which bytes each line passes to its neighbour, so the value line sees exactly the bytes of the access. What an instance proves is a list of valid accesses ([[Zisk.AlignOp.Valid]], [[Zisk.MemAlignSpec]]). It pushes their messages and pulls the words they read and write. A read's value is the bytes of the words from its offset, zero past its width. A write leaves its bytes in place of those it found and the others as they were.

{{decl Zisk.AlignOp.Valid}}

MemAlign has no deviation from ZisK in its constraints. In particular its word address is not range-checked, as in ZisK, and that is what makes it a relay.

## Ops as Relays: Trees

MemAlign's ops pull words that need not be Mem's: an op's pulled word may be pushed by another op instead. [[PilLean.resolve]] turns each access Main pulls into a finite tree of ops whose leaves are messages Mem pushes ([[Zisk.Tree]]). What such a tree means is in `Zisk/Airs/Mem/Relays.lean`:

- **A load is a tree of reads at its step.** Every byte it returns is a byte of a leaf read, at the same address ([[Zisk.load_tree]]).
- **A store is a leaf, or one or two writes.** Its leaves are reads at its step (and maybe the next) and writes one or two steps later, holding what the store writes ([[Zisk.store_tree]], [[Zisk.Written]]). A write lands two steps later when the word an op writes is itself unaligned and another op writes it in turn.
- **Never three.** Two unaligned words side by side cannot both be written: the ops that would write them write a common word at the same step, which Mem cannot hold twice ([[Zisk.pair_absurd]]). This is the only place the trees need the memories' keys, and only for writes ([[Zisk.WriteKeys]]): InputData and RomData may hold the same read twice.

{{decl Zisk.store_tree}}

The bytes of a write follow it through the chain of ops. If a word holds what a store writes, and another word holds what that word writes, the second holds what the store writes ([[Zisk.WordFacts.compose]]).

## The Memory Bus, Resolved

For the ZisK system, the pieces combine as follows:

- What Main, the ROM's data rows and the relays pull is what the memories and the relays push, up to order, and fewer than `p` messages ([[Zisk.ziskSystem_memMsgPerm]]). The bus carries Main's registers too ([[Zisk.ziskSystem_memBusPerm]]), but apart by their op: the rest of the bus balances without them ([[Zisk.ziskSystem_regPerm]]).
- Each op of MemAlign and MemAlignByte means what its spec says ([[Zisk.ziskSystem_ops]]).
- So each access Main or the ROM pulls resolves to a tree whose leaves are the memories' messages, each used once. Their other messages are pulled by ops that only feed each other, and none of them is a write ([[Zisk.ziskSystem_resolve]], by [[PilLean.closed_pulls_no_store]]).
- The memories' loads and stores are word accesses at byte addresses `8n` with `n < 2³⁰`, each the message of one of their accesses: Mem's, InputData's, or a read of RomData ([[Zisk.ziskSystem_memLeaf]]). No two writes of the memories share an address and a step ([[Zisk.ziskSystem_memKeys]]): RomData never writes.

{{decl Zisk.ziskSystem_resolve}}

The shapes of the trees do not depend on their values. A load's leaves are reads at its step ([[Zisk.load_shape]]), and a store's leaves are reads at its step and writes one or two steps later ([[Zisk.store_shape]]). That is what places every access of row `t` in the step window `[4t + 1, 4t + 5]` that [[PilLean.reads_of_rows]] needs. [From Rows to a Run](#run) uses it.
