# Reading the Code

This is a route through the code for anyone who wants to understand all of it. It has two passes. The first reads only the
*spec*: every definition, and the statement of every theorem, with no proofs. That is enough to
know what is claimed, and what each part of the proof contributes. The second pass reads the
proofs, from the framework's, which are short and general, to ZisK's.

> [!TIP]
> For the first pass, the [website](../README.md#the-website)'s Explorer shows any module with its proofs
> hidden: the module's own explanation, then each declaration with its docstring and its code,
> each theorem stopping at its statement. Click a name to see its proof and what it uses.
>
> For the second pass, open the file in an editor with the Lean extension: with the cursor inside a proof,
> the infoview shows the goal and the hypotheses at that point, which the text leaves out.

## The Layout

Three Lean libraries and the RISC-V model they depend on (see
[Toolchain and Dependencies](../README.md#toolchain-and-dependencies)):

```
Zisk/              ZisK, the goal
  ISA/             the machine the proof is about
  RiscV/           RISC-V words, decoded and translated to ZisK instructions
  Buses.lean       the bus IDs
  OperationBus.lean  writing on the operation bus, and what its messages mean
  Airs/            the AIRs, one file each, with their PIL in pil/ folders
  System.lean      the system and its soundness
  Segments.lean    the Main, Mem, InputData and RomData segments form chains
  MemoryBus.lean   Main's memory accesses resolve to words the memories hold
  Registers.lean   Main's registers, on the memory bus, hold the last value written to them
  Correct.lean     what an accepted proof shows: the run, down to the public inputs
  Programs/        running concrete programs, and some examples
  Axioms.lean      the trust base of the final theorem, checked at build time
PilLean/           the framework
  IR/              expressions, bus terms and AIRs, as data
  Semantics/       interactions and bus balance, evaluating an AIR, what the verifier accepts
  Security/        channels, soundness of one AIR, soundness of a system
  Arguments/       Chain, Links, Memory, Clock, Relay: proof arguments on lists
  Std/             the PIL std library: lookups, permutations, direct updates, range checks,
                   range tables
  Utils/           arithmetic in ZMod p and on bytes, flat maps of lists
  Axioms.lean      the trust base of the framework's theorems, checked at build time
Examples/          small examples of the framework, one feature each
docs/
  site/            the website, see its README
  presentation/    slides (Typst), see its README
```

## Pass 1: The Spec

Steps 1 and 2 are the part of PIL Lean you have to trust, step 3 is the framework's method, and the
rest are ZisK.

**1. AIRs as data.** Read [`PilLean/IR/Expr.lean`](../PilLean/IR/Expr.lean) and
[`PilLean/IR/Air.lean`](../PilLean/IR/Air.lean).

- `Expr` is the constraint language. Its constants are integers, so an AIR does not depend on a
  field, and a column is read at a row offset: `witness c 1` is column `c` on the next row.
- `BusTerm` is the content of an interaction: a bus, a multiplicity and a message,
  added on every row or once per instance.
- `Air` is a table: its witness, fixed and cached columns, its air values, its constraints and its
  bus terms. A cached column is filled in by the prover but committed apart, once per program; the verifier holds the commitment, and every instance must open it.

To see how a PIL `airtemplate` becomes an AIR, read [`Examples/IsZero.lean`](../Examples/IsZero.lean) and [`Examples/Counter.lean`](../Examples/Counter.lean).

**2. What the verifier checks.** Read [`PilLean/Semantics/Air.lean`](../PilLean/Semantics/Air.lean),
[`PilLean/Semantics/Interaction.lean`](../PilLean/Semantics/Interaction.lean) and
[`PilLean/Semantics/System.lean`](../PilLean/Semantics/System.lean).

- `Instance` is one filled-in AIR.
- `Expr.eval` evaluates an expression on a row, in any ring.
- `Air.ConstraintsHold`: every constraint is zero on every row.
- `Air.interactions` lists what an instance puts on the buses: every row term on every row, then
  every instance term once.
- `BalancedInteractions`: on a bus, the multiplicities of each message add up to zero.
  would balance with no push.
- `System`, `System.Witness` and `System.Accepts`: a system is a list of AIRs and global terms; a
  witness has any number of instances of each AIR; the verifier accepts, when all constraints hold and every bus balances.

Steps 1 and 2 are the whole model of PIL and its verifier. The rest of `PilLean` is a method for
proving things about it.

**3. Meanings, and how they compose.** Read
[`PilLean/Security/Channel.lean`](../PilLean/Security/Channel.lean),
[`PilLean/Security/Air.lean`](../PilLean/Security/Air.lean) and [`PilLean/Security/System.lean`](../PilLean/Security/System.lean).

- `Channel` gives a bus a meaning: a predicate on its messages. Through `Channel.toRaw`, a push
  must establish it and a pull may assume it. A `Channel.counted` bus has no predicate: its
  meaning comes from counting.
- `Rank` and `Air.Soundness`: soundness of one AIR for a rank on messages. On any instance whose
  constraints hold, each push meets its requirement from the guarantees of lower rank, and all the
  guarantees give its spec.
- `FormalAir` is an AIR with its spec, its soundness proof for every rank that meets what it needs,
  and the ledger of each counted bus it uses.
- `FormalSystem`: AIRs on one channel assignment and one rank, with the proof that the rank meets
  what every AIR needs. The order of the AIRs does not matter.
- `System.Soundness`, and the two theorems that conclude it: `FormalSystem.soundness` and
  `FormalSystem.matched`.

Then read the examples. [`Examples/Doubling.lean`](../Examples/Doubling.lean) is the smallest system:
one AIR proves facts on a bus, another assumes them, and the system puts the two proofs together.
[`Examples/Liar.lean`](../Examples/Liar.lean)
shows why ranks are needed: without them, local soundness and balance prove nothing.
[`Examples/SharedBus.lean`](../Examples/SharedBus.lean) relies on some messages of a bus and proves
others, ranked apart.
[`Examples/Permutation.lean`](../Examples/Permutation.lean) is a counted bus: its meaning comes from
counting, and the ledgers give that one column is a permutation of another.
[`Examples/Segments.lean`](../Examples/Segments.lean) chains the segments of a run by counting on a
continuation bus, as ZisK's Main and Mem do.
[`Examples/FibonacciSq/`](../Examples/FibonacciSq) is a complete small system, from its AIRs to what
an accepted proof shows.

Two more examples isolate what most ZisK AIRs rely on.
[`Examples/Limbs.lean`](../Examples/Limbs.lean) turns equations in the field into equations on numbers,
by range-checking 16-bit limbs, and shows the false push an unchecked result allows.
[`Examples/Selector.lean`](../Examples/Selector.lean) shows why every selector must be boolean: an
`assumes` with selector `-1` is a push that nothing justifies.

**4. The machine.** What “the program ran” means: a small interpreter, which plays the role of
ZisK's ISA specification.

- [`MemoryMap.lean`](../Zisk/ISA/MemoryMap.lean): the regions of memory: the input data's, the
  ROM's and the RAM.
- [`Program.lean`](../Zisk/ISA/Program.lean): an instruction (`Instr`), when it is valid
  (`Instr.Valid`), a program's data (`DataRow`), a program (`Program`, `Program.Valid`) and the
  instruction at an address (`Program.at`).
- [`Machine.lean`](../Zisk/ISA/Machine.lean): the state (`State`), memory, the memory the run starts
  with (`bootMem`), one step (`State.step`), and the outputs.
- [`Opcodes.lean`](../Zisk/ISA/Opcodes.lean) and [`Operations.lean`](../Zisk/ISA/Operations.lean): the
  op codes, and what each operation computes and says about the public outputs.

Not in the statement yet, but meant for it: [`Zisk/RiscV/`](../Zisk/RiscV) decodes a RISC-V word
(`decode`) and gives the ZisK instructions ZisK's transpiler emits for it (`translate`), each of
them valid (`translate_valid`), and the ZisK program it builds of the bytes of an ELF file
(`elf2rom`).
Its [README](../Zisk/RiscV/README.md) explains the end-to-end theorem it is for, and where ZisK and
RISC-V differ.

**5. The statement.** Read `ziskSystem` in [`Zisk/System.lean`](../Zisk/System.lean). The statement uses
only its `.system`: the list of AIRs, built from the program, and the global terms. At this point
you have read every trusted definition except the AIRs themselves.

**6. The AIRs.** Each AIR is a transcription of ZisK's PIL, and checking it is a comparison. For
each one, put side by side its PIL, its Lean value, and the “Differences from ZisK” section of its
docstring. Smallest first:

| AIR | Lean | PIL |
|---|---|---|
| Range tables | `rangeTableAir`, `dualRangeAir` | quoted in [`PilLean/Std/RangeTable.lean`](../PilLean/Std/RangeTable.lean), [`Zisk/Airs/DualRange.lean`](../Zisk/Airs/DualRange.lean) |
| ROM | `romAir` | quoted in [`Zisk/Airs/Rom.lean`](../Zisk/Airs/Rom.lean) |
| BinaryAdd | `binaryAddAir` | [`binary_add.pil`](../Zisk/Airs/Binary/pil/binary_add.pil) |
| Binary | `binaryAir`, `binaryTableAir` | [`binary.pil`](../Zisk/Airs/Binary/pil/binary.pil), [`binary_table.pil`](../Zisk/Airs/Binary/pil/binary_table.pil) |
| BinaryExtension | `binaryExtensionAir`, `binaryExtensionTableAir` | [`binary_extension.pil`](../Zisk/Airs/Binary/pil/binary_extension.pil), [`binary_extension_table.pil`](../Zisk/Airs/Binary/pil/binary_extension_table.pil) |
| Arith | `arithAir`, `arithTableAir`, `arithRangeTableAir` | [`Arith/pil/`](../Zisk/Airs/Arith/pil) |
| Main | `mainAir` | quoted in [`Zisk/Airs/Main.lean`](../Zisk/Airs/Main.lean) |
| Mem | `memAir` | [`mem.pil`](../Zisk/Airs/Mem/pil/mem.pil) |
| InputData | `inputDataAir` | [`input_data.pil`](../Zisk/Airs/Mem/pil/input_data.pil) |
| RomData | `romDataAir` | [`rom_data.pil`](../Zisk/Airs/Mem/pil/rom_data.pil) |
| MemAlignByte | `memAlignByteAir` | [`mem_align_byte.pil`](../Zisk/Airs/Mem/pil/mem_align_byte.pil) |
| MemAlign | `memAlignAir`, `memAlignRomAir` | [`mem_align.pil`](../Zisk/Airs/Mem/pil/mem_align.pil), [`mem_align_rom.pil`](../Zisk/Airs/Mem/pil/mem_align_rom.pil) |

The tables' fixed columns are Lean functions written from ZisK's generators, so they are part of
the comparison too (`binaryTable`, `extOut`, `arithTableRows`).

**7. The intermediate specs.** These are not trusted: a wrong one would make a proof fail, not the
theorem lie. But they are the skeleton of the proof, and reading them first makes the proofs
readable.

- The operation bus: `operation`, `OpSpec` and `supportedOps`. A message promises the result of a
  supported operation on 32-bit limbs.
- Main: `MainSpec`, with `Main.RowReads` and `Main.LoadsFrom`. Every row is one step of the
  machine, from any memory and registers its loads agree with.
- Registers: `Link`, `LinkChain` and the statement of `chain_of_links` in
  [`PilLean/Arguments/Links.lean`](../PilLean/Arguments/Links.lean), and `RegsRow` in
  [`Zisk/Registers.lean`](../Zisk/Registers.lean).
- Memory, as lists: `MemAccess` and `LogFrom` in
  [`PilLean/Arguments/Memory.lean`](../PilLean/Arguments/Memory.lean), and the memories' own bounds
  (`MemBounds`, `InputBounds`).
- Segments: the statement of `chain_of_counts` in
  [`PilLean/Arguments/Chain.lean`](../PilLean/Arguments/Chain.lean).
- Relays: `MemOp`, `Tree` and the statement of `resolve` in
  [`PilLean/Arguments/Relay.lean`](../PilLean/Arguments/Relay.lean).
- The run: `Rows` and `RowStarts` in [`Zisk/Correct.lean`](../Zisk/Correct.lean).

## Pass 2: The Proofs

In the order in which they build on each other. Most long proofs name their steps in `--`
comments; read those first, then the steps you doubt.

**1. The framework.**

- `RawChannel.guarantees_of_pushes`: on a balanced bus, a pull's guarantee holds once every push
  of its message meets its requirement. It rests on `exists_push_of_pull`: a pull has a push of
  the same message.
- `FormalSystem.soundness`, by strong induction on the rank: if every interaction of rank below
  `n` gets its guarantee, every push of rank `n` meets its requirement, by its AIR's soundness, so
  by balance every interaction of rank `n` gets its guarantee too. Then all guarantees hold, and so
  every spec.
- `FormalSystem.matched`: on a counted bus, balance is counting (`pushesOn_perm_pullsOn`), and each
  AIR's ledger says what it pushes and pulls there.
- `fibonacciSq_correct` uses the framework end to end on something small.

**2. One AIR.** `binaryAddAir_soundness` is the template: `Air.soundness_of_rows` reduces
soundness to one row, and the row is arithmetic on two limbs and a carry. `romAir_soundness` is
the same for a table. `mainAir_step` is the largest proof of this kind: every row of Main is one
step of the machine.

**3. Arguments on lists.** No field and no AIR: lists and natural numbers.

- `chain_of_counts`: counting on a continuation bus makes segments one chain.
- `chain_of_links` and `keyed_chains`: counting on the memory bus makes each register's accesses
  one chain.
- `reads_of_log` and `loads_of_log`: the offline memory check.
- `steps_distinct`: steps do not wrap around the field.
- `resolve` and `closed_no_store`: relays resolve to what the roots hold.

**4. The system.**

- `ziskRank` and the `ranked` field of `ziskSystem`: the rank, and what each AIR needs of it.
- `ziskSystem_segments`, `ziskSystem_memLog`, `ziskSystem_inputs` and `ziskSystem_romData`: the
  arguments on lists, applied to Main's, Mem's, InputData's and RomData's segments.
- `ziskSystem_resolve`, `load_tree` and `store_tree`: every access of Main resolves through
  MemAlign and MemAlignByte to words the memories hold.
- `ziskSystem_regs`: every read of a register returns the last value written to it.

**5. The run.** `run_of_rows` is an induction on the rows: if row `t` starts from the run's state
after `t` steps and its loads read the run's memory, row `t + 1` does too. `ziskSystem_run`
assembles everything above.

**6. The arithmetic.** `arithAir_row`,
[`BinaryExtensionOps.lean`](../Zisk/Airs/Binary/BinaryExtensionOps.lean) and
[`BinaryRun.lean`](../Zisk/Airs/Binary/BinaryRun.lean) show that chunk and byte equations compute
the operations of `opResult`. They are long case analyses, and their module docstrings and
statements say more than their proofs. Leave them for last.
