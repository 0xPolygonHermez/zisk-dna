# Formal Verification of ZisK

> [!CAUTION]
> This is work in progress, and it has not been audited. The model covers a simplified ZisK, so
> the proofs say nothing yet about the security of ZisK as it runs today: see [Status](#status)
> for what is left out. Definitions and statements may still change.

A machine-checked proof, in Lean 4, that ZisK's constraint system is sound: if the verifier
accepts a proof for a program, the program really ran to its end. The model covers a simplified ZisK: the full structure of its argument, on a reduced
set of AIRs.

The proof is built on **PIL Lean**, a framework for proving AIRs written in
[PIL](https://github.com/0xPolygonHermez/pil2-compiler) sound, which lives in this repository too
(`PilLean/`).

## The Result

Everything builds up to one theorem, in [`Zisk/Correct.lean`](Zisk/Correct.lean):

```lean
theorem ziskSystem_run (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (prog : Program) (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧ ∃ free : ℕ → ℕ × ℕ, ∃ n ≤ MAX_STEPS,
      (State.run (p := p) prog input free n).pc = (END_PC_ADDR : ZMod p) ∧
      (State.run (p := p) prog input free n).c = 0 ∧
      NoHalt (p := p) prog input free n ∧ OutputsAgree prog publics input free n ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n,
        WritesOutput (p := p) prog input free k i (publicOutput publics i)
```

If the verifier holding the commitment of a valid program accepts the ZisK system, with Main
instances of `N` rows and Mem, InputData and RomData instances of `M` rows, then there are an
input and free values such that the program, run from its boot address on them and its data,
stops at `END_PC_ADDR` within `MAX_STEPS` steps, without halting on an error, and the public
outputs are exactly what it writes on the way. The input and the free values, the results of
`fcall`s, are the prover's, and the verifier never sees them. That holds however many segments the prover splits the run
into. The system is the same for every program (`ziskSystem_system`): the program reaches the
verifier only through the commitment of its ROM, made once per program in preprocessing. The field only needs room
for the row counts: Goldilocks meets `M · 2³⁹ + 2⁴⁰ < p` for `M ≤ 2²⁴`.

## The Framework

The verifier of a proof system only checks polynomial identities and bus balance. PIL Lean states
what an AIR is *meant* to establish, and proves that every witness the verifier accepts
establishes it.

1. **An AIR is data** (`IR/`): witness, fixed and cached columns, air values, polynomial
   constraints with row offsets, and bus terms (`proves` / `assumes`, once per row or once per
   instance). The IR does not depend on a field.
2. **Semantics** (`Semantics/`): an instance is a trace plus air values. Evaluated on a row, a bus
   term becomes an *interaction* `(bus, multiplicity, message)`. The verifier accepts a witness
   when every instance satisfies its constraints and every bus balances: every message has total
   multiplicity zero, with fewer interactions than the characteristic.
3. **Channels** (`Security/Channel.lean`): a proof gives each bus a meaning, a predicate on its
   messages. A pull (multiplicity exactly `-1`) is *guaranteed* the predicate; any other non-zero
   interaction is *required* to establish it. Balance then turns requirements into guarantees.
4. **Soundness of one AIR** (`Security/Air.lean`): every message has a *rank*, and on every
   instance whose constraints hold, each push meets its requirement from the guarantees of the
   AIR's interactions of lower rank; all its guarantees give its spec. The proof of an AIR never
   mentions other AIRs, only channels and what it needs of the rank.
5. **Soundness of a system** (`Security/System.lean`): local soundness and balance are not enough,
   since an AIR that pulls and pushes the same message is locally sound for any predicate. Ranks
   rule that out: a system whose rank meets what each of its AIRs needs is sound, by induction on
   the rank (`FormalSystem.soundness`). Some buses carry no predicate and are *counted* instead: each AIR
   declares what its instances push and pull there (its *ledger*), and soundness adds that, on
   every counted bus, the messages pushed are the messages pulled, up to order.
6. **Arguments on lists** (`Arguments/`): what counting on a balanced bus gives, with no AIR and
   no field: segments that form one chain, the offline memory check, a step clock that does not
   wrap around, and relays that resolve to what the roots hold.

## Layout

Three Lean libraries, built together by `lake build`:

```
Zisk/            ZisK, the goal
  ISA/           the machine the proof is about
  Buses.lean     the bus IDs
  OperationBus.lean  writing on the operation bus, and what its messages mean
  Airs/          the AIRs, one file each, with their PIL in pil/ folders
  System.lean    the system and its soundness
  Segments.lean  the Main, Mem, InputData and RomData segments form chains
  MemoryBus.lean Main's memory accesses resolve to words the memories hold
  Registers.lean Main's registers, on the memory bus, hold the last value written to them
  Correct.lean   what an accepted proof shows: the run, down to the public inputs
  Programs/      running concrete programs, and some examples
  Axioms.lean    the trust base of the final theorem, checked at build time
PilLean/         the framework
  IR/            expressions, bus terms and AIRs, as data
  Semantics/     interactions and bus balance, evaluating an AIR, what the verifier accepts
  Security/      channels, soundness of one AIR, soundness of a system
  Arguments/     Chain, Links, Memory, Clock, Relay: proof arguments on lists
  Std/           the PIL std library: lookups, permutations, direct updates, range checks,
                 range tables
  Utils/         arithmetic in ZMod p and on bytes, flat maps of lists
  Axioms.lean    the trust base of the framework's theorems, checked at build time
Examples/        small examples of the framework, one feature each
docs/
  site/          the website, see its README
  presentation/  slides (Typst), see its README
```

## Building

Install Lean with [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`. Then:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build also checks the trust base: [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and
[`PilLean/Axioms.lean`](PilLean/Axioms.lean) fail it if `ziskSystem_run`, the example programs or
the framework's main theorems depend on anything but Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), a `sorry` included.

## The Website

[`docs/site`](docs/site) is a website that explains the proof: each page pairs plain prose with
the Lean statements it is about, and every declaration is one click away, with its docstring, its
statement, its proof and what it relies on. Its Explorer lists every module, with or without
proofs. After `lake build`:

```sh
lake env lean --run docs/site/Extract.lean docs/site/data/decls.json
python3 docs/site/serve.py     # then open http://localhost:8000
```

## Reading the Code

This is a route through the code for anyone who wants to understand all of it. It has two passes. The first reads only the
*spec*: every definition, and the statement of every theorem, with no proofs. That is enough to
know what is claimed, and what each part of the proof contributes. The second pass reads the
proofs, from the framework's, which are short and general, to ZisK's.

> [!TIP]
> For the first pass, the [website](#the-website)'s Explorer shows any module with its proofs
> hidden: the module's own explanation, then each declaration with its docstring and its code,
> each theorem stopping at its statement. Click a name to see its proof and what it uses.
>
> For the second pass, open the file in an editor with the Lean extension: with the cursor inside a proof,
> the infoview shows the goal and the hypotheses at that point, which the text leaves out.

### Pass 1: The Spec

Steps 1 and 2 are the part of PIL Lean you have to trust, step 3 is the framework's method, and the
rest are ZisK.

**1. AIRs as data.** Read [`PilLean/IR/Expr.lean`](PilLean/IR/Expr.lean) and
[`PilLean/IR/Air.lean`](PilLean/IR/Air.lean).

- `Expr` is the constraint language. Its constants are integers, so an AIR does not depend on a
  field, and a column is read at a row offset: `witness c 1` is column `c` on the next row.
- `BusTerm` is the content of an interaction: a bus, a multiplicity and a message,
  added on every row or once per instance.
- `Air` is a table: its witness, fixed and cached columns, its air values, its constraints and its
  bus terms. A cached column is filled in by the prover but committed apart, once per program; the verifier holds the commitment, and every instance must open it.

To see how a PIL `airtemplate` becomes an AIR, read [`Examples/IsZero.lean`](Examples/IsZero.lean) and [`Examples/Counter.lean`](Examples/Counter.lean).

**2. What the verifier checks.** Read [`PilLean/Semantics/Air.lean`](PilLean/Semantics/Air.lean),
[`PilLean/Semantics/Interaction.lean`](PilLean/Semantics/Interaction.lean) and
[`PilLean/Semantics/System.lean`](PilLean/Semantics/System.lean).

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
[`PilLean/Security/Channel.lean`](PilLean/Security/Channel.lean),
[`PilLean/Security/Air.lean`](PilLean/Security/Air.lean) and [`PilLean/Security/System.lean`](PilLean/Security/System.lean).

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

Then read the examples. [`Examples/Doubling.lean`](Examples/Doubling.lean) is the smallest system:
one AIR proves facts on a bus, another assumes them, and the system puts the two proofs together.
[`Examples/Liar.lean`](Examples/Liar.lean)
shows why ranks are needed: without them, local soundness and balance prove nothing.
[`Examples/SharedBus.lean`](Examples/SharedBus.lean) relies on some messages of a bus and proves
others, ranked apart.
[`Examples/Permutation.lean`](Examples/Permutation.lean) is a counted bus: its meaning comes from
counting, and the ledgers give that one column is a permutation of another.
[`Examples/Segments.lean`](Examples/Segments.lean) chains the segments of a run by counting on a
continuation bus, as ZisK's Main and Mem do.
[`Examples/FibonacciSq/`](Examples/FibonacciSq) is a complete small system, from its AIRs to what
an accepted proof shows.

Two more examples isolate what most ZisK AIRs rely on.
[`Examples/Limbs.lean`](Examples/Limbs.lean) turns equations in the field into equations on numbers,
by range-checking 16-bit limbs, and shows the false push an unchecked result allows.
[`Examples/Selector.lean`](Examples/Selector.lean) shows why every selector must be boolean: an
`assumes` with selector `-1` is a push that nothing justifies.

**4. The machine.** What “the program ran” means: a small interpreter, which plays the role of
ZisK's ISA specification.

- [`MemoryMap.lean`](Zisk/ISA/MemoryMap.lean): the regions of memory: the input data's, the
  ROM's and the RAM.
- [`Program.lean`](Zisk/ISA/Program.lean): an instruction (`Instr`), when it is valid
  (`Instr.Valid`), a program's data (`DataRow`), a program (`Program`, `Program.Valid`) and the
  instruction at an address (`Program.at`).
- [`Machine.lean`](Zisk/ISA/Machine.lean): the state (`State`), memory, the memory the run starts
  with (`bootMem`), one step (`State.step`), and the outputs.
- [`Opcodes.lean`](Zisk/ISA/Opcodes.lean) and [`Operations.lean`](Zisk/ISA/Operations.lean): the
  op codes, and what each operation computes and says about the public outputs.

**5. The statement.** Read `ziskSystem` in [`Zisk/System.lean`](Zisk/System.lean). The statement uses
only its `.system`: the list of AIRs, built from the program, and the global terms. At this point
you have read every trusted definition except the AIRs themselves.

**6. The AIRs.** Each AIR is a transcription of ZisK's PIL, and checking it is a comparison. For
each one, put side by side its PIL, its Lean value, and the “Differences from ZisK” section of its
docstring. Smallest first:

| AIR | Lean | PIL |
|---|---|---|
| Range tables | `rangeTableAir`, `dualRangeAir` | quoted in [`PilLean/Std/RangeTable.lean`](PilLean/Std/RangeTable.lean), [`Zisk/Airs/DualRange.lean`](Zisk/Airs/DualRange.lean) |
| ROM | `romAir` | quoted in [`Zisk/Airs/Rom.lean`](Zisk/Airs/Rom.lean) |
| BinaryAdd | `binaryAddAir` | [`binary_add.pil`](Zisk/Airs/Binary/pil/binary_add.pil) |
| Binary | `binaryAir`, `binaryTableAir` | [`binary.pil`](Zisk/Airs/Binary/pil/binary.pil), [`binary_table.pil`](Zisk/Airs/Binary/pil/binary_table.pil) |
| BinaryExtension | `binaryExtensionAir`, `binaryExtensionTableAir` | [`binary_extension.pil`](Zisk/Airs/Binary/pil/binary_extension.pil), [`binary_extension_table.pil`](Zisk/Airs/Binary/pil/binary_extension_table.pil) |
| Arith | `arithAir`, `arithTableAir`, `arithRangeTableAir` | [`Arith/pil/`](Zisk/Airs/Arith/pil) |
| Main | `mainAir` | quoted in [`Zisk/Airs/Main.lean`](Zisk/Airs/Main.lean) |
| Mem | `memAir` | [`mem.pil`](Zisk/Airs/Mem/pil/mem.pil) |
| InputData | `inputDataAir` | [`input_data.pil`](Zisk/Airs/Mem/pil/input_data.pil) |
| RomData | `romDataAir` | [`rom_data.pil`](Zisk/Airs/Mem/pil/rom_data.pil) |
| MemAlignByte | `memAlignByteAir` | [`mem_align_byte.pil`](Zisk/Airs/Mem/pil/mem_align_byte.pil) |
| MemAlign | `memAlignAir`, `memAlignRomAir` | [`mem_align.pil`](Zisk/Airs/Mem/pil/mem_align.pil), [`mem_align_rom.pil`](Zisk/Airs/Mem/pil/mem_align_rom.pil) |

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
  [`PilLean/Arguments/Links.lean`](PilLean/Arguments/Links.lean), and `RegsRow` in
  [`Zisk/Registers.lean`](Zisk/Registers.lean).
- Memory, as lists: `MemAccess` and `LogFrom` in
  [`PilLean/Arguments/Memory.lean`](PilLean/Arguments/Memory.lean), and the memories' own bounds
  (`MemBounds`, `InputBounds`).
- Segments: the statement of `chain_of_counts` in
  [`PilLean/Arguments/Chain.lean`](PilLean/Arguments/Chain.lean).
- Relays: `MemOp`, `Tree` and the statement of `resolve` in
  [`PilLean/Arguments/Relay.lean`](PilLean/Arguments/Relay.lean).
- The run: `Rows` and `RowStarts` in [`Zisk/Correct.lean`](Zisk/Correct.lean).

### Pass 2: The Proofs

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
[`BinaryExtensionOps.lean`](Zisk/Airs/Binary/BinaryExtensionOps.lean) and
[`BinaryRun.lean`](Zisk/Airs/Binary/BinaryRun.lean) show that chunk and byte equations compute
the operations of `opResult`. They are long case analyses, and their module docstrings and
statements say more than their proofs. Leave them for last.

## Auditing

Lean checks every proof. CI builds with warnings as errors, so there is no `sorry`, and
`ziskSystem_run` depends only on Lean's three standard axioms. An audit does not need to read a
single proof. What Lean cannot check is whether the statement says what we mean: whether the
definitions it is built from describe ZisK, its verifier and its machine. That is the spec, and it
is where an audit should spend its time.

> [!IMPORTANT]
> A mistake in a proof makes the build fail. A mistake in the spec makes the build pass, and the
> theorem prove something else than what we mean. Audit the spec.

### What to Audit

In order of importance. [Reading the Code](#reading-the-code) goes through the same definitions,
and the website's *The Statement, Unfolded* lists them clause by clause.

1. **The statement.** Read `ziskSystem_run` and ask whether its hypotheses are reasonable (the
   commitment of a valid program, a large enough field, row counts) and its conclusion is what we
   want (on some input, the run ends at `END_PC_ADDR`, and the public outputs are the ones it
   writes). Look out for vacuity:
   completeness is not proved, so nothing here shows that the system accepts an honest witness. If
   it accepted none, the theorem would hold and say nothing.
2. **The machine.** `State.step` and everything it uses, down to `opResult` and `opFlag`, define
   what “the program ran” means. They are an interpreter written for this proof, so compare them
   with ZisK's emulator, operation by operation.
3. **The AIRs.** Every AIR is copied by hand from ZisK's PIL: compare each one with its PIL, and
   each table's fixed columns with ZisK's generator. Each “Differences from ZisK” section of a
   docstring is a place where the theorem is about a variant of ZisK: decide whether the variant is
   acceptable. Check also what `ziskSystem` puts in `.system`: the list of AIRs, and the global
   terms that fix the start, the end, the memories' starts and the public outputs.
4. **The verifier.** `IR/` and `Semantics/` model PIL and what the verifier checks
   (`System.Accepts`). Two things are assumed rather than proved: that every bus balances, which
   LogUp and the PIOP establish in ZisK, and that each bus carries fewer than `p` interactions.
5. **Lean.** The kernel, Mathlib, and the axioms, which the build checks (see [Building](#building)).

### What You Can Skip

- **Every proof**, including those in `Arguments/` and `Utils/`.
- **The method.** Channels, specs such as `MainSpec` or `OpSpec`, the fields of `FormalAir`, the
  ledgers of counted buses and the rank of the system are tools of the proof. The statement uses
  only `ziskSystem`'s `.system`, so they cannot change what is claimed: a wrong one makes some proof
  impossible, not the theorem false.

## Status

- `lake build` succeeds with no `sorry`; CI runs it on every push, with warnings as errors. The
  main theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), which [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and
  [`PilLean/Axioms.lean`](PilLean/Axioms.lean) check as part of the build.
- Modelled: a simplified Main (one instruction per row), the program ROM, the
  operations of Binary, BinaryAdd, BinaryExtension and Arith with their tables, memory through
  Mem (the RAM), InputData (the inputs), RomData (the program's read-only data, which the ROM's
  data rows tie to the program, with its read-write data written into the RAM), MemAlign and
  MemAlignByte with their tables, and continuations for Main, Mem, InputData and RomData.
- Not modelled yet: Main's lanes, the proof values
  `enable_input_data` and `enable_rom_data`, and the precompiles. The AIRs are copied by hand from their PIL:
  there is no PIL front end. Bus balance is assumed, as LogUp would establish it, so the PIOP,
  the commitments and Fiat–Shamir are not modelled either.

## Credits

This work builds on [zisk-fv](https://github.com/eth-act/zisk-fv), which was its starting point.
zisk-fv is a Lean 4 verification of ZisK's zkVM circuit against the
[Sail RISC-V specification](https://github.com/riscv/sail-riscv), restricted to RV64IM: its
soundness theorem gives, for every accepted step of the ZisK circuit it models, the RISC-V step it
corresponds to. It has already found bugs in ZisK v0.17.0.
We thank its authors.

We also thank [Clean](https://github.com/Verified-zkEVM/clean) for inspiration and foundational
ideas.
