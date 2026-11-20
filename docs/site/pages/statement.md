# The statement, unfolded

Lean checks the proof, but nothing checks that the statement says what we mean. This page goes through [[Zisk.ziskSystem_run]] clause by clause, and lists every definition you have to read, and agree with, to believe it. It also says what you can safely skip.

## The theorem, clause by clause

{{decl Zisk.ziskSystem_run}}

| Clause | What it says |
|---|---|
| `[Fact p.Prime] [Fact (2 ^ 36 < p)]` | The field is `ZMod p` for a prime `p > 2³⁶`. The AIRs' own proofs need `2³⁶`, so the system is only built for such fields: [[Zisk.ziskSystem]] takes the fact as an instance, which is why the statement has it although `M * 2 ^ 39 + 2 ^ 40 < p` implies it. |
| `prog.Valid p` | [[Zisk.Program.Valid]]: the instructions sit at distinct addresses, even modulo `p`, and each one is [[Zisk.Instr.Valid]]: a modelled operation, 64-bit immediates, 32-bit offsets, 1/2/4/8-byte indirect accesses. |
| `M * 2 ^ 39 + 2 ^ 40 < p` | Room in the field. Mem's steps climb at most `2³⁸` per row and segments end below `2³⁸`; with this bound they cannot wrap around `p`. Goldilocks (`p ≈ 2⁶⁴`) meets it for `M ≤ 2²⁴`. |
| `0 < N`, `N ≤ MAX_STEPS`, `0 < M` | Row counts of Main and Mem instances. |
| `w`, `accepts` | A witness for the system built from `prog`, which the verifier accepts with public inputs `publics`. |
| `∃ n ≤ MAX_STEPS, …pc = END_PC_ADDR ∧ …c = 0` | After `n` steps from [[Zisk.State.boot]], the run is at `END_PC_ADDR` with result `0`. `n` is the total number of Main rows. |
| `OutputsAgree prog publics n` | [[Zisk.OutputsAgree]]: every `PUBOUT` among those `n` steps writes, to an index below 32, the public output the public inputs hold there. |
| `∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n, WritesOutput …` | [[Zisk.WritesOutput]]: every public output is written by some step. Together with the previous clause, the public outputs are exactly what the run writes. |

A program that does not reach `END_PC_ADDR` within `MAX_STEPS` steps has no accepted proof at all: the conclusion would be false for it.

## The machine: what "the run" means

The run is defined by a small interpreter written for this proof. A state is a program counter, the last result `c`, and a byte-addressed memory ([[Zisk.State]]). A step reads the instruction at `pc` from the program, computes its operands, its result and its flag, stores the result if the instruction says so, and moves `pc` ([[Zisk.State.step]]).

{{decl Zisk.State.step source}}

- **Operands** ([[Zisk.Instr.srcA]], [[Zisk.Instr.srcB]]): an immediate of the instruction, the 8 bytes at an address ([[Zisk.load8]]), the previous result `c`, or, for `b`, `indWidth` bytes loaded from `a + offset` ([[Zisk.loadN]]).
- **Result** ([[Zisk.Instr.result]]): for an external operation, [[Zisk.opResult]]; Main's own operations are `FLAG` (result 0) and `COPYB` (result `b`).
- **Store** ([[Zisk.Instr.store]]): the result as 8 bytes at a fixed address ([[Zisk.store8]]), or its low `indWidth` bytes at `a + offset` ([[Zisk.storeN]]), little-endian.
- **Next pc** ([[Zisk.nextPc]]): the same three cases as Main's PIL: a computed jump, a taken branch, or the next instruction.

[[Zisk.opResult]] and [[Zisk.opFlag]] are the semantics of the operations. They were written to match ZisK's emulator, operation by operation, and are the closest thing this proof has to an ISA specification. Their parts per AIR are [[Zisk.aluResult]], [[Zisk.wResult]], [[Zisk.extResult]], [[Zisk.mulResult]] and [[Zisk.divResult]].

{{decl Zisk.opResult source}}

## The verifier: what "accepts" means

A system is a list of AIRs and some global bus terms ([[PilLean.System]]). A witness gives each AIR any number of instances ([[PilLean.System.Witness]]), and the verifier accepts it when three things hold:

{{decl PilLean.System.Accepts source}}

- Every instance satisfies its AIR's polynomial constraints on every row, with rows wrapping around ([[PilLean.System.Witness.ConstraintsHold]], [[PilLean.Air.ConstraintsHold]], [[PilLean.Expr.eval]]).
- Every bus balances: for each message, the multiplicities of all interactions sum to zero, and each bus carries fewer interactions than `p` ([[PilLean.System.Witness.Balanced]], [[PilLean.BalancedInteractions]]). The interactions are every instance's bus terms evaluated on every row, plus the global terms evaluated on the public inputs.
- Every instance sees the same public inputs.

This is the verifier as an algebraic object. In ZisK, balance is what the LogUp argument establishes and the PIOP, the commitments and Fiat–Shamir make it hold with high probability. None of those is modelled. The bound on the number of interactions is part of what we assume LogUp gives, since ZisK's traces are far shorter than `p`.

## The AIRs, as data

[[Zisk.ziskSystem]] builds the system from `prog`. The statement uses only its `.system` field ([[PilLean.FormalSystem.system]]), which is the list of AIRs and the global terms: the proofs packed alongside them do not enter the statement.

{{decl PilLean.FormalSystem.system source}}

These are the AIRs, in the order of the system. Each one should match the PIL it was copied from; the copies of ZisK's PIL kept in the repository are listed beside them.

| # | AIR | PIL |
|---|---|---|
| 1–5 | [[PilLean.Std.rangeTableAir]], five times: `[0, 2¹⁶)`, `[0, 2²²)`, Main's segment numbers, `[0, 2²⁴)`, `[0, 2⁸)` | ZisK's std `range_check` |
| 6 | [[Zisk.dualRangeAir]]: pairs of bytes | quoted in its docstring |
| 7 | [[Zisk.binaryTableAir]] | `Zisk/Airs/Binary/pil/binary_table.pil` |
| 8 | [[Zisk.binaryExtensionTableAir]] | `Zisk/Airs/Binary/pil/binary_extension_table.pil` |
| 9 | [[Zisk.arithTableAir]] | `Zisk/Airs/Arith/pil/arith_table.pil` |
| 10 | [[Zisk.arithRangeTableAir]] | `Zisk/Airs/Arith/pil/arith_range_table.pil` |
| 11 | [[Zisk.romAir]]: the program | quoted in its module docstring |
| 12 | [[Zisk.binaryAddAir]] | `Zisk/Airs/Binary/pil/binary_add.pil` |
| 13 | [[Zisk.binaryAir]] | `Zisk/Airs/Binary/pil/binary.pil` |
| 14 | [[Zisk.binaryExtensionAir]] | `Zisk/Airs/Binary/pil/binary_extension.pil` |
| 15 | [[Zisk.arithAir]] | `Zisk/Airs/Arith/pil/arith.pil` |
| 16 | [[Zisk.memAir]] | `Zisk/Airs/Mem/pil/mem.pil` |
| 17 | [[Zisk.mainAir]] | quoted in its module docstring |
| 18 | [[Zisk.memAlignByteAir]] | `Zisk/Airs/Mem/pil/mem_align_byte.pil` |
| 19 | [[Zisk.memAlignRomAir]] | `Zisk/Airs/Mem/pil/mem_align_rom.pil` |
| 20 | [[Zisk.memAlignAir]] | `Zisk/Airs/Mem/pil/mem_align.pil` |

The global terms are [[Zisk.Main.initialState]] and [[Zisk.Main.finalState]] on Main's continuation bus (the run starts at `BOOT_ADDR` with `c = 0`, and ends at `END_PC_ADDR` with `c = 0`), [[Zisk.Mem.memoryStart]] on Mem's continuation bus (the log starts empty), and one [[Zisk.publicOutputTerm]] per public output on the operation bus.

The tables are the part most likely to hide a transcription error, since their fixed columns are written as Lean functions rather than copied: [[Zisk.binaryTable]] transcribes ZisK's table generator operation by operation, and [[Zisk.arithTableRows]] lists the rows of the arithmetic table, which were checked against ZisK's generator outside Lean.

## What you do not need to read

Most of the code is proof, and a mistake there makes the build fail rather than the theorem lie. In particular:

- **Every theorem.** Lean checks them all.
- **Channels and specs.** A channel ([[PilLean.Channel]]) gives a bus a meaning, such as [[Zisk.operation]] for the operation bus. Channels, AIR specs such as [[Zisk.MainSpec]], ledgers and the order of the system are tools of the proof. They appear in [[Zisk.ziskSystem]] but not in `.system`, so they do not enter the statement. A wrong channel makes some soundness proof impossible; it cannot make a false statement provable.
- **The arguments.** `PilLean/Arguments` proves facts about lists, such as the offline memory check; they are theorems like any other.

## The reading list

The lists below are computed from the code: starting from the statement, they follow every definition used, without entering theorems, channels or arguments. Fields and constructors are counted with their structure.

### The machine and the verifier

What "the run", "valid program" and "accepts" unfold to.

{{trust Zisk.State.step Zisk.State.boot Zisk.Program.Valid Zisk.OutputsAgree Zisk.WritesOutput Zisk.publicOutput Zisk.END_PC_ADDR Zisk.MAX_STEPS Zisk.NUM_PUBLIC_OUTPUTS PilLean.System.Accepts}}

### The AIRs and the global terms

What the system is, once `.system` is unfolded. Most of it is in the AIR files themselves: column definitions, constraints, bus terms and the generators of the tables' fixed columns.

{{trust PilLean.Std.rangeTableAir Zisk.dualRangeAir Zisk.binaryTableAir Zisk.binaryExtensionTableAir Zisk.arithTableAir Zisk.arithRangeTableAir Zisk.romAir Zisk.binaryAddAir Zisk.binaryAir Zisk.binaryExtensionAir Zisk.arithAir Zisk.memAir Zisk.mainAir Zisk.memAlignByteAir Zisk.memAlignRomAir Zisk.memAlignAir Zisk.Main.initialState Zisk.Main.finalState Zisk.Mem.memoryStart Zisk.publicOutputTerm}}

## Check yourself

<details class="qa"><summary>Why don't you need to read the channels, such as the meaning of the operation bus?</summary>

They are not part of the statement. `ziskSystem_run` uses only `(ziskSystem …).system`, the AIRs and global terms; the channels sit in the `FormalSystem` beside them. A wrong channel can only make some soundness proof fail to go through. It can never make a false conclusion provable.

</details>

<details class="qa"><summary>Suppose `opResult` gets an operation wrong. Does the proof still go through?</summary>

Only if the circuit gets it wrong in the same way. `opResult` is also the meaning of the operation bus, which Binary, Arith and the others must establish from their constraints. If it disagreed with what the circuit computes, their soundness proofs would fail. So what you have to check by hand is narrower than it looks: `opResult` describes what the circuits compute, and you only need to confirm that this is what ZisK's emulator computes.

</details>

<details class="qa"><summary>Why does the theorem need `M · 2³⁹ + 2⁴⁰ < p`?</summary>

So that Mem's steps cannot wrap around the field. Each row raises a step by less than `2³⁸`, and each segment ends below `2³⁸`. With this bound no address of the log can come back to a step it already used ([[PilLean.steps_distinct]]).

</details>

