# From Rows to a Run

The last part of the proof, `Zisk/Correct.lean`, puts the pieces together. The Main segments, in order, are the rows of the run. Every load of a row returns the memory the run holds at that point, so by induction every row is one step of the run.

## The Rows of the Run

By [[Zisk.ziskSystem_segments]], the Main instances of an accepted proof can be listed in order, `I 0, …, I (m - 1)`, each meeting [[Zisk.MainSpec]], chained from `BOOT_ADDR` to `END_PC_ADDR` ([[Zisk.Rows]]). Row `t` of the run is row `t % N` of segment `t / N`. Main's segment numbers are range-checked, so `m · N ≤ MAX_STEPS`.

{{decl Zisk.Rows}}

[[Zisk.RowStarts]] says that row `t` starts from step `t` of the run: the same program counter and the same previous result, in 32-bit limbs. One row is one step ([[Zisk.rows_step]]): if the row's loads read the run's memory, the row moves to the next step's program counter and result, and its store is the step's store.

So everything comes down to the loads. Main's spec holds “from any memory its loads agree with”. The proof has to show that the memory a row's loads agree with is the run's memory at that step.

## Main's Accesses, by Steps

Main's row `t` loads `a` at step `4t + 1`, loads `b` at `4t + 2` and stores `c` at `4t + 3`, where `t` counts across segments ([[Zisk.Main.rowAccessesW]]). They are distinct across the whole run ([[Zisk.mainMsgs_nodup]]), because each sits at its own step and the run has at most `MAX_STEPS` rows.

Through MemAlign and MemAlignByte, each access becomes a tree of Mem's words ([[Zisk.ziskSystem_resolve]]):

- the loads of row `t` read Mem's words at their own steps, `4t + 1` and `4t + 2` ([[Zisk.load_shape]]);
- the store of row `t` reads words at `4t + 3` (and maybe `4t + 4`) and writes words at `4t + 4` or `4t + 5` ([[Zisk.store_shape]]).

That puts row `t`'s reads at steps `4t + 1` to `4t + 4` and its writes at `4t + 3` to `4t + 5`, the window [[PilLean.reads_of_rows]] asks for.

## What a Tree of Reads Returns

Two lemmas turn trees into memory, for a memory `mem` whose words Mem's reads return:

- [[Zisk.load_of_tree]]: a load's value, in 32-bit limbs, is the bytes of `mem` from its address, as many as its width.
- [[Zisk.store_of_tree]]: each word a store writes holds the word of `mem` with the store's bytes written in ([[Zisk.storeN]]), and a word it does not write is untouched.

{{decl Zisk.load_of_tree}}

## The Induction

[[Zisk.run_of_rows]] runs the induction on rows. Assume rows `0, …, r - 1` are steps of the run and their reads return the run's memory. Then:

1. Row `r - 1`'s store writes, through its tree, exactly the words of the run's memory after step `r - 1` ([[Zisk.store_of_tree]]).
2. So the log's words at the start of row `r` are the run's memory at step `r` ([[PilLean.reads_of_rows]], which needs the log from [[Zisk.ziskSystem_memLog]] and the distinct steps from [[Zisk.ziskSystem_memKeys]]).
3. So row `r`'s loads return the run's memory ([[Zisk.load_of_tree]]), and by Main's spec row `r` is step `r` ([[Zisk.rows_step]]).

After the last row, the run is where the last segment ends: `END_PC_ADDR`, with `c = 0`.

{{decl Zisk.run_of_rows}}

## The Final Theorem

[[Zisk.ziskSystem_run]] supplies the hypotheses of [[Zisk.run_of_rows]] from the system:

- the Main segments, in order, from [[Zisk.ziskSystem_segments]];
- the run's length, at most `MAX_STEPS` steps;
- the memory bus, resolved, from [[Zisk.ziskSystem_resolve]];
- Mem's accesses at word addresses below `2²⁹` and steps below `p`, from its region checks ([[Zisk.ziskSystem_memLeaf]]);
- distinct leaves, from the clock of the log ([[Zisk.ziskSystem_memKeys]]);
- every write of Mem as a leaf of some tree, since ops that only feed each other cannot write;
- the log of Mem's accesses below step `2³⁹`, from [[Zisk.ziskSystem_memLog]].

For the public outputs, each row that runs a `PUBOUT` pulls a message on the operation bus. Only the global terms push `PUBOUT` messages, so the value written is the public output ([[Zisk.ziskSystem_outputs_pulled]]).

{{graph Zisk.ziskSystem_segments Zisk.ziskSystem_resolve Zisk.ziskSystem_memLog Zisk.ziskSystem_memKeys Zisk.ziskSystem_memLeaf Zisk.load_shape Zisk.store_shape Zisk.load_of_tree Zisk.store_of_tree PilLean.reads_of_rows Zisk.rows_step Zisk.run_of_rows Zisk.mainMsgs_nodup Zisk.ziskSystem_outputs_pulled Zisk.ziskSystem_run}}

## Checking a Program

`Zisk/Programs` turns the theorem into facts about concrete programs. The machine's program counter is a field element, so the run does not compute for a generic `p`. [[Zisk.run_eq]] shows the run equals a run over the naturals while program counters stay below `2³²`, and that run can be checked by `decide`. [[Zisk.outputs_of_run]] then reads off what every accepted proof of the program outputs. The examples include an addition, a branch, a computed jump and a loop.

## Check Yourself

<details class="qa"><summary>Row `t`'s last write and row `t + 1`'s first read can share step `4t + 5`. Why is that not a problem?</summary>

They can't share an address as well: the log holds at most one access per address and step. So the read is either at another address, which the write does not affect, or it is not at that step ([[PilLean.reads_of_rows]]).

</details>

<details class="qa"><summary>Where does `n ≤ MAX_STEPS` come from?</summary>

From Main's range check on its segment number, which is below `MAX_STEPS / N`. With the segments chained `0, …, m - 1`, the run has `m · N ≤ MAX_STEPS` rows.

</details>

<details class="qa"><summary>Why does the proof need Main's accesses to be distinct ([[Zisk.mainMsgs_nodup]])?</summary>

To match each access with exactly one tree. Distinct steps make every message of Main distinct, so the trees from resolving the bus are one per access.

</details>

