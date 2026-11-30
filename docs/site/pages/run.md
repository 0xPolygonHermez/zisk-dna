# From Rows to a Run

The last part of the proof puts the pieces together. The Main segments, in order, are the rows of the run. Every load of a row returns the memory the run holds at that point, and every read of a register what the register holds, so by induction every row is one step of the run.

## The Rows of the Run

By [[Zisk.ziskSystem_segments]], the Main instances of an accepted proof can be listed in order, `I 0, …, I (m - 1)`, each meeting [[Zisk.MainSpec]], chained from `BOOT_ADDR` to `END_PC_ADDR` ([[Zisk.Rows]]). Row `t` of the run is row `t % N` of segment `t / N`. Main's segment numbers are range-checked, so `m · N ≤ MAX_STEPS`.

{{decl Zisk.Rows}}

[[Zisk.RowStarts]] says that row `t` starts from step `t` of the run: the same program counter and the same previous result, in 32-bit limbs, and the same registers. One row is one step ([[Zisk.rows_step]]): if the row's loads read the run's memory and its reads from registers the run's registers, the row moves to the next step's program counter and result, and its store is the step's store.

So everything comes down to the loads. Main's spec holds “from any memory and registers its loads agree with”. The proof has to show that the memory and the registers a row's loads agree with are the run's at that step.

## Main's Accesses

Main's row `t` loads `a` at step `4t + 1`, loads `b` at `4t + 2` and stores at `4t + 3`, where `t` counts across segments ([[Zisk.Main.rowAccessesW]]). They are distinct across the whole run ([[Zisk.mainMsgs_nodup]]), because each sits at its own step and the run has at most `MAX_STEPS` rows.

Through MemAlign and MemAlignByte, each access becomes a tree of Mem's words ([[Zisk.ziskSystem_resolve]]):

- The loads of row `t` read Mem's words at their own steps, `4t + 1` and `4t + 2` ([[Zisk.load_shape]]).
- The store of row `t` reads words at `4t + 3` (and maybe `4t + 4`) and writes words at `4t + 4` or `4t + 5` ([[Zisk.store_shape]]).

That puts row `t`'s reads at steps `4t + 1` to `4t + 4` and its writes at `4t + 3` to `4t + 5`, the window [[PilLean.reads_of_rows]] asks for.

## What a Tree of Reads Returns

Two lemmas turn trees into memory, for a memory `mem` whose words the memories' reads return, but at the free input's word, whose reads return any values:

- [[Zisk.load_of_tree]]: a load's value, in 32-bit limbs, is the bytes of `mem` from its address, as many as its width, with the free value it sees at the free input's word ([[Zisk.withFree]], [[Zisk.freeWord]]). Each byte of a load is a byte of one of its leaves, so whatever the free reads returned, the bytes the load took from them make one word.
- [[Zisk.store_of_tree]]: each word a store writes holds the word of `mem` with the store's bytes written in ([[Zisk.storeN]]), and a word it does not write is untouched.

{{decl Zisk.load_of_tree}}

## The Registers

Main keeps its registers on the memory bus too, apart from the memory by their op, `MEMORY_REG_OP` ([[Zisk.ziskSystem_regPerm]]). Each access to a register is a link ([[PilLean.Link]]): at its step it pulls the register holding what it leaves, and pushes the register holding what it found at the step of the access before, which a range check makes strictly earlier. At the end of a segment the flush pushes each register's last access and pulls it again, for the next segment to follow on from; the global terms pull every register holding 0 at step 0.

The points balance, so the links of each register form one chain, in order of their steps ([[PilLean.chain_of_links]], [[PilLean.keyed_chains]]): every access finds what the access before it left. Row by row ([[Zisk.ziskSystem_regs]], [[Zisk.RegsRow]]): a read of row `t` returns what its register holds at step `4t + 1`, and at `4t + 5` a register holds what row `t` stored to it, if it did, and what it held before otherwise. No range check wraps around: an access's previous point is pulled by some access, so its step is small.

{{decl Zisk.ziskSystem_regs}}

## The Induction

[[Zisk.run_of_rows]] runs the induction on rows. Assume rows `0, …, r - 1` are steps of the run and their reads return the run's memory. Then:

1. Row `r - 1`'s store writes, through its tree, exactly the words of the run's memory after step `r - 1` ([[Zisk.store_of_tree]]).
2. So the log's words at the start of row `r` are the run's memory at step `r` ([[PilLean.reads_of_rows]], which needs the log from [[Zisk.ziskSystem_memLog]], the inputs from [[Zisk.ziskSystem_inputs]] and the program's data from [[Zisk.ziskSystem_romData]]). The log starts from the memory the run starts with ([[Zisk.bootMem]]): the input in its region, the program's read-only data in the ROM's, and zeros in the RAM, over which the program's read-write data is written at step 3. That write falls in row 0's window, and row 0 makes no access: the first instruction makes none.
3. So row `r`'s loads return the run's memory, with the free values they see ([[Zisk.load_of_tree]], [[Zisk.rowFree]]), its reads from registers the run's registers ([[Zisk.ziskSystem_regs]]), and by Main's spec row `r` is step `r` of the run with those free values ([[Zisk.rows_step]]). A store never meets the free input: the words it reads are the words it writes, which are the RAM's.

After the last row, the run is where the last segment ends: `END_PC_ADDR`, with `c = 0`.

{{decl Zisk.run_of_rows}}

## The Final Theorem

[[Zisk.ziskSystem_run]] supplies the hypotheses of [[Zisk.run_of_rows]] from the system, in pieces, each a theorem of its own:

1. **The rows** ([[Zisk.ziskSystem_rows]]). The Main instances, in order of their segment numbers ([[Zisk.ziskSystem_segments]]), are the rows of a run of at most `MAX_STEPS` steps, and their accesses are distinct ([[Zisk.mainMsgs_nodup]]). Their registers hold values row by row ([[Zisk.ziskSystem_regs]]).
2. **The first row** ([[Zisk.ziskSystem_bootRow]]). It runs the instruction at `BOOT_ADDR`, which makes no access. So Main never accesses memory at step 3, where the program's data is written ([[Zisk.ziskSystem_mainStep]]).
3. **The input** ([[Zisk.ziskSystem_input]]). At each word of its region but the first, the value every read of InputData there returns, which is one ([[Zisk.ziskSystem_inputs]]). The first word is the free input, whose reads return any values; the free values of the run are what the rows' loads see there ([[Zisk.rowFree]]).
4. **The reads of the ROM's region** ([[Zisk.ziskSystem_romReads]]). Each repeats an initialization of RomData ([[Zisk.ziskSystem_romData]]). Only the ROM pulls initializations, so each is a word of the program's read-only data.
5. **The memories' accesses** ([[Zisk.ziskSystem_accessBounds]]): at word addresses below `2²⁹`, from their region checks, and at steps below `p`.
6. **The trees** ([[Zisk.ziskSystem_trees]]). The memory bus, resolved ([[Zisk.ziskSystem_resolve]]), gives a tree for each access of Main, whose leaves are the memories' accesses, with no two writes at one address and step ([[Zisk.ziskSystem_memKeys]]). The ROM's words are resolved too, apart from Main's accesses since they are at step 3: a read-only word is an initialization only RomData pushes, and a read-write word a single write of Mem ([[Zisk.ziskSystem_rom_instance]] gives a ROM instance to pull them). So every write of the memories is a leaf of one of Main's trees, or a word of the program's read-write data at step 3; and every such word is written.
7. **The log** ([[Zisk.ziskSystem_bootLog]]). InputData's reads, sorted ([[PilLean.exists_sorted]], [[PilLean.logFrom_of_reads]]), then RomData's reads, sorted, then Mem's accesses below step `2³⁹`, from [[Zisk.ziskSystem_memLog]]. The inputs' words lie below the ROM's, and those below the RAM's, so the three join into one log, from [[Zisk.bootInit]]: the memory the run starts with, and zeros in the RAM, which the read-write data's writes at step 3 fill in.

For the public outputs, each row that runs a `PUBOUT` pulls a message on the operation bus. Only the global terms push `PUBOUT` messages, so the value written is the public output ([[Zisk.ziskSystem_outputs_pulled]]).

{{graph Zisk.ziskSystem_rows Zisk.ziskSystem_input Zisk.ziskSystem_romReads Zisk.ziskSystem_trees Zisk.ziskSystem_bootLog Zisk.ziskSystem_segments Zisk.ziskSystem_resolve Zisk.ziskSystem_memLog Zisk.ziskSystem_inputs Zisk.ziskSystem_romData Zisk.ziskSystem_memKeys Zisk.ziskSystem_memLeaf Zisk.load_shape Zisk.store_shape Zisk.load_of_tree Zisk.store_of_tree PilLean.reads_of_rows Zisk.rows_step Zisk.run_of_rows Zisk.mainMsgs_nodup Zisk.ziskSystem_outputs_pulled Zisk.ziskSystem_run}}
