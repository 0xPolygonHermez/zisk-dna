# The Framework

`PilLean` is a small framework for proving PIL circuits sound. It has three layers, and each depends only on the one before. **IR** describes AIRs as data. **Semantics** says what the verifier checks. **Security** says what a proof adds on top: meanings for the buses, and the theorem that turns AIRs proved sound one by one into a sound system.

## AIR

An AIR is a value of type [[PilLean.Air]]: a name, a number of rows `N`, witness columns, fixed columns, cached columns, air values, polynomial constraints and bus terms. Witness columns are the prover's, and fixed columns are part of the AIR. Cached columns are the prover's too, but committed apart, once per program: the verifier holds the commitment, and every instance must open it ([[PilLean.CachedColumn]], [[PilLean.Air.Opens]]). Expressions ([[PilLean.Expr]]) are polynomials over columns read at a row offset, air values and public inputs, with integer constants, so the IR does not depend on a field.

{{decl PilLean.Air}}

A bus term ([[PilLean.BusTerm]]) is what PIL writes as `lookup_assumes`, `permutation_proves`, `direct_update_proves` and the like. It names a bus, a message (a list of expressions), a multiplicity, a kind (`proves` adds the multiplicity, `assumes` subtracts it) and a scope: once per row, or once per instance. The helpers in `PilLean/Std` build them with PIL's names, for instance [[PilLean.Std.lookupAssumes]] and [[PilLean.Std.directUpdateProves]].

## What the Verifier Checks

An instance of an AIR is a trace of `N` rows plus its air values and the public inputs ([[PilLean.Instance]]). Expressions evaluate in any commutative ring, with rows wrapping around: offset `+1` on the last row reads row 0 ([[PilLean.Expr.eval]]).

- An instance *satisfies its constraints* when every constraint evaluates to zero on every row ([[PilLean.Air.ConstraintsHold]]).
- Its *interactions* are its row terms evaluated on every row, then its instance terms evaluated once ([[PilLean.Air.interactions]]). An interaction ([[PilLean.Interaction]]) is a bus, a multiplicity and a message, all values.
- A list of interactions *balances* when, on each bus, every message has total multiplicity zero ([[PilLean.BalancedInteractions]]).

A system accepts a witness, for given public inputs, when every instance satisfies its constraints and opens the commitment, and every bus balances, including the global terms ([[PilLean.System.Accepts]]).

In this vocabulary, a *pull* is an interaction with multiplicity `-1` and a *push* is any other non-zero multiplicity. What counts is the multiplicity's value: an `assumes` whose selector is `-1` is a push, and an AIR that forgets to make its selector boolean is unsound ([[Examples.Selector.brokenAir_not_sound]]).

## Giving Buses a Meaning: Channels

The verifier knows nothing about what a bus means; it only checks balance. A proof gives every bus a meaning, called a channel: a predicate on its messages ([[PilLean.Channel]]). For instance, the operation bus means “this operation on these operands gives this result” ([[Zisk.operation]]), and a range bus means “this value is in the range”.

{{decl PilLean.Channel}}

A channel turns into two obligations ([[PilLean.Channel.toRaw]]):

- A pull is **guaranteed** the predicate: an AIR that assumes a message may use the fact.
- A push is **required** to establish it: an AIR that proves a message must show the fact.

Balance connects the two. Every pulled message is also pushed somewhere, so if every push meets its requirement, every pull's guarantee holds ([[PilLean.RawChannel.guarantees_of_pushes]]).

Some buses carry no predicate, and their meaning comes from counting instead. Memory and continuations are like this: “Mem holds this access” is not a property of the message alone. These are *counted* buses ([[PilLean.Channel.counted]]), with multiplicities `0`, `1` and `-1` only. On them, balance says the messages pushed are the messages pulled, up to order ([[PilLean.pushesOn_perm_pullsOn]]). The Permutation example is the smallest case: one AIR's column is, up to order, another's ([[Examples.Permutation.permutation_correct]]).

## AIR Soundness

Soundness has to say which guarantees a push may use. Not all of them: the Liar below shows that a push justified by its own pull proves nothing. So every message gets a *rank*, a number ([[PilLean.Rank]]), and a push may only use the guarantees of messages of strictly lower rank. The rank belongs to the system, not to an AIR: it must order the facts of all the AIRs at once.

An AIR is sound for a rank when, on every instance that satisfies its constraints:

- every push meets its requirement, given the guarantees of the AIR's own interactions of lower rank;
- given all its guarantees, the instance meets its spec: whatever else it establishes.

{{decl PilLean.Air.Soundness}}

Every AIR of ZisK has such a theorem, proved for any assignment of channels that gives its buses their meaning, for instance [[Zisk.binaryAddAir_soundness]]. Most AIRs argue row by row, and [[PilLean.Air.soundness_of_rows]] reduces the statement to a single row. Most also share one argument: the verifier's equations hold in the field, and range checks on the limbs keep both sides below `p`, so they hold on numbers too. The Limbs example shows it on a 32-bit addition ([[Examples.Limbs.add32Air_soundness]]), and what goes wrong without the checks ([[Examples.Limbs.uncheckedAir_not_sound]]).

A [[PilLean.FormalAir]] packs an AIR with its spec, its soundness proof, and what it needs to compose.

- `ranks`: what the AIR needs of the rank, a condition its proof assumes. Most AIRs need nothing: a table's pushes follow from its fixed columns, and an AIR that only pulls has no requirement. BinaryAdd needs its ranges below the operations it proves ([[Zisk.BinaryAddRanks]]); Arith needs its tables and ranges below its operations, and the comparisons it asks of Binary below its multiplications and divisions ([[Zisk.ArithRanks]]).
- On every counted bus it uses, its *ledger*: what an instance pushes and pulls there.

{{decl PilLean.FormalAir}}

## Composing AIRs: Why Ranks Matter

Local soundness and balance alone prove nothing. The Liar ([[Examples.Liar.liarSystem]]) example shows why: an AIR that pulls `[x]` and pushes it back with a multiplicity of its choosing is sound in the naive sense, whatever the bus means, since what it pulls is exactly what it must push ([[Examples.Liar.liarAir_locally_sound]]). A consumer that pulls `[y]` is sound too. Yet with the meaning “x is prime”, `x = y = 4` and multiplicity 2, the verifier accepts ([[Examples.Liar.witness_accepts]]) and the consumer “learns” that 4 is prime ([[Examples.Liar.consumer_believes_four_is_prime]]).

Nothing was ever established: the fact circulates and gets amplified. Ranks rule this out. The Liar's push of `[4]` needs the guarantee of its pull of `[4]`, the same message and so the same rank. It is sound for no rank, so no formal system can contain it.

{{decl Examples.Liar.liarAir_not_sound}}

A [[PilLean.FormalSystem]] fixes the channels, the rank and the commitment, lists its formal AIRs, and proves that the rank meets what each AIR needs (`ranked`). The order of the list does not matter. With that, local soundness composes ([[PilLean.FormalSystem.soundness]]). The proof is a strong induction on the rank: if every interaction of rank below `n` gets its guarantee, so does every interaction of rank `n`, since by balance its message is pushed somewhere, and every such push meets its requirement from guarantees of lower rank.

{{decl PilLean.FormalSystem.soundness}}

The conclusion is [[PilLean.System.Soundness]]: in every accepted witness, every interaction's guarantee holds, every instance meets its spec, and on every counted bus the messages pushed are the messages pulled, up to order, as the ledgers declare them ([[PilLean.FormalSystem.matched]]).

## TODO: The Std Library

<!-- `PilLean/Std` models what ZisK's PIL takes from the std library. Range checks are lookups on a bus whose ID encodes the range ([[PilLean.Std.rangeBusId]]), proved by a generic table ([[PilLean.Std.rangeTableAir]], with [[PilLean.Std.rangeTableAir_soundness]]). There are lookups, permutations and direct updates, and the fixed column `L1` that marks the first row ([[PilLean.Std.firstRow]]). -->
