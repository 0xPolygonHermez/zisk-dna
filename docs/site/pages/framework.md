# The Framework

`PilLean` is a small framework for proving PIL circuits sound. It has three layers, and each depends only on the one before. **IR** describes AIRs as data. **Semantics** says what the verifier checks. **Security** says what a proof adds on top: meanings for the buses, and the theorem that turns AIRs proved sound one by one into a sound system.

## AIRs as Data

An AIR is a value of type [[PilLean.Air]]: a name, a number of rows `N`, witness columns, fixed columns, air values, polynomial constraints and bus terms. Expressions ([[PilLean.Expr]]) are polynomials over columns read at a row offset, air values and public inputs, with integer constants, so the IR does not depend on a field.

{{decl PilLean.Air}}

A bus term ([[PilLean.BusTerm]]) is what PIL writes as `lookup_assumes`, `permutation_proves`, `direct_update_proves` and the like. It names a bus, a message (a list of expressions), a multiplicity, a kind (`proves` adds the multiplicity, `assumes` subtracts it) and a scope: once per row, or once per instance. The helpers in `PilLean/Std` build them with PIL's names, for instance [[PilLean.Std.lookupAssumes]] and [[PilLean.Std.directUpdateProves]], so a transcribed AIR reads close to its PIL.

## What the Verifier Checks

An instance of an AIR is a trace of `N` rows plus its air values and the public inputs ([[PilLean.Instance]]). Expressions evaluate in any commutative ring, with rows wrapping around: offset `+1` on the last row reads row 0 ([[PilLean.Expr.eval]]).

- An instance *satisfies its constraints* when every constraint evaluates to zero on every row ([[PilLean.Air.ConstraintsHold]]).
- Its *interactions* are its row terms evaluated on every row, then its instance terms evaluated once ([[PilLean.Air.interactions]]). An interaction ([[PilLean.Interaction]]) is a bus, a multiplicity and a message, all values.
- A list of interactions *balances* when, on each bus, every message has total multiplicity zero ([[PilLean.BalancedInteractions]]).

A system accepts a witness when every instance satisfies its constraints, every bus balances including the global terms, and every instance sees the same public inputs ([[PilLean.System.Accepts]]).

In this vocabulary, a *pull* is an interaction with multiplicity `-1` and a *push* is any other non-zero multiplicity. What counts is the multiplicity's value, not the PIL keyword.

## Giving Buses a Meaning: Channels

The verifier knows nothing about what a bus means; it only checks balance. A proof gives every bus a meaning, called a channel: a predicate on its messages ([[PilLean.Channel]]). For instance, the operation bus means “this operation on these operands gives this result” ([[Zisk.operation]]), and a range bus means “this value is in the range”.

{{decl PilLean.Channel}}

A channel turns into two obligations ([[PilLean.Channel.toRaw]]):

- A pull is **guaranteed** the predicate: an AIR that assumes a message may use the fact.
- A push is **required** to establish it: an AIR that proves a message must show the fact.

Balance connects the two. Every pulled message is also pushed somewhere, so if every push meets its requirement, every pull's guarantee holds ([[PilLean.RawChannel.guarantees_of_pushes]]).

Some buses carry no predicate, and their meaning comes from counting instead. Memory and continuations are like this: “Mem holds this access” is not a property of the message alone. These are *counted* buses ([[PilLean.Channel.counted]]), with multiplicities `0`, `1` and `-1` only. On them, balance says the messages pushed are the messages pulled, up to order ([[PilLean.pushesOn_perm_pullsOn]]).

## One AIR at a Time

An AIR is sound when, on every instance that satisfies its constraints, the guarantees it relies on imply the requirements it must meet, plus whatever else it establishes, called its spec ([[PilLean.Air.Soundness]]).

{{decl PilLean.Air.Soundness}}

Every AIR of ZisK has such a theorem, proved for any assignment of channels that gives its buses their meaning, for instance [[Zisk.binaryAddAir_soundness]]. Most AIRs argue row by row, and [[PilLean.Air.soundness_of_rows]] reduces the statement to a single row.

A [[PilLean.FormalAir]] packs an AIR with its soundness proof and a few declarations used to compose it:

- `guaranteeBuses` (R_k): the buses whose guarantees the proof uses, possibly narrowed to some messages (`guaranteeMsgs`), for instance to some op codes.
- `requirementBuses` (Q_k): the buses where its requirements may depend on those guarantees. On any other bus the requirements must follow from the constraints alone (`requirementBuses_complete`).
- On every counted bus it uses, its *ledger*: what an instance pushes and pulls there.

## Composing AIRs: Why Order Matters

Local soundness and balance alone prove nothing. The Liar example shows why: an AIR that pulls `[x]` and pushes it back with a multiplicity of its choosing is sound for any meaning, since what it pulls is exactly what it must push. A consumer that pulls `[y]` is sound too. Yet with the meaning “x is prime”, `x = y = 4` and multiplicity 2, the bus balances and the consumer “learns” that 4 is prime.

{{decl Examples.Liar.liarSystem_not_sound}}

Nothing was ever established: the fact circulates and gets amplified. The framework rules this out by asking for an order on the AIRs ([[PilLean.FormalSystem.Ordered]]): an AIR that relies on a message must come after every AIR that may add requirements to it that depend on guarantees. The order is per message, not per bus. Arith, for instance, relies on Binary's comparisons on the operation bus while proving multiplications on the same bus.

{{decl PilLean.FormalSystem.Ordered}}

With that, local soundness composes ([[PilLean.FormalSystem.soundness]]). The proof first shows the guarantees of *grounded* buses: those whose providers rely on nothing, such as the tables. Then, by induction along the order, every AIR meets its requirements. By balance, every guarantee then holds. The Liar breaks the order, since it relies on its own bus ([[Examples.Liar.liarSystem_not_ordered]]).

{{decl PilLean.FormalSystem.soundness}}

The conclusion is [[PilLean.System.Soundness]]: in every accepted witness, every interaction's guarantee holds, every instance meets its spec, and on every counted bus the messages pushed are the messages pulled, up to order, as the ledgers declare them ([[PilLean.FormalSystem.matched]]).

## The PIL Std Library

`PilLean/Std` models what ZisK's PIL takes from the std library. Range checks are lookups on a bus whose ID encodes the range ([[PilLean.Std.rangeBusId]]), proved by a generic table ([[PilLean.Std.rangeTableAir]], with [[PilLean.Std.rangeTableAir_soundness]]). There are lookups, permutations and direct updates, and the fixed column `L1` that marks the first row ([[PilLean.Std.firstRow]]).

## Small Examples

`Examples/` holds small systems, each showing one feature of the framework and testing it: a counter, `IsZero`, a shared bus, padding, the Liar, and a Fibonacci system split into modules. They are the best place to see a whole proof in a hundred lines.

## Check Yourself

<details class="qa"><summary>Why aren't local soundness and balance enough?</summary>

Because a fact can circulate without ever being established. The Liar pulls `[x]` and pushes it back with a multiplicity it chooses. It is locally sound for any meaning and the bus balances, yet nothing ever proved the fact ([[Examples.Liar.liarSystem_not_sound]]). The order on the AIRs makes every guarantee rest on a requirement proved earlier.

</details>

<details class="qa"><summary>What distinguishes a counted bus from a bus with a channel?</summary>

A channel bus carries a predicate on each message: a pull may assume it, a push must prove it. A counted bus carries none, and its multiplicities are only `0`, `1` and `-1`. What it gives is that the messages pushed are the messages pulled, up to order. Memory and continuations need this, because “Mem holds this access” or “the next segment starts here” is not a property of one message.

</details>

<details class="qa"><summary>Arith relies on the operation bus and also proves messages on it. Why is that allowed?</summary>

The order is per message. Arith relies only on comparison messages (`LTU`, `LT_ABS_NP`, …), which Binary proves, and it proves multiplications and divisions. The two sets are disjoint, and Binary comes before Arith.

</details>

