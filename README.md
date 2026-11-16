# PIL Lean

A Lean 4 framework for proving that AIRs written in [PIL](https://github.com/0xPolygonHermez/pil2-compiler) are *sound*.

The verifier of a proof system only checks polynomial identities and bus balance. PIL Lean states
what an AIR is *meant* to establish, and proves that every witness the verifier accepts
establishes it. For ZisK the final statement is about public inputs only: if the verifier
accepts, the public output is what the program computes.

## Status

- `lake build` succeeds, with no `sorry`; CI runs it on every push, with warnings as errors. The
  framework's main theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), which `PilLean/Axioms.lean` checks as part of the build.
- AIRs are written by hand in the IR, transcribed from their PIL source, which is quoted in each
  file's docstring. There is no PIL front end yet.
- Not modelled yet: the PIOP (balance is taken as something the verifier checks, as a lookup
  argument such as LogUp establishes), airgroups, proof values, global constraints, and
  completeness.

## The idea

1. **An AIR is data** (`IR/`): witness and fixed columns, air values, polynomial constraints with
   row offsets, and bus terms (`proves` / `assumes`, once per row or once per instance). The IR
   does not depend on a field.
2. **Semantics** (`Semantics/`): an instance is a trace plus air values. Evaluated on a row, a bus
   term becomes an *interaction* `(bus, multiplicity, message)`. The verifier accepts a witness
   when every instance satisfies its constraints and every bus balances: every message has total
   multiplicity zero, with fewer interactions than the characteristic.
3. **Channels** (`Security/Channel.lean`): a proof gives each bus a meaning, a predicate on its
   messages. A pull (multiplicity exactly `-1`) is *guaranteed* the predicate; any other non-zero
   interaction is *required* to establish it. Balance then turns requirements into guarantees.
4. **Soundness of one AIR** (`Security/Air.lean`): on every instance whose constraints hold, the
   guarantees of the interactions it relies on imply the requirements of all its interactions,
   and its spec. The proof of an AIR never mentions other AIRs, only channels.
5. **Soundness of a system** (`Security/System.lean`): local soundness and balance are not enough,
   since an AIR that pulls and pushes the same message is locally sound for any predicate. An
   *ordered* system, where every guarantee is backed by requirements proved earlier, is sound:
   `FormalSystem.soundness`. Some buses carry no predicate and are *counted* instead: each AIR
   declares what its instances push and pull there (its *ledger*), and soundness adds that, on
   every counted bus, the messages pushed are the messages pulled, up to order.

## Layout

Three Lean libraries, built together by `lake build`:

```
PilLean/         the framework
  IR/            Expr.lean, Air.lean: expressions, bus terms and AIRs, as data
  Semantics/     Interaction.lean: interactions and bus balance
                 Air.lean: evaluating an AIR on an instance
                 System.lean: systems, witnesses and what the verifier accepts
  Security/      Channel.lean: channels, guarantees and requirements, normal channels
                 Air.lean: soundness of one AIR, and splitting it into rows
                 System.lean: soundness of an ordered system of AIRs
  Arguments/     Chain.lean: segments that form one chain, by counting on a bus
                 Memory.lean: the offline memory check, and what a machine reads
  Std/           the PIL std library: lookups, permutations, direct updates, range checks,
                 range tables
  Utils/         arithmetic in ZMod p and on bytes
  Axioms.lean    the trust base of the framework's theorems, checked at build time
Zisk/            ZisK, the goal
  Buses.lean     the bus IDs
  Operations.lean, OperationChannel.lean: the op codes, the operation bus and its meaning
  Airs/          the various AIRs that compose the system
  System.lean    the system and its soundness
  Segments.lean  the Main and Mem segments form chains
  MemoryBus.lean Main's memory accesses are those Mem holds
  Correct.lean   what an accepted proof shows: the run, down to the public inputs
  Programs/      Some example programs
Examples/        small examples
docs/
  presentation/  slides on the state of the project (Typst), see its README
```

## Building

Install Lean with [elan](https://github.com/leanprover/elan); the toolchain is pinned in `lean-toolchain`. Then:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Credits

We thank [Clean](https://github.com/Verified-zkEVM/clean) for inspiration and foundational ideas.
