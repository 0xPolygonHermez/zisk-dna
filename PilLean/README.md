# PIL Lean

A framework, in Lean 4, for proving AIRs written in
[PIL](https://github.com/0xPolygonHermez/pil2-compiler) sound. The proof of
[ZisK](../README.md) in this repository is built on it, but nothing here is specific to ZisK.

The verifier of a proof system only checks polynomial identities and bus balance. PIL Lean states
what an AIR is *meant* to establish, and proves that every witness the verifier accepts
establishes it.

1. **An AIR is data** ([`IR/`](IR)): witness, fixed and cached columns, air values, polynomial
   constraints with row offsets, and bus terms (`proves` / `assumes`, once per row or once per
   instance). The IR does not depend on a field.
2. **Semantics** ([`Semantics/`](Semantics)): an instance is a trace plus air values. Evaluated on a
   row, a bus term becomes an *interaction* `(bus, multiplicity, message)`. The verifier accepts a
   witness when every instance satisfies its constraints and every bus balances: every message has
   total multiplicity zero, with fewer interactions than the characteristic.
3. **Channels** ([`Security/Channel.lean`](Security/Channel.lean)): a proof gives each bus a
   meaning, a predicate on its messages. A pull (multiplicity exactly `-1`) is *guaranteed* the
   predicate; any other non-zero interaction is *required* to establish it. Balance then turns
   requirements into guarantees.
4. **Soundness of one AIR** ([`Security/Air.lean`](Security/Air.lean)): every message has a *rank*,
   and on every instance whose constraints hold, each push meets its requirement from the guarantees
   of the AIR's interactions of lower rank; all its guarantees give its spec. The proof of an AIR
   never mentions other AIRs, only channels and what it needs of the rank.
5. **Soundness of a system** ([`Security/System.lean`](Security/System.lean)): local soundness and
   balance are not enough, since an AIR that pulls and pushes the same message is locally sound for
   any predicate. Ranks rule that out: a system whose rank meets what each of its AIRs needs is
   sound, by induction on the rank (`FormalSystem.soundness`). Some buses carry no predicate and are
   *counted* instead: each AIR declares what its instances push and pull there (its *ledger*), and
   soundness adds that, on every counted bus, the messages pushed are the messages pulled, up to
   order.
6. **Arguments on lists** ([`Arguments/`](Arguments)): what counting on a balanced bus gives, with
   no AIR and no field: segments that form one chain, the offline memory check, a step clock that
   does not wrap around, and relays that resolve to what the roots hold.
