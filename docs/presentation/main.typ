#import "@preview/touying:0.7.4": *
#import "template.typ": *
#import "diagrams.typ": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.10": codly-languages

#show: lecture-hall-theme.with(
  aspect-ratio: "16-9",
  config-common(
    breakable: false,
  ),
  footer: [],
  config-info(
    title: [Formal Verification of AIR Systems],
    subtitle: [Introduction to security notions with Lean],
    author: [Héctor Masip-Ardevol],
    institution: [ZisK],
    // date: datetime(year: 2026, month: 10, day: 12),
  ),
)

#set text(font: ("Avenir Next", "Helvetica Neue"), size: 17pt)
#show raw: set text(font: ("Menlo", "Monaco"), size: 0.92em)

// Notation: the public inputs
#let pub = $sans("pub")$
// Notation: the value of an expression or bus term on a row, ⟦e⟧_i
#let sem(x) = $bracket.l.stroked #x bracket.r.stroked$

#show: codly-init.with()

// Code blocks: codly frames them; Typst highlights Lean natively
#show raw.where(block: true): set text(size: 10.5pt)

#title-slide()

== Roadmap

// codly configuration emits (invisible) content, so it must sit inside a slide
#codly(
  languages: (..codly-languages, pil: (name: [PIL], color: palette.gold)),
  zebra-fill: palette.corollary-bg,
  stroke: 0.6pt + palette.frost-stroke,
  number-format: n => text(fill: palette.muted-ink, str(n)),
)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([What we will see], [
    + *The question.* What does "this AIR is correct" mean, formally?
    + *The model.* An AIR as data, and what it means for a trace to satisfy it.
    + *Meaning for buses.* Channels with a predicate: guarantees and requirements. Counted channels: balance used to count.
    + *One AIR.* Local soundness, with some examples.
    + *Many AIRs.* Why balance alone is not enough, and how ordering fixes it.
    + *ZisK, end to end.* Main, continuations, public outputs.
    + *Memory.* ZisK's Mem, the offline memory check, and the run.
    + *Status and next steps.*
  ])
][
  #example-panel([What we will _not_ see], [
    - *Completeness*: that an honest prover can always build a witness the verifier accepts. We prove soundness only.
    - The PIOP: STARK, LogUp, Fiat–Shamir. We take *bus balance* as something the verifier checks.

    #v(0.3em)
    Everything shown here is *machine-checked*: the repo builds with Lean 4 + Mathlib and contains no `sorry` and no extra axioms.
  ])
]

= The Question

== What Are We Trying to Prove?

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  The verifier checks polynomial identities and bus balance. It never sees what the program *meant*.

  #theorem-box([Soundness (informal)], [
    If the verifier accepts a proof with public inputs $pub$, then the *intended statement about $pub$* holds.

    For ZisK: "Some input $x$ makes a program $P$ run to completion with public output $y$".
  ])

  Under-constrained circuits are exactly the failures of this implication: the verifier accepts, the statement is false.
][
  #example-panel([Two halves of the gap], [
    *Cryptographic:* accepting ⇒ a witness exists that satisfies all constraints and balances every bus. _(PIOP soundness — out of scope.)_

    #glass-divider(width: 90%)

    *Arithmetization:* such a witness ⇒ the intended statement. _(This is pil-lean.)_
  ])

  #corollary-note([Not covered yet], [
    Completeness (an honest prover can always produce a proof) is not modelled.
  ])
]

== Lean in One Slide

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A proof assistant], [
    Lean is a programming language whose types can be *propositions*. A proof is a program of that type, and a small kernel checks it.

    - *Definitions* are ordinary functional programs: an AIR, a trace, evaluation.
    - *Statements* are types: "for every trace, constraints ⇒ spec".
    - *Proofs* can be ugly, automated, refactored; the kernel checks them either way.
  ])
][
  #theorem-box([What you have to trust], [
    Not the proofs, only:
    + the *definitions* (does the model match PIL?),
    + the *statements* (do they say what we want?),
    + the Lean kernel and Mathlib's foundations.
  ])

  #corollary-note([Consequence for this talk], [
    The interesting part to review is the *model and the statements*. That is what the rest of the talk is about.
  ])
]

= Modelling an AIR

== An AIR Is Data

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #definition-block([Expressions], [
    $
      e ::= & c in ZZ | "witness"(j, k) | "fixed"(j, k) \
            & | "airval"(j) | "pub"(j) \
            & | e + e | e - e | e dot e | -e
    $
    - $k in ZZ$ is the *row offset*.
    - Constants are integers, so the IR is *field-agnostic*: we pick the field only when we evaluate.
  ])
][
  #definition-block([AIR], [
    An AIR is a record with:
    - A number of rows $N$.
    - Witness columns.
    - Fixed columns, given as functions $"row" -> ZZ$.
    - Air values (one value per instance).
    - A list of *constraints* (expressions that must vanish).
    - A list of *bus terms*.
  ])

  #corollary-note([Why "data"?], [
    Because the AIR is a value so that we can reason and state theorems _about_ it.
  ])
]

== In Lean: Expressions and AIRs

#cols(columns: (1fr, 1.25fr), gutter: 1.2em)[
  ```lean
  inductive Expr where
    | const (c : ℤ)
    | witness (col : ℕ) (offset : ℤ)
    | fixed (col : ℕ) (offset : ℤ)
    | airval (idx : ℕ)
    | pub (idx : ℕ)
    | add (a b : Expr)
    | sub (a b : Expr)
    | mul (a b : Expr)
    | neg (a : Expr)
  ```

  #corollary-note([Reading it], [
    `inductive` lists every way to build an expression: the grammar of the previous slide, one constructor per case.
  ])
][
  ```lean
  structure BusTerm where
    scope : BusScope := .row   -- row | instance
    kind : BusKind   -- proves | assumes
    busId : ℕ
    mult : Expr := 1
    msg : List Expr

  structure Air where
    name : String
    N : ℕ
    witness : List String
    fixed : List FixedColumn := []
    airvals : List String := []
    constraints : List Expr := []
    busTerms : List BusTerm := []
  ```
]

== Bus Terms

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A Bus Term], [
    $
      (#h(0.15em) "scope", #h(0.3em) "kind", #h(0.3em) "bus" b, #h(0.3em) "multiplicity" mu, #h(0.3em) "message" (e_1, dots, e_n) #h(0.15em))
    $
    - *kind* $in {$ `proves`, `assumes` $}$, with sign $+1, -1$.
    - *scope* $in {$ row, instance $}$: added once per row, or once per instance.
  ])

  Evaluated on a row, a term becomes an *interaction*: a bus, a multiplicity and a message. The semantics slides make this precise.
][
  #example-panel([Example: STD Helpers], [
    #set text(size: 0.88em)
    #table(
      columns: (auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 5pt),
      [`lookup_proves(b, v, mul)`], [proves, row, $mu =$ mul],
      [`lookup_assumes(b, v, sel)`], [assumes, row, $mu =$ sel],
      [`direct_update_*`], [same, instance scope],
      [`range_check(e, lo, hi)`], [assumes $[e]$ on the range bus of $["lo", "hi"]$],
      [`proves_operation(op, a, b, c)`], [proves $["op", a, b, c]$ on the operation bus],
    )
  ])
]

== Semantics: Evaluating an Expression

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #definition-block([Instance], [
    An *instance* of an AIR over a ring $F$ is:
    - The public inputs $pub : "idx" -> F$.
    - A trace $w : "col" times "row" -> F$.
    - Air values $alpha : "idx" -> F$.

    Fixed columns are not part of it: they come with the AIR, as functions $f_j : "row" -> ZZ$.
  ])

  #corollary-note([Field], [
    Evaluation works in any commutative ring. Later, the examples fix $F = FF_p$ and add the bounds on $p$ that their proofs need.
  ])
][
  #definition-block([Value of $e$ on row $i < N$], [
    $
                    sem(c)_i & = c quad "(an integer, cast into" F")" \
      sem("witness"(j, k))_i & = w(j, #h(0.2em) (i + k) mod N) \
        sem("fixed"(j, k))_i & = f_j ((i + k) mod N) \
          sem("airval"(j))_i & = alpha_j \
             sem("pub"(j))_i & = pub_j \
         sem(e_1 star e_2)_i & = sem(e_1)_i star sem(e_2)_i quad (star in {+, -, dot}) \
                   sem(-e)_i & = -sem(e)_i
    $
    Rows *wrap around*: offset $+1$ on row $N - 1$ reads row $0$.
  ])
]

== Semantics: Constraints and Interactions

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Constraints], [
    A *constraint* is an expression $c$ that must vanish on every row where it its defined.
  ])

  #formula-display[
    *ConstraintsHold:* #h(0.4em) #box[$forall c in "constraints", #h(0.3em) forall i < N, #h(0.4em) sem(c)_i = 0$]
  ]
][
  #definition-block([Interactions], [
    A bus term $t = ("scope", "kind", b, s, (e_1, dots, e_n))$ evaluates on row $i$ to the interaction
    $ sem(t)_i = (b, #h(0.3em) "sign"("kind") dot sem(mu)_i, #h(0.3em) (sem(e_1)_i, dots, sem(e_n)_i)) $
    i.e. bus, multiplicity, message.

    An instance adds
    $
      "interactions" = & [#h(0.2em) sem(t)_0 | t "an instance term" #h(0.2em)] \
                 union & [#h(0.2em) sem(t)_i | i < N, #h(0.3em) t "a row term" #h(0.2em)]
    $
    as multisets.
  ])
]

== Semantics: When Does the Verifier Accept?

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #definition-block([System and Witness], [
    A *system* is a list of AIRs plus *global bus terms*, which read only the public inputs and are evaluated once.

    A *witness* $w$ gives, for each AIR, a list of instances: the prover chooses *how many*, including zero.
  ])

  #definition-block([Interactions of a Witness], [
    $
      "interactions"(w) = & [#h(0.2em) sem(t)_0 | t "a global term" #h(0.2em)] \
                    union & [#h(0.2em) x | x in "interactions"("inst"), #h(0.3em) "inst" in w #h(0.2em)]
    $
  ])
][
  #definition-block([Balance], [
    Bus $b$ is *balanced* when, among the interactions on $b$:
    $ forall v, quad sum_("message" v) "mult" = 0 $
    and there are fewer than $"char"(F)$ of them.
  ])

  #theorem-box([Accepts($pub$, $w$)], [
    // + Every instance sees the same public inputs $pub$.
    + Every instance satisfies its AIR's constraints.
    + Every bus is *balanced*.
  ])
]

= Giving Buses a Meaning

== A Bus Means Nothing Until We Say What It Means

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  The AIRs only ever exchange tuples of field elements. *Correctness lives in what we decide those tuples mean.*

  #definition-block([Channel], [
    A *channel* is an arity $n$ and a predicate:
    $ P(pub, v) quad "for" v in F^n $
    stating what a message on the bus *means*. A proof assigns a channel to every bus id.
  ])
][
  #example-panel([Examples of Predicates], [
    #set text(size: 0.9em)
    - *range*$["lo", "hi"]$: #h(0.2em) $[x]$ means $"lo" <= x <= "hi"$.
    - *binary table*: #h(0.2em) $["op", a, b, c]$: $a, b$ bytes and $("op" = "XOR" and c = a xor b) or ("op" = "AND" and c = a and b)$.
    - *rom*: #h(0.2em) $[p c, "op", dots]$: the program has this instruction at $p c$.
    - *operation*: #h(0.2em) $["op", a, b, c, "flag"]$: $c$ and flag are what op gives on $a, b$, if $a, b$ are 32-bit limbs.
  ])

  // #corollary-note([Not always], [
  //   Some buses get *no* predicate at all: the memory bus and the continuation buses. They are *counted* instead, as we will see.
  // ])
]

== Guarantees and Requirements

#align(center, bus-flow)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The Discipline], [
    For an interaction $(b, m, v)$ on a channel with predicate $P$:

    *Requirement* (what you must prove):
    $ m != -1 and m != 0 ==> P(v) $
    *Guarantee* (what you may assume):
    $ m = -1 ==> P(v) $
  ])
][
  #corollary-note([Pushes and pulls are decided by the _value_ of $m$], [
    Not by the PIL keyword. An `assumes` with selector $2$ has $m = -2$: it is a *push in disguise* and must establish $P$. A `proves` whose multiplicity the prover sets to $-1$ is a pull: it no longer establishes $P$, so balance needs someone else's push of $v$, and nothing false gets through.
  ])
]

== In Lean: Channels

```lean
structure Channel (F : Type) where
  name : String
  arity : ℕ
  Predicate : (ℕ → F) → Vector F arity → Prop   -- on (publics, message)

def Channel.toRaw (channel : Channel F) : RawChannel F where
  name := channel.name
  arity := channel.arity
  Guarantees publics mult msg := mult = -1 → channel.Predicate publics msg
  Requirements publics mult msg := mult ≠ -1 → mult ≠ 0 → channel.Predicate publics msg

def rangeChannel (min max : ℕ) : Channel (ZMod p) where
  name := "range"
  arity := 1
  Predicate _ v := min ≤ v[0].val ∧ v[0].val ≤ max
```

#corollary-note([Reading it], [
  `Prop` is the type of statements, so a predicate is a function into `Prop`. `ZMod p` is $FF_p$, and `v[0].val` is the canonical representative in $[0, p)$ of the message's first element.
])

== Why Balance Transfers Truth

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  #theorem-box([Lemma (Every Pull has a Push)], [
    If a bus is balanced, then for every interaction with multiplicity $-1$ and message $v$ there is another interaction with message $v$ and multiplicity $in.not {0, -1}$.
  ])

  #proof-block[
    Suppose not: every non-zero entry for $v$ is $-1$. With $k >= 1$ such entries, balance gives $-k = 0$ in $F$. But $k <$ total interactions $< "char"(F)$, so $k = 0$: contradiction.
  ]
][
  #theorem-box([Corollary (Channel Consistency)], [
    If a bus is balanced and every push meets its requirement, then every interaction meets its guarantee.
  ])

  #corollary-note([Read it as], [
    "Every lookup hits a row of the table, and the table's rows are true." This is the only bridge between AIRs. Everything else is local.
  ])
]

== Not Every Bus Can Have a Predicate

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([What a Predicate Needs], [
    Someone must *prove* it: every push must establish the predicate from its own constraints and the guarantees it relies on.
  ])

  #example-panel([Same values], [
    AIR $A$ produces values in its own order; AIR $S$ holds them *sorted*, to check something on neighbouring pairs. We want: _$S$ holds exactly $A$'s values_. A message $[x]$ means nothing alone: what matters is that *every* value appears in $S$ *as often as* in $A$, no more, no less.
  ])
][
  #example-panel([Exactly once], [
    A long computation is split into pieces: piece $k$ pulls the state it starts from and pushes the state it ends in. We want: _the pieces form one chain $0, dots, n - 1$, each exactly once_. That is about *which pieces exist*, not about any one message.
  ])

  #corollary-note([What this means], [
    These buses get *no predicate*: a pull is guaranteed nothing, a push owes nothing. They are *counted* instead: their pushes are exactly their pulls, and what that means is proved from it.
  ])
]

== Balance Still Says Something: How Many

#cols(columns: (0.95fr, 1.05fr), gutter: 1.4em)[
  #definition-block([Two ways to use balance], [
    - *Quality*: every pull has a push, so what is pulled is true. This is all the guarantee argument uses, and it needs predicates.
    - *Quantity*: every message is pushed exactly as many times as it is pulled. This needs no predicate at all.
  ])

  #theorem-box([Lemma], [
    On a balanced bus where every multiplicity is $0$, $1$ or $-1$, each message is pushed exactly as often as it is pulled.
  ])
][
  #set text(size: 0.85em)
  #table(
    columns: (1.2fr, 1fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*Cheat*], [*Why the counts differ*],
    [piece 1 twice], [its start is pushed once, pulled twice],
    [a piece missing], [the next piece's start is pulled, never pushed],
    [an *extra value* in $S$], [pushed, never pulled],
    [a value of $A$ missing from $S$], [pulled, never pushed],
    [a value of $A$ twice in $S$], [pushed twice, pulled once],
  )
  #v(0.3em)
  #corollary-note([Guarantees cannot say], [
    Which instances exist, how many, or that nothing extra was added. Counting can.
  ])
]

== Two Kinds of Channel

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Channel with a predicate], [
    - A message *means* $P(pub, v)$.
    - A push must *establish* it, a pull may *assume* it.
    - Any multiplicities.
    - Balance carries truth *one message at a time*: every pull has a push.
    - Reasoning: *local*, AIR by AIR, plus an *order* on the AIRs.
  ])
][
  #definition-block([Counted channel], [
    - A single message means *nothing*.
    - Multiplicities are $0$, $1$ or $-1$ only.
    - Balance says the messages pushed *are* the messages pulled, as a multiset: both directions, and how many.
    - Its meaning is a property of the *whole* bus, proved from that matching.
    - Reasoning: *global*, over the whole witness. No order needed.
  ])
]

= Soundness of One AIR

== Local Soundness

#theorem-box([Definition (AIR Soundness)], [
  For every instance:
  $
    "constraints hold" and underbrace("guarantees of its interactions", "everything I looked up is true") #h(0.4em) ==> #h(0.4em) underbrace("requirements of all its interactions", "everything I publish is true") and "specification"
  $
])

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([Relied Buses], [
    The buses whose guarantees the proof uses: by default, the buses the AIR `assumes` on.
  ])
][
  #example-panel([Specification], [
    Anything the AIR establishes beyond its pushes, e.g. "row $i+1$ continues row $i$" for Main.
  ])
][
  #example-panel([Locality], [
    The statement is about a *whole instance*: offsets and air values span rows. A helper splits it into per-row proofs when possible.
  ])
]

== In Lean: AIR Soundness

```lean
def ConstraintsHold (air : Air) (inst : Instance F) : Prop :=
  ∀ c ∈ air.constraints, ∀ i < air.N, c.eval (air.env inst) i = 0

def Guarantees (channels : Channels F) (air : Air) (buses : List ℕ) (inst : Instance F) : Prop :=
  ∀ x ∈ air.interactions inst, x.busId ∈ buses → x.Guarantees (channels x.busId) inst.publics

def Requirements (channels : Channels F) (air : Air) (inst : Instance F) : Prop :=
  ∀ x ∈ air.interactions inst, x.Requirements (channels x.busId) inst.publics

def Soundness (channels : Channels F) (air : Air) (guaranteeBuses : List ℕ)
    (Spec : Instance F → Prop) : Prop :=
  ∀ inst : Instance F,
    air.ConstraintsHold inst →
    air.Guarantees channels guaranteeBuses inst →
    air.Requirements channels inst ∧ Spec inst
```

#corollary-note([Reading it], [
  These are definitions of statements, not proofs. Proving an AIR sound means giving a proof of this `Prop` for that AIR.
])

== Counted Buses: the AIR's Ledger

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  ```lean
  structure FormalAir ... where
    ...
    countedBuses : List ℕ := []
    pushes : ℕ → Instance F → List (Array F)
    pulls : ℕ → Instance F → List (Array F)
    ledger : ∀ bus ∈ countedBuses, ∀ inst,
      air.ConstraintsHold inst →
      UnitMultsOn bus (air.interactions inst) ∧
      (pushesOn bus (air.interactions inst)).Perm
        (pushes bus inst) ∧
      (pullsOn bus (air.interactions inst)).Perm
        (pulls bus inst)
  ```
][
  #definition-block([Ledger], [
    On each counted bus it uses, an AIR declares what an instance *pushes* and *pulls* there, in its own terms, and proves it from its *constraints alone*.
  ])

  #corollary-note([Still local], [
    The ledger is about one instance, like the requirements. No AIR relies on a counted bus, and no requirement needs a guarantee there: counted buses are invisible to ordering.
  ])
]

== Splitting Soundness into Rows

// The picture of an instance: one band per row, or for its once-per-instance terms
#let trace-band(label, tint) = block(
  width: 100%,
  height: 1.45em,
  fill: tint.transparentize(86%),
  stroke: 0.7pt + tint,
  radius: 3pt,
  inset: (x: 0.6em),
  align(horizon, text(size: 0.68em, fill: tint, weight: "semibold", label)),
)
// The case of the proof that covers the bands beside it: a bracket and a tag
#let trace-case(tag, tint) = grid.cell(
  stroke: (left: 1.5pt + tint),
  inset: (left: 0.5em),
  align: horizon,
  lecture-tag(tag, color: tint),
)

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #theorem-box([Splitting a Soundness Proof], [
    An AIR is sound if, for every instance whose constraints and guarantees hold:
    + *rows:* on every row $i$, the interactions of row $i$ meet their requirements.
    + *instance terms:* the once-per-instance interactions meet theirs.
    + *spec:* the specification holds.
    Each case may use the constraints and guarantees of the *whole instance*, not only of its row.
  ])
][
  #set align(top)
  #text(size: 0.7em, weight: "semibold", fill: palette.muted-ink, tracking: 0.06em)[ONE INSTANCE]
  #v(-0.3em)
  #grid(
    columns: (1fr, 7.2em),
    column-gutter: 0.6em,
    row-gutter: 0.55em,
    stack(
      spacing: 0.3em,
      trace-band([row 0], palette.accent),
      trace-band([row 1], palette.accent),
      align(center, text(fill: palette.accent)[$dots.v$]),
      trace-band([row $N - 1$], palette.accent),
    ),
    trace-case([rows], palette.accent),

    trace-band([instance-scope terms, e.g. padding: once], palette.gold), trace-case([instance terms], palette.gold),
  )
  #v(0.3em)
  #text(
    size: 0.72em,
    fill: palette.muted-ink,
  )[It only reorganises the goal: an instance's interactions are its row-scope terms on every row, then its instance-scope terms once.]
]

// #v(0.4em)
// #cols(columns: (1fr, 1fr), gutter: 0.9em)[
//   #corollary-note([Row-local: tables, BinaryAdd, Binary], [
//     Row $i$'s requirements follow from row $i$'s constraints and lookups. Padding is the only once-per-instance term, and $0 + 0 = 0$ holds anyway.
//   ])
// ][
//   #corollary-note([Not row-local: Main], [
//     Its constraints read the *previous row* and the segment's air values, so its spec relates rows: #box[$p c_(i+1) = "next_pc"_i$]. And a row is one step only *given the memory its loads read*.
//   ])
// ]

== Some Shapes of AIR

// One shape of AIR: the shape, the AIR, what it relies on and the idea of its proof
#let shape-card(shape, air, relies, idea, tint: palette.accent) = block(
  width: 100%,
  height: 100%,
  fill: palette.panel-fill,
  stroke: (paint: palette.frost-stroke, thickness: 1pt),
  radius: 6pt,
  inset: (x: 0.9em, top: 0.9em, bottom: 0.8em),
  clip: true,
)[
  #set align(top + left)
  #block(width: 100%, stroke: (top: 2.5pt + tint), inset: (top: 0.6em))[
    #text(size: 0.62em, weight: "bold", fill: tint, tracking: 0.08em, upper(shape))
  ]
  #v(-0.1em)
  #text(size: 1.15em, weight: "bold", fill: palette.ink, air)
  #v(0.5em)
  #text(size: 0.6em, weight: "semibold", fill: palette.muted-ink, tracking: 0.06em)[RELIES ON]
  #v(-0.45em)
  #relies.map(r => lecture-tag(r, color: if r == [nothing] { palette.muted-ink } else { tint })).join(h(0.25em))
  #v(0.4em)
  #set text(size: 0.74em, fill: palette.ink)
  #set par(leading: 0.55em)
  #idea
]

#grid(
  columns: (1fr, 1fr, 1fr, 1fr),
  rows: 14.5em,
  column-gutter: 0.8em,
  shape-card([Table], [RangeTable], ([nothing],))[
    Pushes *fixed columns*: sound whatever multiplicity the prover picks.
  ],
  // shape-card([Pure constraints], [BinaryAdd], ([range],))[
  //   The arithmetic is in the *constraints*: carries over 16-bit chunks.
  // ],
  shape-card([Built on a table], [Binary], ([binary table],))[
    Proves an operation *byte by byte*, looking each byte up in a table.
  ],
  shape-card([Sorted log], [Memory], ([range],))[
    Checks each memory access against the one *before it* in the log.
  ],
  shape-card([Consumer], [Main], ([range], [ROM], [operations]), tint: palette.gold)[
    Depends on the rest. Its loads and continuations only *count*.
  ],
)
#v(0.7em)
// The spectrum: a gradient bar with one numbered badge under each card
#let spectrum = gradient.linear(palette.accent, palette.gold)
#box(width: 100%, {
  place(horizon, block(width: 100%, height: 4pt, radius: 2pt, fill: spectrum))
  grid(
    columns: (1fr, 1fr, 1fr, 1fr),
    column-gutter: 0.7em,
    ..range(4).map(k => {
      let tint = spectrum.sample(k * 100% / 4)
      align(center, circle(radius: 0.8em, fill: palette.bg, stroke: 2pt + tint, align(center + horizon, text(
        size: 0.85em,
        weight: "bold",
        fill: tint,
        str(k + 1),
      ))))
    }),
  )
})
#v(0.2em)
#grid(
  columns: (1fr, auto, 1fr),
  text(size: 0.7em, fill: palette.accent, weight: "semibold")[relies on less],
  text(
    size: 0.7em,
    fill: palette.muted-ink,
  )[the order of the system proof: each AIR relies on earlier ones],
  align(right, text(size: 0.7em, fill: palette.gold, weight: "semibold")[relies on more]),
)

== Example 1 — A Table: RangeTable

#cols(columns: (1fr, 1.1fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    - fixed `RANGE` $= ["lo", "lo"+1, dots, "hi", "hi", "hi", dots]$
    - witness `mul`
    - `lookup_proves(range_bus, [RANGE], mul)`
  ])

  #corollary-note([Relies on], [Nothing. Spec: none.])
][
  #theorem-box([Soundness], [
    Every push $["RANGE"(i)]$ satisfies $"lo" <= "RANGE"(i) <= "hi"$, provided $"lo" <= "hi" < p$.
  ])

  #proof-block[
    The message is a fixed column, a known function of $i$, and $"lo" <= "lo" + min(i, "hi" - "lo") <= "hi"$. The multiplicity is irrelevant: the requirement has to hold for _any_ value the prover picks.
  ]
]

#formula-display[
  *Lesson:* tables are sound because their messages are fixed columns. Their multiplicity is a free witness, and it does not matter.
]

== In Lean: RangeTable, from PIL to a Theorem

```pil
airtemplate RangeTable(const int N, const int min, const int max) {
    col fixed RANGE = [min..max-1, max...];
    col witness mul;
    lookup_proves(rangeBusId(min, max), [RANGE], mul);
}
```

```lean
def rangeTableAir (min max N : ℕ) : Air where
  name := "RangeTable"
  N := N
  witness := ["mul"]
  fixed := [{ name := "RANGE", value := fun i => (rangeValue min max i : ℤ) }]
  busTerms := [lookupProves (rangeBusId min max) [.fixed 0 0] (.witness 0 0)]

theorem rangeTableAir_soundness (min max N : ℕ) (channels : Channels (ZMod p))
    (h_channel : channels (rangeBusId min max) = (rangeChannel min max).toRaw)
    (h_le : min ≤ max) (hp : max < p) :
    (rangeTableAir min max N).Soundness channels [] fun _ => True := by
  ...
```

== Example 2 — Pure Constraints: BinaryAdd

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    For $i in {0, 1}$:
    $ "cout"_i dot (1 - "cout"_i) = 0 $
    $ a_i + b_i + "cout"_(i-1) = "cout"_i dot 2^32 + c_(2i+1) dot 2^16 + c_(2i) $
    with every 16-bit chunk $c_j$ range-checked, and
    `proves_operation(ADD, a, b, c)`.
  ])
][
  #theorem-box([Soundness], [
    Relying on the range bus: if the operand limbs are $< 2^32$, then the result limbs are $< 2^32$ and #box[$c = (a + b) mod 2^64$].
  ])

  #proof-block[
    Carries are bits; chunks are $< 2^16$. Each limb equation has both sides $< 2^33 < p$, so the *field* equation is an *integer* equation. Then it is schoolbook addition with carries.
  ]
]

#corollary-note([Why the channel is conditional], [
  BinaryAdd does not range-check $a$, $b$. So it can only promise the sum _for 32-bit operands_; making sure operands are 32-bit is the caller's job. The channel states that contract explicitly.
])

== Example 3 — Built on a Table: Binary

#cols(columns: (1fr, 1.05fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    Eight lookups into the binary table, one per byte $k$, all with the same `op`:
    $ ["pos"_k, "op", a_k, b_k, "cin"_k, c_k, "cout"_k] $
    with $"cin"_0 = 0$, $"cin"_k = "cout"_(k-1)$, and $"pos"_7 = 1$ marking the highest byte. Then
    $c_0 <- c_0 + "cout"_7$ and `proves_operation(op, a, b, c, flag: cout)`.
  ])

  #corollary-note([Padding], [
    A padding term assumes `padding_size` copies of #box[$0 xor 0 = 0$]: true for any multiplicity.
  ])
][
  #theorem-box([Soundness], [
    Relying on the binary table bus: xor and and give $c = a xor b$, $a and b$; the comparisons give #box[$c = "flag" = [a < b]$] or #box[$[a = b]$].
  ])

  #proof-block[
    The table says `op` is one of its five, and each row's $c_k$, $"cout"_k$ is what it gives. All rows share `op`. Xor and and work byte by byte. A comparison is a *carry chain* from the low byte up: the highest byte that differs decides, the sign bit overrides it for signed less-than, and equality is a not-equal chain turned around on the top byte.
  ]
]

// == Example 4 — A Consumer: Main

// #cols(columns: (1fr, 1fr), gutter: 1.4em)[
//   #definition-block([The AIR (simplified ZisK Main)], [
//     Row $i$ runs step $c_i = "op"_i (a_i, b_i)$:
//     - `lookup_assumes(ROM, [pc, op])`
//     - `assumes_operation(op, a, b, c)`
//     - range checks on the 16-bit chunks of $a, b$
//     - chaining, off the last row: \ #box[$a' = b$], #h(0.3em) #box[$b' = c$], #h(0.3em) #box[$p c' = p c + 1$]
//     - pull state $[p c, a, b]$ on the first row, push $[p c + 1, b, c]$ on the last.
//   ])
// ][
//   #theorem-box([Spec (MainSpec), from constraints + guarantees], [
//     + every row computes what `OpSpec` says for its op;
//     + consecutive rows chain;
//     + $p c$ increments by one per row;
//     + row $i$ runs `program(pc)`.
//   ])

//   #proof-block[
//     Range checks give 32-bit operands, which discharges the condition of the operation channel. The rest is reading the constraints with the selectors $L_1$, $L_N$ evaluated on each row.
//   ]
// ]

= From AIRs to a System

== System Soundness

#definition-block([A Sound System], [
  A system is *sound* when every witness $w$ the verifier accepts (i.e., every instance satisfies its AIR's constraints and every bus is balanced) with public inputs $pub$ meets:
  + every *guarantee*: whatever any AIR, or global term, assumed from a bus is true,
  + every *spec*: every instance of every AIR satisfies its Spec, and
  + on every *counted* bus, the messages pushed are the messages pulled, up to order,
  for any number of instances of each AIR.
])

#corollary-note([The question], [
  Every AIR is locally sound, and the verifier checks that every bus balances. Is that enough for the system to be sound?
])

== Local Soundness + Balance Is _Not_ Enough

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #align(center, scale(92%, reflow: true, circular))

  #theorem-box([The Liar AIR], [
    On every row, pull $[x]$ and push $[x]$ with a multiplicity $"mul"$ the prover picks.
    - It is *locally sound* for *any* predicate: its push needs $P(x)$, which its pull gives it.
    - A *Consumer* pulls $[y]$. With $x = y = 4$ and $"mul" = 2$, the bus balances: $-1 - 1 + 2 = 0$.
    - The verifier accepts, every proof goes through, and the Consumer believes $4$ is prime.
  ])
][
  #definition-block([What went wrong], [
    The guarantee justifying the Liar's push came from its own pull. Truth was never _produced_, only passed around in a circle, and *amplified*: one unfounded fact became two, and the Consumer got one.
  ])

  #corollary-note([Fix], [
    *Well-foundedness*: every guarantee must be backed by a push whose proof does *not depend on that guarantee*, through any chain of pushes and pulls. *Ordering* the AIRs is how we ensure it.
  ])
]

== Ordering the AIRs

#definition-block([Formal System], [
  A channel per bus, a list of formally-sound AIRs, global terms whose requirements hold outright. Each AIR declares:
  - $R_k$, the buses it *relies on* (guarantees it uses).
  - $Q_k$, the buses where its requirements *may depend* on guarantees.
  // On other buses, its interactions meet their requirements from the constraints alone (e.g. pure pulls).
])

#theorem-box([Ordered], [
  If AIR $i$ relies on bus $b$ and AIR $j$ may add requirements to $b$, then $j < i$.
])

#corollary-note([Why the Liar AIR fails], [
  Its pushes on $b$ are proved from its own pulls on $b$, so $b in R_k$ and $b in Q_k$. Taking $i = j = k$, Ordered asks for $k < k$, which is impossible.
])

== The Main Theorem

#theorem-box([Theorem (System Soundness)], [
  An *ordered* formal system is *sound*.
])

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #proof-block[
    *Phase 1*, by strong induction on the AIR index $k$: every instance of AIR $k$ meets its *requirements* and its *Spec*. Its local soundness needs the guarantees it relies on. A pull of $v$ on such a bus is matched, by *balance*, by a push of $v$, whose requirement is the pull's guarantee. That push came from a *global term* (true outright), from an AIR whose requirements need no guarantee (constraints alone), or from an *earlier* AIR (induction: this is where *Ordered* is used).
  ]
][
  #proof-block[
    *Phase 2*: now every requirement in the witness holds, so by balance every pull gets its guarantee, on every bus. That includes the pulls of *global terms* and on buses no AIR relies on (e.g., the padding, and the counted buses, where it says nothing).

    *Counted buses*: multiplicities are $0$, $plus.minus 1$, so balance gives more: pushes and pulls are the same messages. No order is needed.
  ]
]

== Counted Buses in the System

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  ```lean
  theorem matched (fs : FormalSystem F) ...
      (constraints : w.ConstraintsHold)
      (balanced : w.Balanced publics)
      (h_bus : bus ∈ fs.countedBuses) :
      (w.pushed publics bus fun k =>
          (fs.formal k).ledgerPushes bus).Perm
        (w.pulled publics bus fun k =>
          (fs.formal k).ledgerPulls bus) ∧ ...
  ```
  #corollary-note([System soundness, third part], [
    A system's counted buses are those its AIRs count, and every AIR that uses one must count it: nothing reaches it outside the ledgers. Then what the global terms and every instance push is what they pull.
  ])
][
  #set text(size: 0.82em)
  #table(
    columns: (auto, 1fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*Bus*], [*The matching gives*],
    [main continuation], [the Main segments are $0, dots, n - 1$, chained from `BOOT` to `END`],
    [memory continuation], [the Mem segments form *one log* from the empty memory],
    [memory], [Main's accesses are a *permutation* of Mem's log],
  )
  #v(0.3em)
  #corollary-note([Two kinds of reasoning], [
    *Predicates*: local, AIR by AIR, then ordering.

    *Counting*: a ledger per AIR, matched by balance; chains and the log follow from the matching.
  ])
]

= ZisK, End to End

== The Example System

#align(center, scale(86%, reflow: true, zisk-system))

#cols(columns: (1.6fr, 1fr), gutter: 1.2em)[
  #example-panel([Setting], [
    Over $FF_p$, $p$ prime, $p > 2^36$ ($p > 2^39$ for memory). A *valid* program: ADD, XOR, AND, LTU, LT, EQ, PUBOUT; FLAG, COPYB; operands from immediates, *memory* or $c$; results *stored*. Main: segments of $N$ rows. Mem: segments of $M$ rows.
  ])
][
  #corollary-note([Legend], [
    Blue: pushes. Gold: pulls. Gold pills: buses with a predicate. Grey pills: *counted* buses. Dotted: global terms.
  ])
]

== Main: One Instruction per Row

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A row:], [
    - *Operands*: $a$, $b$ are an immediate from the ROM, a *word of memory* (`mem_load`), or the previous result $c$.
    - *Operation*: external ones are pulled from the operation bus; FLAG and COPYB are run by Main itself.
    - *Store*: $c$ may be stored to memory (`mem_store`).
    - *Control flow*: jumps, branches on the flag, computed jumps:
    $ p c' = s dot (c_0 + j_1) + (1 - s)(p c + j_2) + "flag" dot (j_1 - j_2) $
  ])
][
  #theorem-box([MainSpec: every row is one step _for its memory_], [
    If the row's loads read memory $"mem"$, and the previous result is 32-bit limbs, the row takes #box[$(p c, c, "mem")$] to #box[$(p c', c', "mem"')$] by one step of the machine.
  ])

  #corollary-note([Why conditional], [
    Main cannot know what memory holds. Whether its loads read the *run's* memory is proved later, for the whole system.
  ])
]

== Continuations

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([ZisK's protocol], [
    Each segment, once per instance:
    - pulls $["seg", 0, p c_"start", c_"prev"]$;
    - pushes $[("seg" + 1)(1 - "last"), "last", p c_"next", c_"last"]$.
    Global terms: push $[0, 0, "BOOT", 0]$, pull $[0, 1, "END", 0]$. The bus is *counted*.
  ])

  #corollary-note([The range check], [
    $"seg" <= 2^36 \/ N - 1$: no wrap-around for $"seg" + 1$, and the run is at most $2^36$ steps.
  ])
][
  #theorem-box([Counting (`chain_of_counts`)], [
    The Main segments of an accepted proof are $0, 1, dots, n - 1$, one each, each starting where the one before ended, from `BOOT` with $c = 0$, the last ending at `END` with $c = 0$.
  ])

  #example-panel([No step in the message], [
    Every segment has $N$ rows, so segment $k$ starts at step $k dot N$: \ `STEP = segment_number · N + SEGMENT_STEP`. ZisK's `segment_initial_step` equals `main_segment` $dot 2^24$ for its single Main air.
  ])
]

== Public Outputs

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([As in ZisK's `zisk.pil`], [
    For each output $i < 32$, a global term proves on the operation bus
    $ ["PUBOUT", i, 0, "out"_i, "out"_i] $
    where $"out"_i = (pub_(2i), pub_(2i+1))$. A program writes output $i$ by running `PUBOUT` with operands $i$, $v$.
  ])
][
  #theorem-box([Two directions], [
    + *Consistency* (guarantees): every `PUBOUT` the run executes writes the public value, since its pull's guarantee is that of the global push.
    + *Completeness of outputs* (counting): every output is written. The global push needs a matching pull; only a Main row can pull it.
  ])
]

== The Segments Form One Chain

#theorem-box([Theorem (`chain_of_counts`, framework)], [
  Segments each pull "segment $k$ starts with $b$" and push their successor's start, or the end. A global term pushes the start of segment 0. If every message is pushed as many times as it is pulled, the segments are exactly $0, 1, dots, n - 1$: one each, each starting where the one before ended.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #proof-block[
    Segment 0's start is pushed once (the global term), so pulled once. If segment $k$ is unique, its push is the only push of segment $k + 1$'s start, so that is pulled at most once. A segment $k + 1$ needs a segment $k$ before it: no gaps.
  ]
][
  #example-panel([Used twice in ZisK], [
    - *Main* (`ziskSystem_segments`): from `BOOT_ADDR` to `END_PC_ADDR`.
    - *Mem* (`ziskSystem_memSegments`, `chain_of_counts_mod`): no range check on the segment number, as in ZisK. Wrapping around $p$ would need $p$ segments: more interactions than a balanced bus has.
  ])
]

= Memory

== Memory in ZisK: Main Asks, Mem Answers

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Main's side], [
    ```pil
    mem_load(addr: a_offset_imm0,
        mem_step: main_step_to_mem_step(STEP, 0), value: a, sel: a_src_mem);
    mem_load(addr: b_offset_imm0,
        mem_step: main_step_to_mem_step(STEP, 1), value: b, sel: b_src_mem);
    mem_store(addr: store_offset,
        mem_step: main_step_to_mem_step(STEP, 2), value: c, sel: store_mem);
    ```
    Memory step $= 1 + 4 dot "STEP" + "slot"$: every access has its own step.
  ])
][
  #definition-block([Mem's side], [
    One row per access, *sorted by address, then by step*, each checked against the access before it:
    ```pil
    permutation_proves(MEMORY_ID,
        [mem_op, addr, step, ...value], sel: is_access);
    ```
  ])

  #corollary-note([A permutation, not a lookup], [
    A lookup would let Mem hold rows nobody asked for. A *phantom write* would change what later reads return.
  ])
]

== Mem: a Sorted, Consistent Log

#cols(columns: (1.1fr, 1fr), gutter: 1.2em)[
  ```pil
  // sorted: a new address is higher, the same address later
  is_access * (addr_changes * (delta_addr - delta_step) + delta_step
      - (l_increment + 2**22 * h_increment + 1)) === 0;
  (1 - addr_changes) * (addr - previous_addr) === 0;

  // a read returns the access before at the same address,
  // or 0 at a new address
  is_access * rd * (value[i] - (1 - addr_changes) * previous_value[i]) === 0;

  // padding repeats the access before it
  is_padding * (addr - padding_addr) === 0;
  ```
][
  #example-panel([`loopProg`, address 0], [
    #set text(size: 0.85em)
    #table(
      columns: (auto, auto, auto, auto),
      stroke: none,
      inset: (x: 6pt, y: 3pt),
      [*step*], [*op*], [*value*], [*checked against*],
      [3], [write], [10], [new address],
      [10], [read], [10], [write \@3 #sym.checkmark],
      [13], [read], [10], [read \@10 #sym.checkmark],
      [15], [write], [9], [—],
      [17], [read], [9], [write \@15 #sym.checkmark],
      [22], [read], [9], [read \@17 #sym.checkmark],
    )
  ])

  #corollary-note([The $-1$ trick], [
    The first access of the log compares against address $-1$, so it is always a new address, even at address $0$.
  ])
]

== The Offline Memory Check

#theorem-box([Theorem (`reads_of_log`, framework)], [
  Let $R$ be a log sorted by address then step, where each read returns the value of the access just before it at its address, or $v_0$ at a new address. If $R$ is a permutation of a machine's accesses $A$, then every read of the machine returns
  - the value of the *latest earlier access* to its address, with nothing in between; or
  - $v_0$, if there is no earlier access to its address.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #proof-block[
    Find the read in $R$. The entry just before it is at the same address, and then it is the latest earlier access to it, since $R$ is sorted; or at a lower address, and then nothing touched this address before.
  ]
][
  #corollary-note([Pure], [
    `PilLean/Arguments/Memory.lean`: accesses are natural numbers, values of any type. No field, no bus, no AIR.
  ])
]

== From the Log to the Run

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Two worlds], [
    - The *run's memory*: what the machine really holds before step $t$, defined by the program.
    - The *claimed accesses*: what Main's rows say they loaded and stored, chosen by the prover.
    Mem's log only makes the claims consistent *with each other*.
  ])

  #example-panel([The bridge (`hstep`)], [
    If a row's loads read the run's memory, its claimed store is the run's store: the ROM fixes where and whether, `MainSpec` fixes what ($c$).
  ])
][
  #theorem-box([Theorem (`loads_of_log`, framework)], [
    A machine running row by row, reads before writes, whose rows write what they claim once their reads are right: if its accesses are a log from the start, *every read returns the run's memory*.
  ])

  #proof-block[
    Strong induction on the step of a read. The access before it is a write the run made, or a read that was right by induction, or there is none and the word is still $0$.
  ]
]

== The Memory Proof, Layer by Layer

#block[
  #set text(size: 0.86em)
  #table(
    columns: (auto, auto, 1fr, auto),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [], [*Theorem*], [*Says*], [*File*],
    [G], [`ziskSystem_run`], [the run reaches `END` with $c = 0$; outputs written], [`Zisk/Correct`],
    [F], [`run_of_rows`], [row $t$ of the proof is step $t$ of the run], [`Zisk/Correct`],
    [E], [`loads_of_log`], [every load reads the run's memory], [`Arguments/Memory`],
    [D], [`reads_of_logFrom`], [every read returns its predecessor's value], [`Arguments/Memory`],
    [C], [`ziskSystem_memPerm`], [Main's accesses are Mem's log, each once], [`Zisk/MemoryBus`],
    [B], [`ziskSystem_memLog`], [Mem's segments form one log from the start], [`Zisk/Segments`],
    [A], [`memAir_segment`], [one Mem segment continues the log], [`Zisk/Airs/Mem`],
  )
]

== Bounds Through the Bus

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([No range checks on `addr`, `step`], [
    As in ZisK: every access in Mem's log is one Main makes (the permutation), so
    - its address is an instruction's 32-bit offset: $< 2^32$;
    - its step is $1 + 4 dot "STEP" + "slot" < 2^38$.
    With increments $< 2^38$, "previous $+$ increment $+ 1$" stays below $p > 2^39$: the log's order is an order of *integers*.
  ])
][
  #example-panel([ZisK also checks], [
    - each segment's first and last address against its *region*, which keeps regions apart: we have one region;
    - `segment_last_step`, a second bound on the clock: ours comes from the bus.
  ])

  #corollary-note([Each lemma states its bound], [
    $p > 2^36$ for the system, $p > 2^39$ for memory; the final theorem takes the larger.
  ])
]

== Our Mem and ZisK's

#block[
  #set text(size: 0.84em)
  #table(
    columns: (1fr, 0.9fr, 1.3fr),
    stroke: 0.4pt + palette.frost-stroke,
    inset: 6pt,
    [*ZisK*], [*Ours*], [*Why*],
    [`base_address`, `bytes` in messages], [none], [one region at address 0, aligned 8-byte words],
    [`distance_base`, `distance_end`], [none], [they keep regions apart; the bus bounds our addresses],
    [`last_step_chunks`], [none], [the bus bounds every step already],
    [`delta_step + (1 - wr)`: reads may share a step], [strict steps], [every access of our Main has its own slot],
    [padding: reads of the last word, cancelled by a lookup with `-padding_size`],
    [unselected repeats (`is_access`)],
    [counting needs multiplicities in $\{0, 1, -1\}$],

    [`read_same_addr` column], [inline product], [our IR does not model degree limits],
  )
]

== The End-to-End Theorem

#theorem-box([Theorem (`ziskSystem_run`)], [
  Let $p > 2^39$ prime, $0 < N <= "MAX_STEPS"$, $0 < M$, and a valid program. If the verifier accepts with public inputs $pub$, there is $n <= "MAX_STEPS"$ such that
  + the run from `BOOT_ADDR`, with $c = 0$ and an *empty memory*, is at `END_PC_ADDR` with $c = 0$ after $n$ steps;
  + every `PUBOUT` among those steps writes, to an index $i < 32$, the public output $"out"_i$;
  + every public output is written, at some step $< n$.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #example-panel([What it does _not_ depend on], [
    - how many Main and Mem instances, or how big;
    - how many BinaryAdd / Binary instances, or their padding;
    - the multiplicities of any table.
  ])
][
  #corollary-note([How], [
    System soundness gives every row's spec. Counting joins the segments and the memory log. The induction on memory steps makes every row a step of the run.
  ])
]

== Programs: What a Proof Says

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Four example programs], [
    - `sumProg`: $c = 2 + 3$, written to output 0.
    - `maxProg`: LTU(3, 7), branch on the flag, write the larger.
    - `jumpProg`: a computed jump to an address it computed.
    - `loopProg`: $10 + 9 + dots + 1$, with the counter and the sum *in memory*.
  ])

  #theorem-box([E.g. `loopProg_outputs`], [
    Every accepted proof of `loopProg` has #box[$"out"_0 = 55$] and #box[$"out"_i = 0$] for $i > 0$.
  ])
][
  #proof-block[
    The run is simulated over $NN$, with memory as a list of writes, and checked by `decide` in the kernel: 65 steps for `loopProg`. While $p c < 2^32$ it is the run in $FF_p$, and `ziskSystem_run` turns what it outputs into the public outputs.
  ]

  #corollary-note([Registers], [
    `loopProg` keeps what ZisK keeps in registers in memory words: memory *is* our register file for now.
  ])
]

== What We Trust, Precisely

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Trusted (must be reviewed)], [
    - The *IR transcription* of each PIL AIR (hand-written today).
    - The *channel predicates*. A counted bus trusts nothing.
    - The *final statement*: the machine, the run, the public-output layout.
    - The model of *acceptance*: constraints + balance + shared publics.
  ])
][
  #theorem-box([Hypotheses of the theorem], [
    - $p$ prime, $p > 2^39$;
    - $0 < N <= "MAX_STEPS"$ rows per Main segment, $0 < M$ per Mem segment;
    - a valid program: distinct addresses, modelled ops, 64-bit immediates, 32-bit store offsets;
    - total interactions per bus $< p$ (inside "balanced").
  ])

  #corollary-note([Not trusted], [
    Every proof: about 5,700 lines for ZisK and 1,500 for small examples, on a 2,700-line framework, all kernel-checked.
  ])
]

= Status and Next Steps

== Where pil-lean Stands

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Framework (done)], [
    - IR for expressions, AIRs, bus terms (row and instance scope), global terms.
    - Semantics: evaluation with wrap-around, constraints, interactions, acceptance.
    - Channels, balance, and the push/pull lemma (adapted from Clean).
    - Local AIR soundness; ordered system soundness.
    - *Counting*: pushes equal pulls; counted channels.
    - *Arguments*: chains of segments; the offline memory check.
  ])
][
  #example-panel([ZisK (done)], [
    - BinaryTable and Binary (xor, and, ltu, lt, eq), BinaryAdd, Rom.
    - Main: control flow, operands from memory, stores, FLAG/COPYB, continuations, PUBOUT.
    - *Mem*: the sorted log, its continuations, the memory proof.
    - End-to-end theorem; four example programs, one with a loop.
  ])

  #corollary-note([Not modelled yet], [
    Registers in Main, memory regions, unaligned accesses (MemAlign), precompiles, more operations, airgroups, proof values.
  ])
]

== Lessons from the Proofs

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([Multiplicities are values, not keywords], [
    Only $m = -1$ is a pull. Selectors of `assumes` terms must be boolean, or the term carries a proof obligation.
  ])

  #example-panel([Field size shows up everywhere], [
    Every "this field equation is an integer equation" needs a bound: chunks, limbs, op codes, $p c$. The proofs make each bound explicit.
  ])
][
  #example-panel([Specs are contracts], [
    BinaryAdd promises a sum only for 32-bit operands; Main's operands are 32-bit by induction along the run.
  ])

  #example-panel([Tables must say what they contain], [
    The binary table's meaning includes _which_ op codes it holds; otherwise a lookup with any op proves nothing.
  ])
][
  #example-panel([Not every bus has a meaning], [
    Memory and continuations carry no predicate: no AIR could prove one. Balance still *counts* their messages.
  ])

  #example-panel([Bounds can come through the bus], [
    Mem needs no range checks on addresses and steps: every access is one Main made.
  ])
]

== Possible Next Steps

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Coverage], [
    - *Registers* in Main, flushed through the memory bus, as in ZisK.
    - Memory regions (`base_address`), MemAlign, precompiles.
    - More operations; real programs; airgroups, proof values.
  ])
][
  #definition-block([Trust base], [
    - Generate the IR from `pilout` automatically, instead of transcribing by hand.
    - Connect balance to LogUp.
  ])
][
  #definition-block([Scale], [
    - Reusable lemmas for common gadgets (chunks, carries, byte decompositions).
    - More automation for the per-row bookkeeping.
  ])
]

#formula-display[
  Discussion: which of these matters most for us?
]

#ending-slide[Questions?]
