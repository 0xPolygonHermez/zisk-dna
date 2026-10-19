#import "@preview/touying:0.7.4": *
#import "template.typ": *
#import "diagrams.typ": *
#import "@preview/codly:1.3.0": *
#import "@preview/codly-languages:0.1.10": codly-languages

#show: lecture-hall-theme.with(
  aspect-ratio: "16-9",
  config-common(
    breakable: false,
    // `typst compile --input notes=true` prints the speaker notes to the right of each slide
    show-notes-on-second-screen: if sys.inputs.at("notes", default: "false") == "true" { right } else { none },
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
#speaker-note[
  Goal of the talk: explain what pil-lean is today, the abstractions it uses, and how proofs of different kinds of AIRs look. Only a few Lean definitions and theorem statements, never proofs; the audience knows PIL and our arithmetization, so we focus on the formal-verification side.
]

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
    + *Meaning for buses.* Channels: guarantees and requirements.
    + *One AIR.* Local soundness, with some examples.
    + *Many AIRs.* Why balance alone is not enough, and how ordering fixes it.
    + *ZisK, end to end.* A mini-ZisK proved correct from public inputs.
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
#speaker-note[
  Seven parts. The middle ones (channels, local soundness, ordering) are the core ideas; the ZisK part shows they compose into a real end-to-end statement.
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
#speaker-note[
  Split the end-to-end claim into the cryptographic half and the arithmetization half. pil-lean is entirely about the second: from "constraints hold and buses balance" to "the computation is right". We say "soundness" for that implication throughout.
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
#speaker-note[
  The important mental shift: reviewers do not need to read proofs. They need to read definitions and theorem statements. If those are right, the kernel guarantees the rest. Mathlib gives us ZMod p, fields, characteristic, bitwise lemmas, etc.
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
#speaker-note[
  The IR mirrors what pilout contains: expressions over witness/fixed columns with row offsets, air values, public inputs. Fixed columns are functions of the row, e.g. L1(i) = [i = 0], so proofs can reason about them symbolically instead of over a 2^21-row table.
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
#speaker-note[
  This is the actual code in PilLean/IR (doc comments removed). A structure is a record; `:= []` is a default value. Note that an AIR is plain data: nothing here mentions a field, a trace or a proof. Those come in the semantics.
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
#speaker-note[
  Every std/ZisK helper used so far is a thin wrapper producing one of these records. Scope "instance" covers direct updates such as assumes_padding_operation, which read air values but no columns.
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
#speaker-note[
  Evaluation is a recursive function: one equation per case of the grammar. This is the only place where the field, the trace, the air values and the public inputs enter; the AIR itself is field-agnostic data. The mod N is why constraints with offsets need selectors such as (1 - LN): otherwise the last row would be constrained against row 0.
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
#speaker-note[
  Constraints and bus terms are both evaluated with the same function. ConstraintsHold is a proposition about one instance; the list of interactions is what the instance adds to the buses, and it is what balance is checked on. Instance-scope terms are evaluated once, at row 0, which is harmless because well-formedness forbids them from reading columns.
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
#speaker-note[
  The interactions of a witness are the global terms followed by every interaction of every instance of every AIR; balance is checked bus by bus on that list. Global terms are how the public inputs enter the buses: in ZisK, the initial and final states. Balance is what LogUp establishes; here it is simply part of what the verifier checks. The side condition "fewer interactions than the characteristic" is essential: without it, p copies of a pull would sum to zero in the field. In practice it is a bound on total trace size. Not yet modelled: airgroups, proof values, global constraints.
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
    - *rom*: #h(0.2em) $[p c, "op"]$: $p c < "size"$, $"op" = "program"(p c)$.
    - *main state*: #h(0.2em) $[p c, a, b]$: the state is *reachable* from the public inputs.
  ])
]
#speaker-note[
  This is the single most important abstraction. The same AIR can be "sound" or "unsound" depending on which channel we assign to its buses. Writing the channel is writing the spec of the interface between AIRs. Note how the operation channel is conditional on the operand limbs being 32-bit: we will see why with BinaryAdd.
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
#speaker-note[
  This is borrowed from zkSecurity's Clean framework (MIT). A pull is multiplicity exactly -1; anything else non-zero is treated as a push. This is why proofs about lookups with selectors need the selector to be boolean: otherwise the "assumes" term carries a proof obligation.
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
#speaker-note[
  The two lines of toRaw are exactly the guarantee and requirement rules of the previous slide. A concrete channel, like the range channel, only has to give the predicate.
]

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
#speaker-note[
  This is where the characteristic bound is used. The corollary is the whole reason buses are useful for proofs: truth flows from pushes to pulls. Channels built from one predicate as on the previous slide are automatically consistent in this sense ("normal" channels in the code).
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
#speaker-note[
  This is assume-guarantee reasoning, one AIR at a time. The proof of an AIR never mentions other AIRs: it only sees channels. That is what makes the approach modular: changing the Binary AIR does not touch the proof of Main, as long as the operation channel is unchanged.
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
#speaker-note[
  All four live in namespace Air, so they are written air.ConstraintsHold and so on. `Channels F` is a function from bus id to channel: the meaning a proof gives to every bus.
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

#v(0.4em)
#cols(columns: (1fr, 1fr), gutter: 0.9em)[
  #corollary-note([Row-local: tables, BinaryAdd, Binary], [
    Row $i$'s requirements follow from row $i$'s constraints and lookups. Padding is the only once-per-instance term, and $0 + 0 = 0$ holds anyway.
  ])
][
  #corollary-note([Not row-local: Main], [
    Its constraints read the *next row*, and its push on the last row needs an induction from row $0$: #box($p c_i = p c_0 + i$), and every row's state is reachable.
  ])
]
#speaker-note[
  This is the helper `Air.soundness_of_rows` in Security/Air.lean. It only reorganises the goal: an instance's interactions are its row-scope terms on every row, then its instance-scope terms once, so soundness splits into three obligations, all under the same hypotheses about the whole instance. For tables and gadgets each case is a proof about one row. For Main the row case calls MainSpec.pc_val and MainSpec.reachable, which are inductions over the rows of the instance.
]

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
  shape-card([Pure constraints], [BinaryAdd], ([range],))[
    The arithmetic is in the *constraints*: carries over 16-bit chunks.
  ],
  shape-card([Built on a table], [Binary], ([binary table],))[
    Proves an operation *byte by byte*, looking each byte up in a table.
  ],
  shape-card([Consumer with state], [Main], ([range], [ROM], [operation], [state]), tint: palette.gold)[
    Depends on the rest. Pulls its start state, pushes its end.
  ],
)
#v(0.7em)
// The spectrum: a gradient bar with one numbered badge under each card
#let spectrum = gradient.linear(palette.accent, palette.gold)
#box(width: 100%, {
  place(horizon, block(width: 100%, height: 4pt, radius: 2pt, fill: spectrum))
  grid(
    columns: (1fr, 1fr, 1fr, 1fr),
    column-gutter: 0.8em,
    ..range(4).map(k => {
      let tint = spectrum.sample(k * 100% / 3)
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

#speaker-note[
  These are the four examples in the repo. They cover the main proof patterns we expect for ZisK: tables, arithmetic gadgets, table-based decomposition, and the main state machine with continuations.
]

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
#speaker-note[
  The side condition hi < p is the only field-dependent part: the channel talks about natural numbers (the canonical representative, .val in Lean), so the fixed values must not wrap around. BinaryTable and Rom are proved the same way.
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
#speaker-note[
  Top: the PIL. Bottom: its transcription and the theorem. The hypotheses are arguments: h_channel says "in whatever system this table is used, its bus means the range channel". Relied buses are the empty list, and the spec is True. The proof, hidden here, is about twenty lines.
]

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
#speaker-note[
  This is the typical "no wrap-around" argument. The bound p > 2^36 is where the field size enters. The conditional channel captures a real design choice in ZisK: Main range-checks the operand chunks, so it can discharge the condition.
]

== Example 3 — Built on a Table: Binary

#cols(columns: (1fr, 1.05fr), gutter: 1.4em)[
  #definition-block([The AIR], [
    Eight lookups $["op", x_k, y_k, z_k]$ into the binary table, $k < 8$, all with the same column `op`. Bytes recombine into 32-bit limbs:
    $ a_0 = x_0 + 2^8 x_1 + 2^16 x_2 + 2^24 x_3, quad dots $
    and `proves_operation(op, a, b, c)`.
  ])

  #corollary-note([Padding], [
    A padding term assumes `padding_size` copies of #box[$0 xor 0 = 0$]: true for any multiplicity.
  ])
][
  #theorem-box([Soundness], [
    Relying on the binary table bus: $c = a xor b$ or $c = a and b$ on 64-bit values, matching `op`.
  ])

  #proof-block[
    Each lookup says: bytes, and either (XOR and #box[$z_k = x_k xor y_k$]) or (AND and #box[$z_k = x_k and y_k$]). All share `op`, and $"XOR" != "AND"$ in $FF_p$, so all eight are the same kind. Bytes recombine without wrap ($p > 2^32$), and xor/and act byte by byte.
  ]
]
#speaker-note[
  Subtle point found while writing the proof: the table's channel must say which operations it contains, not only what each one computes. Otherwise a lookup with an unknown op code would tell us nothing. Also, the op codes must be distinct as field elements, which needs p larger than the codes.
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
// #speaker-note[
//   Main relies on four buses: range, operation, ROM and its own state bus. Its only push is the end state, so its requirements are on the state bus only. The fact that it both pulls and pushes on the same bus is new, and needs the machinery of the next section.
// ]

= From AIRs to a System

== System Soundness

#definition-block([A Sound System], [
  A system is *sound* when every witness $w$ the verifier accepts (i.e., every instance satisfies its AIR's constraints and every bus is balanced) with public inputs $pub$ meets:
  + every *guarantee*: whatever any AIR, or global term, assumed from a bus is true, and
  + every *spec*: every instance of every AIR satisfies its Spec,

  for any number of instances of each AIR.
])

#corollary-note([The question], [
  Every AIR is locally sound, and the verifier checks that every bus balances. Is that enough for the system to be sound?
])
#speaker-note[
  This is the goal of the whole framework, stated before we see how to reach it. Guarantees cover the global terms too: the final-state pull of ZisK is a global term, and its guarantee is the statement about the public output. The next slide shows that the obvious answer to the question is no.
]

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
#speaker-note[
  This is the classic problem with assume-guarantee reasoning: circular dependencies. With multiplicity 1 the Liar would cancel itself out and only its own guarantee would be false; the free multiplicity is what lets it supply other AIRs, and local soundness never looks at multiplicities. Two AIRs proving each other's facts in a cycle do the same. So "local soundness plus balance implies soundness" is false as a general theorem. What is needed is well-foundedness; ordering is one checkable way to state it, not the only one.
]

== Ordering the AIRs

#definition-block([Formal System], [
  A channel per bus, a list of formally-sound AIRs, global terms whose requirements hold outright. Each AIR declares:
  - $R_k$, the buses it *relies on* (guarantees it uses).
  - $Q_k$, the buses where its requirements *may depend* on guarantees.
  // On other buses, its interactions meet their requirements from the constraints alone (e.g. pure pulls).
])

#theorem-box([Ordered], [
  If AIR $i$ relies on bus $b$ and AIR $j$ may add requirements to $b$, then $j < i$.//, or $j = i$ and $b$ is a *state bus* of $i$.
])

#corollary-note([Why the Liar AIR fails], [
  Its pushes on $b$ are proved from its own pulls on $b$, so $b in R_k$ and $b in Q_k$. Taking $i = j = k$, Ordered asks for $k < k$, which is impossible, or for $b$ to be a state bus.
])

// #formula-display[
//   ZisK order: #h(0.3em) RangeTable, BinaryTable, Rom #h(0.3em) $<$ #h(0.3em) BinaryAdd, Binary #h(0.3em) $<$ #h(0.3em) Main
// ]
#speaker-note[
  Providers come first. The ordering is checked mechanically on the concrete system by case analysis over the six AIRs. The liar AIR is rejected because it relies on, and adds requirements to, the same bus without being a well-founded state bus.
]

== State Buses and Ranks

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([State Bus], [
    A bus an AIR both *relies on* and *adds requirements to*: its instances pass something on to each other, such as a running state, an accumulator, or a segment of a longer computation.

    Each instance pulls what it starts from and pushes what it ends with.
  ])

  #definition-block([Rank], [
    The AIR gives each message of the bus a rank in $NN$, and proves, within one instance:
    $ "rank"("every pull") < "rank"("every push") $
    Whatever it pushes is _later_ than what it pulled to justify it.
  ])
][
  #theorem-box([Inner Induction on the Rank], [
    A pull of rank $r$ is backed, by balance, by a push of the same message. If an instance of the same AIR made it, that push relied only on pulls of rank $< r$. Ranks are natural numbers, so the chain ends: at a global term, or at a push of another AIR.
  ])

  #example-panel([Example: ZisK's Main], [
    Segments of one run. The state is $[p c, a, b]$ with rank $p c$: an instance pulls $p c_0$ on its first row and pushes $p c_0 + N$ on its last.
  ])
]
#speaker-note[
  The rank is "time". It rules out the liar pattern on the AIR's own bus: a message can only be justified by an earlier one. Main is one instance of the pattern; the RunningSum example is the same idea in isolation, with the step i as rank. In Lean, a FormalAir declares its state buses and its rank, and proves rank_lt; the condition "Ordered" then allows j = i on those buses.
]

== The Main Theorem

#theorem-box([Theorem (System Soundness)], [
  Take a system where every AIR is *locally sound*, every global term meets its requirement, and the AIRs are *ordered*. Then for any public inputs $pub$ and any witness $w$ the verifier accepts, with any number of instances of each AIR:
  + Every *guarantee* holds: every message pulled from a bus satisfies the bus's meaning.
  + Every instance of every AIR satisfies its *Spec*.
])

#cols(columns: (1.15fr, 1fr), gutter: 1.4em)[
  #proof-block[
    *Phase 1*, by strong induction on the AIR index $k$: every instance of AIR $k$ meets its *requirements* and its *Spec*. Its local soundness needs the guarantees it relies on. A pull of $v$ on such a bus is matched, by *balance*, by a push of $v$, whose requirement is the pull's guarantee. That push came from a *global term* (true outright), from an AIR whose requirements need no guarantee (constraints alone), from an *earlier* AIR (induction: this is where *Ordered* is used), or from AIR $k$ itself on a state bus, at a *lower rank*.
  ]
][
  #proof-block[
    *Phase 2*: now every requirement in the witness holds, so by balance every pull gets its guarantee, on every bus. That includes the pulls of *global terms* and on buses no AIR relies on (e.g., the padding).
  ]
]
#speaker-note[
  This is the theorem everything else plugs into. Once each AIR has a local proof and the ordering is checked, global soundness is free. Phase 1 is the only place ordering is used: a push an AIR relies on was made by an AIR whose requirements are already known, never by the AIR itself through the guarantee being proved; on a state bus, the rank plays that role. There is no separate base case: for the first AIR the earlier-AIR case cannot occur. Phase 2 needs no induction.
]

== In Lean: System Soundness

```lean
def Accepts (publics : ℕ → F) (w : sys.Witness F) : Prop :=
  w.ConstraintsHold ∧ w.Balanced publics ∧ ∀ k, ∀ inst ∈ w.instances k, inst.publics = publics

def Soundness (channels : Channels F) (sys : System) (Spec : Fin sys.airs.length → Instance F → Prop) :
    Prop :=
  ∀ (publics : ℕ → F) (w : sys.Witness F), sys.Accepts publics w →
    (∀ x ∈ w.interactions publics, x.Guarantees (channels x.busId) publics) ∧
    (∀ k, ∀ inst ∈ w.instances k, Spec k inst)

def Ordered (fs : FormalSystem F) : Prop :=
  ∀ i j : Fin fs.system.airs.length, ∀ bus ∈ (fs.formal i).guaranteeBuses,
    bus ∈ (fs.formal j).requirementBuses → j < i ∨ (j = i ∧ bus ∈ (fs.formal i).stateBuses)

theorem soundness (fs : FormalSystem F) (ordered : fs.Ordered) :
    fs.system.Soundness fs.channels fun k => (fs.formal k).Spec := by
  ...
```
#speaker-note[
  Accepts and Soundness are in namespace System, Ordered and soundness in FormalSystem. The theorem takes a formal system and a proof that it is ordered, and returns the soundness of the underlying system. Fin n is the type of indices below n.
]

= WIP:ZisK, End to End

== The Example System

#align(center, zisk-system)

#cols(columns: (1.6fr, 1fr), gutter: 1.2em)[
  #example-panel([Setting], [
    Over $FF_p$, $p$ prime, $p > 2^36$. A fixed program of `size` $<= 2^32$ steps using ADD, XOR, AND. Main runs it *in segments*, with any number of instances; two *global terms* on the state bus come from the public inputs.
  ])
][
  #corollary-note([Legend], [
    Blue: pushes (`proves`). Gold: pulls (`assumes`). Dashed pills: buses. Dotted: global terms.
  ])
]
#speaker-note[
  Six AIRs, five buses. Every arrow corresponds to a bus term in the IR. Main is the only AIR that both pulls and pushes on the same bus, and that bus is declared as its state bus. The order used for the system is: the three tables, then BinaryAdd and Binary, then Main.
]

== Main State: From Segments to a Whole Run

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Reachable states], [
    Running the program from $(a_"in", b_"in")$: step $i$ computes $c = "program"(i)(a, b)$ and passes $(b, c)$ on.

    $[p c, a, b]$ is *reachable* if $(a, b)$ are the operands at step $p c$ of that run.
  ])

  The state channel's predicate is "reachable from the public inputs".
][
  #example-panel([Global terms], [
    - *push* $[0, a_"in", b_"in"]$: true by definition (step 0).
    - *pull* $["size", "prev"_"out", c_"out"]$: by Phase 2, it gets its guarantee, so this state is reachable.
  ])

  #theorem-box([Each Main instance], [
    Pulls a reachable state; MainSpec says each row does one step; so the pushed end state is reachable.
  ])
]
#speaker-note[
  This is how continuations become a statement about the whole run: the bus between segments carries the invariant "reachable", the global push is the base case, each Main instance is an inductive step, and the global pull reads off the final state.
]

== The End-to-End Theorem

#theorem-box([Theorem (ZisK example is correct)], [
  Let $p > 2^36$ prime, a program with $0 < "size" <= 2^32$ steps using only ADD, XOR, AND. If the verifier accepts with public inputs $pub$, then
  $ c_"out" = "run"("program", #h(0.2em) a_"in", #h(0.2em) b_"in")("size" - 1) $
  where $a_"in" = (pub_0, pub_1)$, $b_"in" = (pub_2, pub_3)$, $c_"out" = (pub_4, pub_5)$ as 32-bit limbs.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #example-panel([What it does _not_ depend on], [
    - how many Main instances the prover used, or how big;
    - how many BinaryAdd / Binary instances, or their padding;
    - the multiplicities of any table.
  ])
][
  #corollary-note([Also proved], [
    Row-level corollaries: an ADD row gets #box[$(a + b) mod 2^64$], XOR and AND likewise; with ADD on every row, results follow a Fibonacci sequence #box[mod $2^64$].
  ])
]
#speaker-note[
  This is the payoff: a statement purely about public inputs and the program, with all the trace freedom quantified away. The proof is about twenty lines on top of system soundness: take the final-state pull's guarantee and unfold "reachable".
]

== What We Trust, Precisely

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Trusted (must be reviewed)], [
    - The *IR transcription* of each PIL AIR (hand-written today).
    - The *channel predicates*: the meaning of each bus.
    - The *final statement*: `run`, the public-input layout.
    - The model of *acceptance*: constraints + balance + shared publics.
  ])
][
  #theorem-box([Hypotheses of the theorem], [
    - $p$ prime, $p > 2^36$;
    - program size $<= 2^32$; only modelled ops;
    - total interactions per bus $< p$ (inside "balanced").
  ])

  #corollary-note([Not trusted], [
    Every proof: about 2,200 lines of examples on a 1,100-line framework, all kernel-checked.
  ])
]
#speaker-note[
  Be explicit: the guarantee is only as good as the IR matching the real PIL and the channels saying what we mean. Automating the PIL-to-IR step would remove the first trusted item.
]

= Status and Next Steps

== Where pil-lean Stands

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Framework (done)], [
    - IR for expressions, AIRs, bus terms (row and instance scope), global terms.
    - Semantics: evaluation with wrap-around, constraints, interactions, acceptance.
    - Channels, balance, and the push/pull lemma (adapted from Clean).
    - Local AIR soundness; ordered system soundness, including state buses with ranks.
  ])
][
  #example-panel([Examples (done)], [
    - std: lookups, direct updates, range checks, the generic range table.
    - ZisK: BinaryTable, Binary (xor, and), BinaryAdd, Rom, simplified Main.
    - End-to-end theorem from public inputs.
  ])

  #corollary-note([Not modelled yet], [
    Airgroups, proof values, global constraints.
  ])
]
#speaker-note[
  Summary of what exists in the repo today. The framework is small; most of the effort so far has gone into getting the abstractions right (channels, ordering, state buses) so that the examples are routine.
]

== Lessons from the Proofs

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #example-panel([Multiplicities are values, not keywords], [
    Only $m = -1$ is a pull. Selectors of `assumes` terms must be boolean, or the term carries a proof obligation.
  ])

  #example-panel([Field size shows up everywhere], [
    Every "this field equation is an integer equation" needs a bound: chunks, limbs, op codes, $p c$. The proofs make each bound explicit.
  ])
][
  #example-panel([Specs are contracts], [
    BinaryAdd promises a sum only for 32-bit operands; Main supplies the range checks. The channel makes that split visible.
  ])

  #example-panel([Tables must say what they contain], [
    The binary table's meaning includes _which_ op codes it holds; otherwise a lookup with any op proves nothing about it.
  ])
]
#speaker-note[
  These are the things that writing the proofs forced us to make precise. Each of them corresponds to an assumption that is implicit in the PIL and explicit in Lean.
]

== Possible Next Steps

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #definition-block([Coverage], [
    - Airgroups, proof values, global constraints.
    - More ZisK operations and AIRs; the full Main.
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
#speaker-note[
  These are directions for discussion, not commitments. The highest-leverage item is probably IR extraction from pilout, since it removes hand transcription from the trusted base.
]

#ending-slide[Questions?]
#speaker-note[
  Open the floor. Useful follow-ups: walk through one proof in Lean live, or look at how a new operation would be added (a clause in OpSpec plus one AIR proof).
]
