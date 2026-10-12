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
  footer: [pil-lean — state of the project],
  config-info(
    title: [pil-lean],
    subtitle: [Proving PIL AIRs sound in Lean: models, intuitions and examples],
    author: [Héctor Masip Ardevol],
    institution: [ZisK],
    date: datetime(year: 2026, month: 10, day: 12),
  ),
)

#set text(font: ("Avenir Next", "Helvetica Neue"), size: 17pt)
#show raw: set text(font: ("Menlo", "Monaco"), size: 0.92em)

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
    + *One AIR.* Local soundness, with four worked examples.
    + *Many AIRs.* Why balance alone is not enough, and how ordering fixes it.
    + *ZisK, end to end.* A mini-ZisK proved correct from public inputs.
    + *Status and next steps.*
  ])
][
  #example-panel([What we will _not_ see], [
    - Proofs in Lean. The ideas are stated in maths, with a few Lean definitions and statements next to them.
    - The PIOP: FRI, LogUp, Fiat–Shamir. We take *bus balance* as something the verifier checks.

    #v(0.3em)
    Everything shown here is *machine-checked*: the repo builds with Lean 4 + Mathlib and contains no `sorry` and no extra axioms.
  ])
]
#speaker-note[
  Seven parts. The middle ones (channels, local soundness, ordering) are the core ideas; the ZisK part shows they compose into a real end-to-end statement.
]

= The question

== What are we trying to prove?

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  The verifier checks polynomial identities and bus balance. It never sees what the program *meant*.

  #theorem-box([Soundness (informal)], [
    If the verifier accepts a proof with public inputs $pi$, then the *intended statement about $pi$* holds.

    For ZisK: "$c_"out"$ is the result of running the program on $a_"in", b_"in"$".
  ])

  Under-constrained circuits are exactly the failures of this implication: the verifier accepts, the statement is false.
][
  #example-panel([Two halves of the gap], [
    *Cryptographic:* accepting ⇒ a witness exists that satisfies all constraints and balances every bus. _(PIOP soundness — out of scope.)_

    #glass-divider(width: 90%)

    *Arithmetization:* such a witness ⇒ the intended statement. _(This is pil-lean.)_
  ])

  #corollary-note([Not covered], [
    Completeness (an honest prover can always produce a proof) is not modelled.
  ])
]
#speaker-note[
  Split the end-to-end claim into the cryptographic half and the arithmetization half. pil-lean is entirely about the second: from "constraints hold and buses balance" to "the computation is right". We say "soundness" for that implication throughout.
]

== Lean in one slide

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

== An AIR is data

#cols(columns: (1fr, 1.15fr), gutter: 1.4em)[
  #definition-block([Expressions], [
    $
      e ::= & c in ZZ | "witness"(j, k) | "fixed"(j, k) \
          | & "airval"(j) | "pub"(j) \
          | & e + e | e - e | e dot e | -e
    $
    - $k in ZZ$ is a *row offset*: $k = 1$ is `col'`, $k = -1$ is `'col`.
    - Constants are integers, so the IR is *field-agnostic*: we pick the field only when we evaluate.
  ])
][
  #definition-block([AIR], [
    An AIR is a record with
    - a number of rows $N$,
    - witness columns (names only),
    - fixed columns, given in *closed form* as functions $"row" -> ZZ$,
    - air values (one value per instance),
    - a list of *constraints* (expressions that must vanish),
    - a list of *bus terms*.
  ])

  #corollary-note([Why "data"?], [
    Because the AIR is a value, we can state theorems _about_ it, and later generate it from PIL.
  ])
]
#speaker-note[
  The IR mirrors what pilout contains: expressions over witness/fixed columns with row offsets, air values, public inputs. Fixed columns are functions of the row, e.g. L1(i) = [i = 0], so proofs can reason about them symbolically instead of over a 2^21-row table.
]

== In Lean: expressions and AIRs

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
  scope : BusScope := .row
  kind : BusKind      -- proves | assumes | free
  busId : ℕ
  sel : Expr := 1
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

== Bus terms

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([A bus term], [
    $
      (#h(0.15em) "kind", #h(0.3em) "bus" b, #h(0.3em) "selector" s, #h(0.3em) "message" (e_1, dots, e_n), #h(0.3em) "scope" #h(0.15em))
    $
    - *kind* $in {$ `proves`, `assumes`, `free` $}$, with sign $+1, -1, +1$.
    - *scope* $in {$ row, instance $}$: added once per row, or once per instance.
  ])

  On row $i$ a term contributes the *interaction*
  $ (b, #h(0.4em) "sign" dot s(i), #h(0.4em) (e_1(i), dots, e_n(i))) $
  i.e. bus, multiplicity, message.
][
  #example-panel([PIL helpers, as bus terms], [
    #set text(size: 0.88em)
    #table(
      columns: (auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 5pt),
      [`lookup_proves(b, v, mul)`], [proves, row, $s =$ mul],
      [`lookup_assumes(b, v, sel)`], [assumes, row, $s =$ sel],
      [`direct_update_*`], [same, instance scope],
      [`range_check(e, lo, hi)`], [assumes $[e]$ on the range bus of $["lo", "hi"]$],
      [`proves_operation(op, a, b, c)`], [proves $["op", a, b, c]$ on the operation bus],
    )
  ])
]
#speaker-note[
  Every std/ZisK helper used so far is a thin wrapper producing one of these records. Scope "instance" covers direct updates such as assumes_padding_operation, which read air values but no columns.
]

== Semantics: when does a trace satisfy an AIR?

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([Instance], [
    An instance of an AIR over a ring $F$ is
    - a trace $w : "col" times "row" -> F$,
    - air values $alpha : "idx" -> F$,
    - the public inputs $pi : "idx" -> F$.

    Rows *wrap around*: offset $+1$ on row $N - 1$ reads row $0$.
  ])

  #formula-display[
    *ConstraintsHold:* #h(0.4em) #box[$forall c in "constraints", #h(0.3em) forall i < N, #h(0.4em) c(i) = 0$]
  ]
][
  #definition-block([Interactions of an instance], [
    Every row-scope term evaluated on every row $i < N$, followed by every instance-scope term evaluated once:
    $
      "interactions" = & [#h(0.2em) t(i) | i < N, #h(0.3em) t "a row term" #h(0.2em)] \
                    ++ & [#h(0.2em) t | t "an instance term" #h(0.2em)]
    $
  ])

  #corollary-note([Field], [
    Evaluation works in any commutative ring. Examples use $FF_p = ZZ \/ p ZZ$ with $p$ prime and $p > 2^36$ (Goldilocks qualifies).
  ])
]
#speaker-note[
  This is the "denotational semantics": a function from (AIR, instance) to a proposition (constraints hold) and to a list of interactions. Wrap-around matters for constraints with offsets on the last row; that is why our chain constraints are multiplied by (1 - LN).
]

== Semantics: when does the verifier accept?

#cols(columns: (1.1fr, 1fr), gutter: 1.4em)[
  #definition-block([System and witness], [
    A *system* is a list of AIRs plus *global bus terms* (which read only public inputs).

    A *witness* gives, for each AIR, a list of instances: the prover chooses *how many*, including zero.
  ])

  #theorem-box([Accepts($pi$, $w$)], [
    + every instance satisfies its AIR's constraints;
    + every instance sees the same public inputs $pi$;
    + every bus is *balanced*.
  ])
][
  #definition-block([Balance], [
    Treat a bus as a multiset of messages. It is balanced when
    $ forall v, quad sum_("interactions with message" v) "mult" = 0 $
    and the number of interactions is $< "char"(F)$.
  ])

  #corollary-note([Where LogUp fits], [
    Balance is what LogUp establishes. Here it is simply part of what the verifier checks.
  ])
]
#speaker-note[
  The side condition "fewer interactions than the characteristic" is essential: without it, p copies of a pull would sum to zero in the field. In practice it is a bound on total trace size. Not yet modelled: airgroups, proof values, global constraints.
]

= Giving buses a meaning

== A bus means nothing until we say what it means

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  The AIRs only ever exchange tuples of field elements. *Correctness lives in what we decide those tuples mean.*

  #definition-block([Channel], [
    A *channel* is a name, an arity $n$, and a predicate
    $ P(pi, v) quad "for" v in F^n $
    stating what a message on the bus *means*. A proof assigns a channel to every bus id.
  ])
][
  #example-panel([Channels used so far], [
    #set text(size: 0.9em)
    - *range*$["lo", "hi"]$: #h(0.2em) $[x]$ means $"lo" <= x <= "hi"$.
    - *binary table*: #h(0.2em) $["op", a, b, c]$: $a, b$ bytes and $("op" = "XOR" and c = a xor b) or ("op" = "AND" and c = a and b)$.
    - *rom*: #h(0.2em) $[p c, "op"]$: $p c < "size"$, $"op" = "program"(p c)$.
    - *operation*: #h(0.2em) $["op", a_0, a_1, b_0, b_1, c_0, c_1]$: if the operand limbs are 32-bit, so are the result limbs and $c = "op"(a, b)$ on 64-bit values.
    - *main state*: #h(0.2em) $[p c, a, b]$: the state is *reachable* from the public inputs.
  ])
]
#speaker-note[
  This is the single most important abstraction. The same AIR can be "sound" or "unsound" depending on which channel we assign to its buses. Writing the channel is writing the spec of the interface between AIRs. Note how the operation channel is conditional on the operand limbs being 32-bit: we will see why with BinaryAdd.
]

== Guarantees and requirements

#align(center, bus-flow)

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The discipline (assume–guarantee)], [
    For an interaction $(b, m, v)$ on a channel with predicate $P$:

    *Requirement* (what you must prove):
    $ m != -1 and m != 0 ==> P(v) $
    *Guarantee* (what you may assume):
    $ m = -1 ==> P(v) $
  ])
][
  #corollary-note([Pushes and pulls are decided by the _value_ of $m$], [
    Not by the PIL keyword. An `assumes` with selector $2$ has $m = -2$: it is a *push in disguise* and must establish $P$. A `proves` whose multiplicity is $-1$ is a pull and gets nothing for free.
  ])
]
#speaker-note[
  This is borrowed from zkSecurity's Clean framework (MIT). A pull is multiplicity exactly -1; anything else non-zero is treated as a push. This is why proofs about lookups with selectors need the selector to be boolean: otherwise the "assumes" term carries a proof obligation.
]

== In Lean: channels

```lean
structure Channel (F : Type) where
  name : String
  arity : ℕ
  Guarantees : (ℕ → F) → Vector F arity → Prop   -- a predicate on (publics, message)

def Channel.toRaw (channel : Channel F) : RawChannel F where
  name := channel.name
  arity := channel.arity
  Guarantees publics mult msg := mult = -1 → channel.Guarantees publics msg
  Requirements publics mult msg := mult ≠ -1 → mult ≠ 0 → channel.Guarantees publics msg

def rangeChannel (min max : ℕ) : Channel (ZMod p) where
  name := "range"
  arity := 1
  Guarantees _ v := min ≤ v[0].val ∧ v[0].val ≤ max
```

#corollary-note([Reading it], [
  `Prop` is the type of statements, so a predicate is a function into `Prop`. `ZMod p` is $FF_p$, and `v[0].val` is the canonical representative in $[0, p)$ of the message's first element.
])
#speaker-note[
  The two lines of toRaw are exactly the guarantee and requirement rules of the previous slide. A concrete channel, like the range channel, only has to give the predicate.
]

== Why balance transfers truth

#cols(columns: (1.05fr, 1fr), gutter: 1.4em)[
  #theorem-box([Lemma (every pull has a push)], [
    If a bus is balanced, then for every interaction with multiplicity $-1$ and message $v$ there is another interaction with message $v$ and multiplicity $in.not {0, -1}$.
  ])

  #proof-block[
    Suppose not: every non-zero entry for $v$ is $-1$. With $k >= 1$ such entries, balance gives $-k = 0$ in $F$. But $k <$ total interactions $< "char"(F)$, so $k = 0$: contradiction.
  ]
][
  #theorem-box([Corollary (channel consistency)], [
    If a bus is balanced and every push meets its requirement, then every interaction meets its guarantee.
  ])

  #corollary-note([Read it as], [
    "Every lookup hits a row of the table, and the table's rows are true." This is the only bridge between AIRs. Everything else is local.
  ])
]
#speaker-note[
  This is where the characteristic bound is used. The corollary is the whole reason buses are useful for proofs: truth flows from pushes to pulls. Channels built from one predicate as on the previous slide are automatically consistent in this sense ("normal" channels in the code).
]

= Soundness of one AIR

== Local soundness

#theorem-box([Definition (AIR soundness w.r.t. channels, relied buses $R$ and Spec)], [
  For every instance:
  $
    "ConstraintsHold" and underbrace("guarantees of its interactions on" R, "everything I looked up is true") #h(0.4em) ==> #h(0.4em) underbrace("requirements of all its interactions", "everything I publish is true") and "Spec"
  $
])

#cols(columns: (1fr, 1fr, 1fr), gutter: 0.9em)[
  #example-panel([Relied buses $R$], [
    The buses whose guarantees the proof uses: by default, the buses the AIR `assumes` on.
  ])
][
  #example-panel([Spec], [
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

== In Lean: AIR soundness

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
  These are definitions of statements, not proofs: `Soundness` is the implication of the previous slide, word for word. Proving an AIR sound means giving a proof of this `Prop` for that AIR.
])
#speaker-note[
  All four live in namespace Air, so they are written air.ConstraintsHold and so on. `Channels F` is a function from bus id to channel: the meaning a proof gives to every bus.
]

== Four shapes of AIR

#cols(columns: (1fr, 1fr, 1fr, 1fr), gutter: 0.7em)[
  #example-panel([1. Table], [
    *RangeTable, BinaryTable, Rom*

    Relies on nothing. Pushes fixed columns.
  ])
][
  #example-panel([2. Pure constraints], [
    *BinaryAdd*

    Relies only on range checks. The arithmetic is in the constraints.
  ])
][
  #example-panel([3. Built on a table], [
    *Binary*

    Proves operations by looking up byte-wise results in a table.
  ])
][
  #example-panel([4. Consumer with state], [
    *Main*

    Relies on everything; carries state across instances.
  ])
]

#formula-display[
  Each one is proved *for every channel assignment* that gives its buses the intended meanings; the system later fixes one assignment.
]
#speaker-note[
  These are the four examples in the repo. They cover the main proof patterns we expect for ZisK: tables, arithmetic gadgets, table-based decomposition, and the main state machine with continuations.
]

== Example 1 — a table: RangeTable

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

== In Lean: RangeTable, from PIL to a theorem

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

== Example 2 — pure constraints: BinaryAdd

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The AIR (one row = one 64-bit add)], [
    For $i in {0, 1}$:
    $ "cout"_i (1 - "cout"_i) = 0 $
    $ a_i + b_i + "cout"_(i-1) = "cout"_i dot 2^32 + c_(2i+1) dot 2^16 + c_(2i) $
    with every 16-bit chunk $c_j$ range-checked, and
    `proves_operation(ADD, a, b, c)`.
  ])
][
  #theorem-box([Soundness], [
    Relying on the range bus: if the operand limbs are $< 2^32$, then the result limbs are $< 2^32$ and #box[$c = (a + b) mod 2^64$].
  ])

  #proof-block[
    Carries are bits; chunks are $< 2^16$. Each limb equation has both sides $< 2^34 < p$, so the *field* equation is an *integer* equation. Then it is schoolbook addition with carries.
  ]
]

#corollary-note([Why the channel is conditional], [
  BinaryAdd does not range-check $a$, $b$ (as in ZisK). So it can only promise the sum _for 32-bit operands_; making sure operands are 32-bit is the caller's job. The channel states that contract explicitly.
])
#speaker-note[
  This is the typical "no wrap-around" argument. The bound p > 2^36 is where the field size enters. The conditional channel captures a real design choice in ZisK: Main range-checks the operand chunks, so it can discharge the condition.
]

== Example 3 — built on a table: Binary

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

== Example 4 — a consumer: Main

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The AIR (simplified ZisK Main)], [
    Row $i$ runs step $c_i = "op"_i (a_i, b_i)$:
    - `lookup_assumes(ROM, [pc, op])`
    - `assumes_operation(op, a, b, c)`
    - range checks on the 16-bit chunks of $a, b$
    - chaining, off the last row: \ #box[$a' = b$], #h(0.3em) #box[$b' = c$], #h(0.3em) #box[$p c' = p c + 1$]
    - pull state $[p c, a, b]$ on the first row, push $[p c + 1, b, c]$ on the last.
  ])
][
  #theorem-box([Spec (MainSpec), from constraints + guarantees], [
    + every row computes what `OpSpec` says for its op;
    + consecutive rows chain;
    + $p c$ increments by one per row;
    + row $i$ runs `program(pc)`.
  ])

  #proof-block[
    Range checks give 32-bit operands, which discharges the condition of the operation channel. The rest is reading the constraints with the selectors $L_1$, $L_N$ evaluated on each row.
  ]
]
#speaker-note[
  Main relies on four buses: range, operation, ROM and its own state bus. Its only push is the end state, so its requirements are on the state bus only. The fact that it both pulls and pushes on the same bus is new, and needs the machinery of the next section.
]

= From AIRs to a system

== Local soundness + balance is _not_ enough

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #align(center, circular)

  #theorem-box([The liar AIR], [
    On every row, pull $[x_i]$ and push $[x_i]$ on the same bus.
    - It *balances by itself*.
    - It is *locally sound* for any predicate: its pushes need $P(x_i)$, which its pulls give it.
  ])
][
  #definition-block([What went wrong], [
    The guarantee justifying the push came from the push itself. Truth was never _produced_, only passed around in a circle.
  ])

  #corollary-note([Fix], [
    Every guarantee must be backed by requirements that were *established before*, not by ones that depend on it.
  ])
]
#speaker-note[
  This is the classic problem with assume-guarantee reasoning: circular dependencies. In ZK terms, a bus with a cycle can certify anything. The framework rules this out with an ordering on AIRs.
]

== Ordering the AIRs

#definition-block([Formal system], [
  A channel per bus, a list of formally-sound AIRs, global terms whose requirements hold outright, all channels "normal". Each AIR declares:
  - $R_k$, the buses it *relies on* (guarantees it uses);
  - $Q_k$, the buses where its requirements *may depend* on guarantees. On other buses, its interactions meet their requirements from the constraints alone (e.g. pure pulls).
])

#theorem-box([Ordered], [
  If AIR $i$ relies on bus $b$ and AIR $j$ may add requirements to $b$, then $j < i$, or $j = i$ and $b$ is a *state bus* of $i$.
])

#formula-display[
  ZisK order: #h(0.3em) RangeTable, BinaryTable, Rom #h(0.3em) $<$ #h(0.3em) BinaryAdd, Binary #h(0.3em) $<$ #h(0.3em) Main
]
#speaker-note[
  Providers come first. The ordering is checked mechanically on the concrete system by case analysis over the six AIRs. The liar AIR is rejected because it relies on, and adds requirements to, the same bus without being a well-founded state bus.
]

== The main theorem

#theorem-box([Theorem (system soundness)], [
  For an ordered formal system, whenever the verifier accepts $(pi, w)$:
  + *every* interaction on *every* bus meets its channel's guarantee, and
  + *every* instance of *every* AIR satisfies its Spec,

  for any number of instances of each AIR.
])

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #proof-block[
    *Phase 1*, strong induction on the AIR index $k$: AIR $k$'s relied guarantees come, via balance, from pushes by global terms, by earlier AIRs (induction), or by AIRs that need no guarantees. So local soundness of $k$ fires.
  ]
][
  #proof-block[
    *Phase 2*: now every requirement in the witness holds, so by balance every guarantee holds, also on buses no AIR relied on.
  ]
]
#speaker-note[
  This is the theorem everything else plugs into. Once each AIR has a local proof and the ordering is checked, global soundness is free. Phase 2 matters for the global terms: the final-state pull is a global term, and its guarantee is what gives us the public output statement.
]

== In Lean: system soundness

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

== State buses and ranks: continuations

#cols(columns: (1fr, 1fr), gutter: 1.4em)[
  #definition-block([The problem], [
    Main pulls the state it *starts* from and pushes the state it *ends* in, on the same bus. Instance $n + 1$ relies on instance $n$, but both are the _same_ AIR: ordering AIRs cannot help.
  ])

  #definition-block([State bus with a rank], [
    The AIR declares a rank on messages of its state bus and proves, within one instance:
    $ "rank"("every pull") < "rank"("every push") $
  ])
][
  #theorem-box([Inner induction on the rank], [
    A pulled state of rank $r$ is backed by a push of the same message from some Main instance, whose own pull has rank $< r$. Well-founded, so no circle.
  ])

  #example-panel([For Main], [
    rank$[p c, a, b] = p c$. Pull at row $0$ has $p c_0$, push at row $N - 1$ has $p c_0 + N$. Proved from the $p c$ constraint and $"size" <= 2^32$ (no wrap).
  ])
]
#speaker-note[
  The rank is "time". It rules out the liar pattern on state buses: a state can only be justified by an earlier state. Every message on the state bus means "reachable", and reachability is proved by induction along the rank.
]

= ZisK, end to end

== The example system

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

== Main state: from segments to a whole run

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

== The end-to-end theorem

#theorem-box([Theorem (ZisK example is correct)], [
  Let $p > 2^36$ prime, a program with $0 < "size" <= 2^32$ steps using only ADD, XOR, AND. If the verifier accepts with public inputs $pi$, then
  $ c_"out" = "run"("program", #h(0.2em) a_"in", #h(0.2em) b_"in")("size" - 1) $
  where $a_"in" = (pi_0, pi_1)$, $b_"in" = (pi_2, pi_3)$, $c_"out" = (pi_4, pi_5)$ as 32-bit limbs.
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

== In Lean: the end-to-end statement

```lean
def operands (program : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a, b)
  | i + 1 => ((operands program a b i).2,
      opResult (program i) (operands program a b i).1 (operands program a b i).2)

def run (program : ℕ → ℕ) (a b i : ℕ) : ℕ := (operands program a b (i + 1)).2

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

theorem ziskSystem_correct (N : ℕ) (program : ℕ → ℕ) (size : ℕ) (hsize : size ≤ 2 ^ 32)
    (hprog : ∀ i < size, program i = OP_ADD ∨ program i = OP_XOR ∨ program i = OP_AND)
    (hs : 0 < size) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N program size hsize hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N program size hsize hprog).system.Accepts publics w) :
    limbs (publics 4) (publics 5) =
      run program (limbs (publics 0) (publics 1)) (limbs (publics 2) (publics 3)) (size - 1) := by
  ...
```
#speaker-note[
  `run` is the reference semantics, an ordinary recursive function on natural numbers with no field and no trace. The theorem quantifies over every witness w the verifier accepts. The variable line is how the field assumptions (p prime, p > 2^36) enter every statement in the file.
]

== What we trust, precisely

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

= Status and next steps

== Where pil-lean stands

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

== Lessons from the proofs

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

== Possible next steps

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
