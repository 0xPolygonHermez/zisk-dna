# Arguments on lists

Four arguments in the proof have nothing to do with AIRs or fields. They are facts about lists and numbers, and they live in `PilLean/Arguments`, which imports only Mathlib. Each one answers a question that comes up when PIL relies on counting rather than predicates.

## Chains of segments

ZisK splits a run into segments, and each segment is an instance. A segment pulls "segment `k` starts with `b`", and pushes either "segment `k + 1` starts with `b'`" or, if it is the last, "the run ends with `b'`". A global term pushes the start of segment 0 and pulls the end.

<figure class="fig">
<svg viewBox="0 0 760 150" role="img" aria-label="A chain of segments on a continuation bus, from a global start term to a global end term">
<defs><marker id="ch-tip" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="tip" d="M0,0 L8,4 L0,8 z"/></marker></defs>
<rect class="accent" x="10" y="45" width="110" height="50" rx="8"/>
<text x="65" y="67" text-anchor="middle" class="title">global</text>
<text x="65" y="84" text-anchor="middle" class="sub">pushes start 0</text>
<rect class="box" x="170" y="45" width="130" height="50" rx="8"/>
<text x="235" y="67" text-anchor="middle" class="title">segment 0</text>
<text x="235" y="84" text-anchor="middle" class="sub">b₀ → b₁</text>
<rect class="box" x="350" y="45" width="130" height="50" rx="8"/>
<text x="415" y="67" text-anchor="middle" class="title">segment 1</text>
<text x="415" y="84" text-anchor="middle" class="sub">b₁ → b₂</text>
<rect class="box" x="530" y="45" width="100" height="50" rx="8"/>
<text x="580" y="67" text-anchor="middle" class="title">last</text>
<text x="580" y="84" text-anchor="middle" class="sub">… → b_f</text>
<rect class="accent" x="660" y="45" width="90" height="50" rx="8"/>
<text x="705" y="67" text-anchor="middle" class="title">global</text>
<text x="705" y="84" text-anchor="middle" class="sub">pulls end</text>
<path class="wire" d="M120,70 L168,70" marker-end="url(#ch-tip)"/>
<path class="wire" d="M300,70 L348,70" marker-end="url(#ch-tip)"/>
<path class="wire dashed" d="M480,70 L528,70" marker-end="url(#ch-tip)"/>
<path class="wire" d="M630,70 L658,70" marker-end="url(#ch-tip)"/>
<text x="144" y="38" text-anchor="middle" class="label">[0, b₀]</text>
<text x="324" y="38" text-anchor="middle" class="label">[1, b₁]</text>
<text x="644" y="38" text-anchor="middle" class="label">end b_f</text>
<text x="380" y="135" text-anchor="middle" class="sub">Each arrow is a message pushed by its left end and pulled by its right end.</text>
</svg>
<figcaption>Main's and Mem's segments, on their continuation buses. Counting, not a predicate, is what makes them one chain.</figcaption>
</figure>

A predicate cannot say that segments form one chain: two segments could pull the same start, and each would see a true message. Counting can. If every message is pushed exactly as many times as it is pulled, the segments are numbered `0, …, n - 1`, one each. Each starts where the one before ended, and only the last one is marked last ([[PilLean.chain_of_counts]]). They can then be put in order ([[PilLean.exists_perm_of_segments]]).

{{decl PilLean.chain_of_counts}}

Segment numbers need no range check for this. In a field of `p` elements they could only wrap around with `p` segments, and a balanced bus has fewer than `p` interactions ([[PilLean.chain_of_counts_mod]]). Mem relies on this; Main range-checks its segment number anyway, to bound the run by `MAX_STEPS`.

## The offline memory check

A machine makes reads and writes, and a memory AIR holds them as a log sorted by address, then by step, checking each read against the access just before it in the log. If the log holds exactly the machine's accesses, which counting gives on the memory bus, then every read returns the value of the last access before it at its address, or the initial value if there is none ([[PilLean.reads_of_log]]).

A memory AIR checks its log one access at a time, each against the one before it, possibly in an earlier segment. [[PilLean.LogFrom]] says that a log follows on from an access, or from the start, and logs that follow on from each other join into one ([[PilLean.logFrom_append]]). With at most one access per address and step ([[PilLean.LogFrom.unique]]), every read returns the last write before it ([[PilLean.reads_lastWrite]]).

The form the ZisK proof uses is by rows. Row `t` of Main reads at steps `4t + 1` to `4t + 4` and writes at `4t + 3` to `4t + 5`. If each row's writes leave the row's memory after it, every read returns the memory of its row ([[PilLean.reads_of_rows]]). The window overlaps, since row `t`'s last write and row `t + 1`'s first read share step `4t + 5`. It still works, because a log never holds two accesses at one address and step.

{{decl PilLean.reads_of_rows}}

## A clock that does not repeat

Mem's log checks only differences: each access is at a higher address than the one before it, or at the same address and a step at most `2³⁸` later ([[PilLean.StepFollows]]). Steps are field elements, so nothing bounds them on their own. A long enough run of accesses at one address could climb all the way around the field and come back to a step it already used, and then the log would no longer say "the last write before".

Segments bound it. The log is cut into segments of at most `M` accesses, each ending at a step below `2³⁸`. Within a segment a run climbs less than `M · 2³⁸`. Across the end of a segment it starts again below `2³⁸`, so it stays below `2³⁸ + M · 2³⁸`. With `M · 2³⁹ + 2⁴⁰ < p`, no address repeats a step ([[PilLean.steps_distinct]]).

{{decl PilLean.steps_distinct}}

The bound on the last step of a segment is ZisK's `segment_last_step` range check. Its role here is the subject of one of our findings; see [Deviations and findings](#deviations).

## Relays on a counted bus

On the memory bus, Main only pulls and Mem only pushes. MemAlign and MemAlignByte do both: each of their ops pushes one access and pulls the words it reads and writes. They *relay*. Their word addresses are not range-checked, so the word an op pulls need not be one Mem holds. Another op may push it instead, so ops can feed each other, even in a loop.

<figure class="fig">
<svg viewBox="0 0 760 250" role="img" aria-label="An access Main pulls resolves to a tree of ops whose leaves are words Mem pushes; other ops may only feed each other">
<defs><marker id="rl-tip" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="tip" d="M0,0 L8,4 L0,8 z"/></marker></defs>
<rect class="accent" x="150" y="10" width="140" height="40" rx="8"/>
<text x="220" y="35" text-anchor="middle" class="title">Main pulls q</text>
<rect class="box" x="150" y="85" width="140" height="40" rx="8"/>
<text x="220" y="110" text-anchor="middle">op: pushes q</text>
<path class="wire" d="M220,85 L220,52" marker-end="url(#rl-tip)"/>
<rect class="box" x="40" y="160" width="130" height="40" rx="8"/>
<text x="105" y="185" text-anchor="middle">op: pushes u</text>
<rect class="proved" x="210" y="160" width="130" height="40" rx="8"/>
<text x="275" y="185" text-anchor="middle">Mem: word w₂</text>
<path class="wire" d="M105,160 L190,127" marker-end="url(#rl-tip)"/>
<path class="wire" d="M275,160 L240,127" marker-end="url(#rl-tip)"/>
<rect class="proved" x="40" y="215" width="130" height="30" rx="8"/>
<text x="105" y="235" text-anchor="middle">Mem: word w₁</text>
<path class="wire" d="M105,215 L105,202" marker-end="url(#rl-tip)"/>
<rect class="missing" x="470" y="85" width="120" height="40" rx="8"/>
<text x="530" y="110" text-anchor="middle">op A</text>
<rect class="missing" x="620" y="160" width="120" height="40" rx="8"/>
<text x="680" y="185" text-anchor="middle">op B</text>
<path class="wire" d="M590,105 C660,105 680,130 680,158" marker-end="url(#rl-tip)"/>
<path class="wire" d="M620,180 C540,180 530,150 530,127" marker-end="url(#rl-tip)"/>
<text x="605" y="230" text-anchor="middle" class="sub">a closed set: each feeds the other</text>
<text x="220" y="148" text-anchor="middle" class="label">pulls</text>
</svg>
<figcaption>Left: an access Main pulls is the root of a finite tree; its leaves are words Mem pushes. Right: ops that only feed each other form a closed set, which may read Mem's words but can never write.</figcaption>
</figure>

Even so, each message a root pulls is the root of a finite tree ([[PilLean.Resolves]]): either a leaf message, or the push of an op whose pulls are trees in turn. The trees of the roots' messages use some of the leaf messages, each exactly once. The remaining leaf messages are pulled by a *closed* set of ops, every push of which one of them pulls ([[PilLean.resolve]]).

{{decl PilLean.resolve}}

A closed set cannot write ([[PilLean.closed_no_store]]). In ZisK, an op that pulls a write pushes a write one step earlier. Follow the writes around a closed set and you step back one step each time, forever, with finitely many ops. Since steps are counted in `ZMod p` this needs fewer than `p` ops, which a balanced bus gives. So whatever the prover hides in a closed set, it can only read Mem's words, never change them.

## Check yourself

<details class="qa"><summary>Why don't Mem's segment numbers need a range check, when Main's have one?</summary>

To wrap around they would need `p` segments, and a balanced bus carries fewer than `p` interactions ([[PilLean.chain_of_counts_mod]]). Main range-checks its numbers for a different reason: to bound the length of the run by `MAX_STEPS`.

</details>

<details class="qa"><summary>Why can't a closed set of MemAlign ops write?</summary>

An op that pulls a write pushes a write one step earlier. In a closed set every push is pulled by another op of the set, so from any write you can step back one step, then another, forever. With fewer than `p` ops that is impossible ([[PilLean.closed_no_store]]).

</details>

<details class="qa"><summary>What goes wrong in the log without the last-step bound?</summary>

Steps are field elements and the log only checks increments. A long run of accesses at one address could climb around the field and come back to an earlier step, after which "the last write before" no longer makes sense. The bound restarts every segment below `2³⁸` ([[PilLean.steps_distinct]]).

</details>

