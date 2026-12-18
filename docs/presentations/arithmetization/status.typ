#import "@preview/touying:0.7.4": *
#import "../template.typ": *
#import "diagrams.typ": *
#import "notation.typ": *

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
