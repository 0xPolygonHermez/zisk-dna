# Presentation

A talk that explains the whole verification of ZisK, from the question it answers down to how its
proof goes: what is proved, what you have to trust, how PIL Lean models AIRs and their soundness,
and how ZisK's AIRs compose into a proof that a program ran. It is written for an audience that
knows zkVMs but not necessarily Lean, and it should leave them able to read the code on their own.

It is one of three ways into the project, each for a different use:

- This talk, to understand the whole argument in one sitting.
- The [website](../site/README.md), to look things up: prose beside the Lean statements, and every
  declaration one click away.
- The reading guide in the [repository README](../../README.md#reading-the-code), to study the
  code itself, spec first and proofs after.

## Outline

The talk follows the order in which the facts become available, as the website does:

1. **The question and the answer.** What soundness of a zkVM means, and the final theorem,
   `ziskSystem_run`, read clause by clause.
2. **What you have to trust.** The AIRs as transcribed from PIL, the verifier (constraints and
   bus balance), the machine (`State.step`, `opResult`), and Lean.
3. **Modelling PIL.** An AIR is data; evaluating it; when the verifier accepts.
4. **Giving buses a meaning.** Channels, guarantees and requirements; soundness of one AIR; why
   local soundness and balance are not enough, and how an ordered system fixes it; counted buses.
5. **The ZisK system.** Its buses, its AIRs in order, and what each one proves, with Main, Binary
   and a table as examples.
6. **Arguments on lists.** Chains of segments by counting, the offline memory check, a clock that
   does not wrap around, and relays.
7. **Memory, end to end.** Mem's log, MemAlign and MemAlignByte as relays, and how every access of
   Main resolves to words Mem holds.
8. **From rows to a run.** The induction that makes every row of Main one step of the run, and the
   public outputs.
9. **Scope and next steps.** What the model leaves out, where it differs from ZisK on purpose, and
   what comes next.

## Files

- `main.typ`: the slides. This is the entry point.
- `template.typ`: the theme (colors, layouts, and the definition/theorem/proof boxes).
- `diagrams.typ`: the diagrams (bus flow, circular AIR, ZisK system), drawn with
  [fletcher](https://typst.app/universe/package/fletcher).

## Compiling

The slides are written in [Typst](https://typst.app) with the
[Touying](https://touying-typ.github.io) slide framework. You need Typst (`brew install typst`);
tested with 0.15.1. The first compile downloads the `touying`, `fletcher`, `codly` and
`codly-languages` packages, so it needs network access.

From this directory:

```sh
# PDF
typst compile main.typ main.pdf

# live preview: recompiles on every save
typst watch main.typ main.pdf
```

Fonts are Avenir Next (text) and Menlo (code), both shipped with macOS. On other systems Typst
falls back to a default font and prints a warning.
