# Presentations

Two talks on the verification of ZisK, for an audience that knows zkVMs but not necessarily Lean.
Each should leave its audience able to read its part of the code on their own.

- **[`arithmetization/`](arithmetization): Formal Verification of AIR Systems.** The whole verification of ZisK's machine,
  from the question it answers down to how its proof goes: what is proved, what you have to trust,
  how PIL Lean models AIRs and their soundness, and how ZisK's AIRs compose into a proof that a
  program ran (`ziskSystem_run`).
- **[`riscv/`](riscv): From an Accepted Proof to a RISC-V Run.** What a proof says about the RISC-V
  program the user wrote (`riscv_run`): Sail's RISC-V model, the simulation of a RISC-V run by
  ZisK's, the transpiler from an ELF file, and where ZisK and RISC-V differ. It stands on its own:
  it uses `ziskSystem_run`, ZisK's theorem about its own machine, as a black box.

They are one of three ways into the project, each for a different use:

- These talks, to understand the argument in one sitting.
- The [website](../site/README.md), to look things up: prose beside the Lean statements, and every
  declaration one click away.
- The [reading guide](../READING.md), to study the code itself, spec first and proofs after.

## Formal Verification of AIR Systems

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

## From an Accepted Proof to a RISC-V Run

It follows `Zisk/RiscV/README.md`, which has the details:

1. **The question.** What a proof should tell the author of a RISC-V program, and `riscv_run`,
   read clause by clause.
2. **What you have to trust.** Sail's model with ZisK's profile, the machine around it
   (`Zisk/RiscV/Machine.lean`), `elf2rom`, `Breaks`, and the axioms pinned by `Zisk/Axioms.lean`.
3. **Two machines.** Sail's model as a program of effects and the machine that answers them,
   where a run starts and ends, ZisK's machine and BIOS, and `Related`.
4. **The simulation.** The start, one step of every kind of instruction (`step_related`), the
   failures (`step_failure`), the exits, and the induction that closes the argument
   (`simulate_spec`, `riscv_run_of_translates`).
5. **One instruction up close.** Walking Sail's decoder, the values (`opResult_sailRFun`), `jalr`
   and the bound of `2³²`, loads, stores and the free input.
6. **The transpiler.** What it emits, what a transpilation is (`Translates`), from the bytes of an
   ELF file (`elf2rom_ok`), and how ours differs from ZisK's.
7. **Where ZisK and RISC-V differ.** The four ways to handle a difference, the twelve differences,
   and what ZisK could change.
8. **Status and next steps.**

## Files

- `template.typ`: the theme both talks share (colors, layouts, and the definition/theorem/proof
  boxes).
- `<talk>/slides.typ`: a talk's entry point. It sets the theme up, holds the title and the
  roadmap, and includes the other files of its folder, one per section, in order.
- `arithmetization/notation.typ`: the notation its sections share (`pub`, the brackets ⟦e⟧).
- `<talk>/diagrams.typ`: a talk's diagrams, drawn with
  [fletcher](https://typst.app/universe/package/fletcher).

A file of slides imports what it uses itself (`touying`, `../template.typ`, `diagrams.typ`), so a
talk can be split into files however it reads best.

## Compiling

The slides are written in [Typst](https://typst.app) with the
[Touying](https://touying-typ.github.io) slide framework. You need Typst (`brew install typst`);
tested with 0.15.1. The first compile downloads the `touying`, `fletcher`, `codly` and
`codly-languages` packages, so it needs network access.

From this directory:

```sh
# both talks, as arithmetization/slides.pdf and riscv/slides.pdf
make

# one talk
make riscv

# live preview: recompiles on every save
make watch-riscv
```

The theme sits outside each talk's folder, so Typst has to be run from this directory with
`--root .`, which the Makefile does: `typst compile --root . riscv/slides.typ riscv/slides.pdf`.

The fonts are Avenir Next (text) and Menlo (code), both shipped with macOS. Elsewhere the Makefile
uses DejaVu Sans and DejaVu Sans Mono instead, which are wider: a slide written to fit Avenir may
overflow, and Touying then warns. Choose others with `make TEXT_FONT=… CODE_FONT=…`, or, calling
Typst directly, `--input text-font=… --input code-font=…`.
