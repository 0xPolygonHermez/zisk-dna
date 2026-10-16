# AGENTS.md

Guidance for coding agents working on PIL Lean. See `README.md` for what the project is.

## Checks

Run this before finishing a change; CI (`.github/workflows/ci.yml`) runs the same.

```sh
lake build --wfail   # warnings fail, including `sorry`
```

- `PilLean/Axioms.lean` pins the axioms of the framework's main theorems with `#guard_msgs`. If a
  theorem there starts to depend on `sorryAx` or a new axiom, the build fails: fix the proof,
  never the expected message. ZisK and the examples rely on `--wfail` to catch a `sorry`.
- A statement may be left as `sorry` while work is in progress, but not on `main`.
- To try a statement without touching the repo, write a scratch file outside it and run
  `lake env lean <file>`.

## Layering

Three libraries, and imports go one way: `PilLean` → `Zisk`, and `PilLean` → `Examples`. The
framework never imports ZisK or the examples, and ZisK never imports the examples.

Within `PilLean`: `IR` → `Semantics` → `Security` → `Std`.

- `IR/`: AIRs as data. No field: constants are integers. Nothing about proofs.
- `Semantics/`: what the verifier checks: evaluation, interactions, balance, `System.Accepts`.
  It never mentions channels.
- `Security/`: what a proof adds: channels (`Channel.lean`), soundness of one AIR (`Air.lean`)
  and of an ordered system (`System.lean`).
- `Std/`: the PIL std library helpers, and the range table with its proof. `Utils/`: arithmetic
  lemmas.

`Zisk/` is the goal: ZisK's buses, AIRs and system (namespace `Zisk`). Its AIRs follow ZisK's PIL,
quoted in each file's docstring, and may deviate from it where a variant is more efficient or
easier to verify: say so in the docstring, and why.

`Examples/` are small and self-contained, one feature of the framework each (namespace
`Examples.<Name>`). They double as tests of the framework.

Code outside `PilLean` sits outside its namespace: start each file with `open PilLean`.

## Vocabulary

Use these words consistently, in code and docstrings.

- A *bus term* (`BusTerm`, syntax) evaluates on a row to an *interaction* (`Interaction`, values):
  bus, multiplicity `mult`, message.
- *Pull* and *push* are decided by the value of `mult`, not by the PIL keyword: a pull has
  `mult = -1`; any other non-zero multiplicity is a push.
- A `Channel` has one `Predicate`. Its `toRaw` gives a pull the predicate as a *guarantee* and
  obliges a push to establish it as a *requirement* (`RawChannel.Guarantees`, `Requirements`).
- In a `FormalAir`: `guaranteeBuses` is R_k, the buses whose guarantees the proof uses;
  `requirementBuses` is Q_k, the buses where its requirements may depend on guarantees;
  `stateBuses` are buses in both, justified by `rank_lt`.

## Adding an AIR

1. Define it in `Zisk/Airs/<Name>.lean`, or in its example's folder, quoting its PIL. Name the
   columns with small `def`s (`a i`, `cout i`, …) rather than raw indices.
2. Give each bus it uses a `Channel`, or reuse one, in a file of its own if several AIRs share it.
3. Prove `<name>Air_soundness` for *every* channel assignment that gives its buses their meaning
   (hypotheses like `h_op : channels OPERATION_BUS_ID = operation.toRaw`). Use
   `Air.soundness_of_rows` when the argument is per row.
4. Wrap it in a `FormalAir` with the smallest R_k and Q_k the proof allows. Leaving a bus out of
   Q_k means proving `requirementBuses_complete`: its requirements hold from the constraints alone.
5. Add it to its system (`Zisk/System.lean`, `Examples/<Name>/System.lean`), then repair the
   `…_ordered` theorem and the `arity` field. Providers come before the AIRs that rely on them.

## Style

- Every definition and theorem has a docstring: full sentences, stating what it means rather than
  how it is proved. Module docstrings explain the idea of the file.
- Inside long proofs, short `--` comments name the steps (`-- the range guarantees of the four
  chunks`). Match the comment density of the surrounding code.
- Use `omit [Fact p.Prime] … in` for instance variables a declaration does not use.
- `autoImplicit` is off: declare every variable.
- Code taken from Clean keeps its MIT notice in the module docstring.

## Lean pitfalls

- `simp` normalises numerals, `2 ^ 8` into `256`, so row facts such as
  `rowAt 256 i 0 = i` must be stated in the normalised form, or the AIR written with `N := 256`.
- Unfolding `Air.env` in `simp` hides `fibonacciSquareAir.N` and stops lemmas about
  `e.eval (air.env inst) i` from firing. Prefer small `rfl` lemmas for the environment's fields.
- `[MOD` is a token (Mathlib's `a ≡ b [MOD n]`): write `[ MODULE_BUS_ID]` with a space.
- A channel whose predicate iterates (`f^[255]`) must not be unfolded by `simp`, which unrolls
  the iteration until it hits the recursion limit. Give its arity a `rfl` lemma, and use its
  guarantee by applying it rather than by simplifying it (`fibonacciSq_correct`).
- Instance variables such as `[Fact p.Prime]` are included in every declaration that mentions `p`.
  Declare them after the definitions that do not need them, or use `omit … in`.
