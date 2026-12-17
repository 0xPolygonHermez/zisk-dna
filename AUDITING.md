# Auditing

Lean checks every proof. CI builds with warnings as errors, so there is no `sorry`, and
`ziskSystem_run` depends only on Lean's three standard axioms. An audit does not need to read a
single proof. What Lean cannot check is whether the statement says what we mean: whether the
definitions it is built from describe ZisK, its verifier and its machine. That is the spec, and it
is where an audit should spend its time.

> [!IMPORTANT]
> A mistake in a proof makes the build fail. A mistake in the spec makes the build pass, and the
> theorem prove something else than what we mean. Audit the spec.

## What to Audit

In order of importance.

1. **The statement.** Read `ziskSystem_run` and ask whether its hypotheses are reasonable (the
   commitment of a valid program, a large enough field, row counts) and its conclusion is what we
   want (on some input, the run ends at `END_PC_ADDR`, and the public outputs are the ones it
   writes). Look out for vacuity:
   completeness is not proved, so nothing here shows that the system accepts an honest witness. If
   it accepted none, the theorem would hold and say nothing.
2. **The machine.** `State.step` and everything it uses, down to `opResult` and `opFlag`, define
   what “the program ran” means. They are an interpreter written for this proof, so compare them
   with ZisK's emulator, operation by operation.
3. **The AIRs.** Every AIR is copied by hand from ZisK's PIL: compare each one with its PIL, and
   each table's fixed columns with ZisK's generator. Each “Differences from ZisK” section of a
   docstring is a place where the theorem is about a variant of ZisK: decide whether the variant is
   acceptable. Check also what `ziskSystem` puts in `.system`: the list of AIRs, and the global
   terms that fix the start, the end, the memories' starts and the public outputs.
4. **The verifier.** `IR/` and `Semantics/` model PIL and what the verifier checks
   (`System.Accepts`). Two things are assumed rather than proved: that every bus balances, which
   LogUp and the PIOP establish in ZisK, and that each bus carries fewer than `p` interactions.
5. **Lean.** The kernel, Mathlib, and the axioms, which the build checks (see [Building](README.md#building)).

## What You Can Skip

- **Every proof**, including those in `Arguments/` and `Utils/`.
- **The method.** Channels, specs such as `MainSpec` or `OpSpec`, the fields of `FormalAir`, the
  ledgers of counted buses and the rank of the system are tools of the proof. The statement uses
  only `ziskSystem`'s `.system`, so they cannot change what is claimed: a wrong one makes some proof
  impossible, not the theorem false.
