# ZisK DNA: Formal Verification of ZisK

> [!CAUTION]
> This is work in progress, and it has not been audited. The model covers a simplified ZisK, so
> the proofs say nothing yet about the security of ZisK as it runs today: see [Status](#status)
> for what is left out. Definitions and statements may still change.

**ZisK DNA** is a machine-checked proof, in Lean 4, that ZisK's constraint system is sound: if the
verifier accepts a proof for a program, the program really ran to its end. The model covers a
simplified ZisK: the full structure of its argument, on a reduced set of AIRs.

The proof is built on **PIL Lean**, a framework for proving AIRs written in
[PIL](https://github.com/0xPolygonHermez/pil2-compiler) sound, which lives in this repository too
(`PilLean/`).

## The Result

Everything builds up to one theorem, in [`Zisk/Correct.lean`](Zisk/Correct.lean):

```lean
theorem ziskSystem_run (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hN_max : N ≤ MAX_STEPS)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (prog : Program) (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hN hM prog hprog).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hN hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ input : ℕ → ℕ, (∀ a, input a < 256) ∧ ∃ free : ℕ → ℕ × ℕ, ∃ n ≤ MAX_STEPS,
      (State.run (p := p) prog input free n).pc = (END_PC_ADDR : ZMod p) ∧
      (State.run (p := p) prog input free n).c = 0 ∧
      NoFail (p := p) prog input free n ∧ OutputsAgree prog publics input free n ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n,
        WritesOutput (p := p) prog input free k i (publicOutput publics i)
```

If the verifier holding the commitment of a valid program accepts the ZisK system, with Main
instances of `N` rows and Mem, InputData and RomData instances of `M` rows, then there are an
input and free values such that the program, run from its boot address on them and its data,
stops at `END_PC_ADDR` within `MAX_STEPS` steps without failing: it never halts on an error, runs
where the program has no instruction, or makes a computed jump from a result of `2³²` or more; and
the public outputs are exactly what it writes on the way. The input and the free values, the results of
`fcall`s, are the prover's, and the verifier never sees them. That holds however many segments the prover splits the run
into. The system is the same for every program (`ziskSystem_system`): the program reaches the
verifier only through the commitment of its ROM, made once per program in preprocessing. The field only needs room
for the row counts: Goldilocks meets `M · 2³⁹ + 2⁴⁰ < p` for `M ≤ 2²⁴`.

## The Framework

The verifier of a proof system only checks polynomial identities and bus balance. PIL Lean states
what an AIR is *meant* to establish, and proves that every witness the verifier accepts
establishes it.

1. **An AIR is data** (`IR/`): witness, fixed and cached columns, air values, polynomial
   constraints with row offsets, and bus terms (`proves` / `assumes`, once per row or once per
   instance). The IR does not depend on a field.
2. **Semantics** (`Semantics/`): an instance is a trace plus air values. Evaluated on a row, a bus
   term becomes an *interaction* `(bus, multiplicity, message)`. The verifier accepts a witness
   when every instance satisfies its constraints and every bus balances: every message has total
   multiplicity zero, with fewer interactions than the characteristic.
3. **Channels** (`Security/Channel.lean`): a proof gives each bus a meaning, a predicate on its
   messages. A pull (multiplicity exactly `-1`) is *guaranteed* the predicate; any other non-zero
   interaction is *required* to establish it. Balance then turns requirements into guarantees.
4. **Soundness of one AIR** (`Security/Air.lean`): every message has a *rank*, and on every
   instance whose constraints hold, each push meets its requirement from the guarantees of the
   AIR's interactions of lower rank; all its guarantees give its spec. The proof of an AIR never
   mentions other AIRs, only channels and what it needs of the rank.
5. **Soundness of a system** (`Security/System.lean`): local soundness and balance are not enough,
   since an AIR that pulls and pushes the same message is locally sound for any predicate. Ranks
   rule that out: a system whose rank meets what each of its AIRs needs is sound, by induction on
   the rank (`FormalSystem.soundness`). Some buses carry no predicate and are *counted* instead: each AIR
   declares what its instances push and pull there (its *ledger*), and soundness adds that, on
   every counted bus, the messages pushed are the messages pulled, up to order.
6. **Arguments on lists** (`Arguments/`): what counting on a balanced bus gives, with no AIR and
   no field: segments that form one chain, the offline memory check, a step clock that does not
   wrap around, and relays that resolve to what the roots hold.

## Building

Install Lean with [elan](https://github.com/leanprover/elan); the toolchain is pinned in
`lean-toolchain`. Then:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build also checks the trust base: [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and
[`PilLean/Axioms.lean`](PilLean/Axioms.lean) fail it if `ziskSystem_run`, `outputs_of_run` or
the framework's main theorems depend on anything but Lean's standard axioms, `sorry`'s included.

## The Website

[`docs/site`](docs/site) is a website that explains the proof: each page pairs plain prose with
the Lean statements it is about, and every declaration is one click away, with its docstring, its
statement, its proof and what it relies on. Its Explorer lists every module, with or without
proofs. You can check it [here](https://0xpolygonhermez.github.io/zisk-dna/). To serve it locally,
after `lake build`:

```sh
lake env lean --run docs/site/Extract.lean docs/site/data/decls.json
python3 docs/site/serve.py     # then open http://localhost:8000
```

## Reading the Code

[READING.md](READING.md) is a route through the code for anyone who wants to understand all of it.

## Auditing

[AUDITING.md](AUDITING.md) says what an audit has to read, the spec, in order of importance, and
what it can skip.

## Status

- `lake build` succeeds with no `sorry`; CI runs it on every push, with warnings as errors. The
  main theorems depend only on Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), which [`Zisk/Axioms.lean`](Zisk/Axioms.lean) and
  [`PilLean/Axioms.lean`](PilLean/Axioms.lean) check as part of the build.
- Modelled: a simplified Main (one instruction per row), the program ROM, the
  operations of Binary, BinaryAdd, BinaryExtension and Arith with their tables, memory through
  Mem (the RAM), InputData (the inputs), RomData (the program's read-only data, which the ROM's
  data rows tie to the program, with its read-write data written into the RAM), MemAlign and
  MemAlignByte with their tables, and continuations for Main, Mem, InputData and RomData.
- In progress: the link to RISC-V. `Zisk/RiscV/` covers RV64IM with `fence`, `ecall` and `ebreak`,
  and the bit manipulation of ZisK's default build (Zba, Zbb, Zbs, Zbkb), and agrees with ZisK's
  transpiler, instruction by instruction, on several thousand words tested against it. `riscv_run`
  proves that an accepted proof for the ZisK program ZisK's transpiler builds of the bytes of an ELF
  file (`elf2rom`, before its ROM optimizer) gives a run of the file's RISC-V program, on
  sail-riscv's model, that exits with the proof's public outputs, unless it does something ZisK and
  RISC-V disagree on, which [`Zisk/RiscV/README.md`](Zisk/RiscV/README.md) lists. One hypothesis, that ZisK's memory
  accesses stay in its regions, is still to be proved from the AIRs.
- Not modelled yet: Main's lanes, the proof values
  `enable_input_data` and `enable_rom_data`, and the precompiles. The AIRs are copied by hand from their PIL:
  there is no PIL front end. Bus balance is assumed, as LogUp would establish it, so the PIOP,
  the commitments and Fiat–Shamir are not modelled either.

## Toolchain and Dependencies

| Dependency | Pin | What for |
|---|---|---|
| [Lean4](https://github.com/leanprover/lean4) | `leanprover/lean4:v4.36.0` (`lean-toolchain`) | The Lean 4 theorem prover itself |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | `leanprover-community/mathlib4:v4.36.0` | Modular arithmetic and tactics the proofs use |
| [LeanRV64D](https://github.com/0xPolygonHermez/sail-riscv-zisk-lean) | `0xPolygonHermez/sail-riscv-zisk-lean:4a596b5` | [sail-riscv](https://github.com/riscv/sail-riscv), the official RISC-V model, generated to Lean on ZisK's profile |
| [RISCV](https://github.com/0xPolygonHermez/riscv-lean/tree/zisk-lean-4.36) | `0xPolygonHermez/riscv-lean:9d2c9fc` | [riscv-lean](https://github.com/opencompl/riscv-lean), the hand-polished RISC-V model, proven equivalent to the official one |
| [Sail](https://github.com/rems-project/lean-sail) | `rems-project/lean-sail:v10` | [Sail](https://github.com/rems-project/sail)'s Lean library, which the generated model imports |
| [ZisK](https://github.com/0xPolygonHermez/zisk/releases/tag/v1.5.0) | `0xPolygonHermez/zisk:v1.5.0` | Not a Lake dependency: the ZisK the model follows |

All the Lake dependencies are on the same Lean. Moving to another Lean means Mathlib's tag for it, sail-riscv-zisk-lean
rebuilt on it (see its README), and the riscv-lean fork with it.

## Credits

This work was motivated by [zisk-fv](https://github.com/eth-act/zisk-fv), a Lean 4 verification
of ZisK's zkVM circuit against the [Sail RISC-V specification](https://github.com/riscv/sail-riscv),
restricted to RV64IM: its soundness theorem gives, for every accepted step of the ZisK circuit it
models, the RISC-V step it corresponds to. It has already found bugs in ZisK v0.17.0. We thank its
authors.

[sp1-lean](https://github.com/succinctlabs/sp1-lean), Succinct's Lean work on SP1, which also
builds on sail-riscv in Lean, was a useful reference.

We also thank [Clean](https://github.com/Verified-zkEVM/clean) for inspiration and foundational
ideas.

## License

This repository is licensed under one of the following options:

- The Apache License, Version 2.0 (see [LICENSE-APACHE](LICENSE-APACHE) or
  http://www.apache.org/licenses/LICENSE-2.0)
- The MIT License (see [LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

You may choose either license at your discretion. The dependencies keep their own licenses.
