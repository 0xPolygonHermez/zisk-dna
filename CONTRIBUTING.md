# Contributing

Thank you for helping with ZisK Lean, the formal verification of ZisK. Contributions are welcome:
proofs, models of AIRs not yet covered, fixes to definitions, docstrings and the website's pages.

**Security issues are not contributions to open in public**: a vulnerability in ZisK, or a flaw in
the proof that could hide one, goes through [SECURITY.md](SECURITY.md).

## Before You Start

- [README.md](README.md) says what the proof is and what it covers, and its Status what is left.
- [The reading guide](docs/READING.md) is a route through the code.
- [AGENTS.md](AGENTS.md) holds the conventions every change follows, whoever writes it: the layering
  of the libraries, the vocabulary, how to add an AIR, and the style. It is written for coding
  agents, and it is the guide for people too.

For a large change, such as a new AIR or a change to the framework, open an issue first to agree on
the approach.

## Checks

Run what CI runs before opening a pull request:

```sh
lake build --wfail   # warnings fail, `sorry` included
lake env lean --run docs/site/Extract.lean docs/site/data/decls.json
python3 docs/site/check.py
```

- No `sorry` on `main`. A pull request may use one while it is a draft.
- `PilLean/Axioms.lean` and `Zisk/Axioms.lean` pin the axioms of the main theorems. If one of them
  starts to depend on something new, fix the proof: never change the expected message.
- When you rename or delete a declaration, fix the website's pages and the guides that cite it:
  `check.py` lists them.

## Pull Requests

- Keep a pull request to one change, and say in its description what it proves or changes, and
  why.
- A change that follows ZisK's code (its PIL, its transpiler) names the ZisK version or commit it
  follows.
- If the work finds a problem in ZisK, say so, and report it to ZisK; privately if it is a
  vulnerability.

## License

By contributing, you agree that your contributions are licensed under the same terms as the
repository: MIT or Apache-2.0, at the user's choice (see [LICENSE-MIT](LICENSE-MIT) and
[LICENSE-APACHE](LICENSE-APACHE)).
