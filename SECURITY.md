# Security Policy

ZisK Lean is a machine-checked proof, in Lean 4, that ZisK's constraint system is sound: if
the verifier accepts a proof for a program, the program really ran. A proof like this is where
soundness bugs in ZisK are found, and where a flaw can hide one. We take reports of both seriously,
and we appreciate the work of researchers who disclose them responsibly.

## What to Report Privately

- **A vulnerability in ZisK that the proof reveals**: a statement the verifier accepts although it
  is false, a witness that satisfies the constraints without being a correct execution, or a
  disagreement between ZisK and RISC-V that a proof would attest to. Working through the proof is
  how such issues are found, and they affect ZisK as it runs today.
- **A flaw in the proof that could hide one**: a theorem that does not mean what its docstring and
  the guides say it means, a definition that does not match ZisK's PIL or transpiler where it
  claims to, a hypothesis that cannot hold, or a dependency on an axiom beyond the expected ones.

If you are unsure whether something is in scope, report it privately anyway.

## What to Report Publicly

Open a regular issue or pull request for anything with no security impact: a proof that could be
shorter, a docstring that reads badly, a broken link, a build problem.

## Reporting a Vulnerability

**Please do not report security vulnerabilities through public GitHub issues, pull requests or
discussions.**

Report them privately through GitHub instead:

1. Go to the [Security tab](https://github.com/0xPolygonHermez/zisk-lean/security) of this
   repository.
2. Click **Report a vulnerability**, or use
   [this link](https://github.com/0xPolygonHermez/zisk-lean/security/advisories/new) directly.

Only the reporter and the maintainers can see the report. A vulnerability in ZisK itself can also
be reported directly to ZisK, as its
[security policy](https://github.com/0xPolygonHermez/zisk/blob/main/SECURITY.md) explains.

If you cannot use GitHub, email the ZisK security team at
[security@silentsig.build](mailto:security@silentsig.build).

Please include as much of the following as you can:

- The commit SHA you looked at, and the declarations, files and lines involved.
- A description of the issue and its impact on ZisK.
- For a vulnerability in ZisK, a proof of concept: a program, input or witness that shows it. For a
  flaw in the proof, the statement that is wrong and why, ideally as a Lean snippet that builds
  against the repository.
- A suggested fix, if you have one.

## What to Expect

- We will acknowledge your report as soon as possible.
- We will send an initial assessment, including whether we consider it a vulnerability and how
  severe it is.
- We will keep you informed while we work on a fix, and tell you when it is released.

Once a fix is available, we publish a GitHub security advisory describing the issue, here or on
ZisK. We credit reporters in the advisory, unless they ask to remain anonymous. Please keep the
issue confidential until the advisory is published.

## Rewards

**There is no bug bounty programme.** Submitting a report does not entitle the reporter to a
payment. We recognise valid reports by crediting the reporter in the published security advisory.
