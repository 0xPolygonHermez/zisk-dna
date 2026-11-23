# Scope and Deviations

[[Zisk.ziskSystem_run]] covers a simplified ZisK: the full structure of its argument, on a reduced set of AIRs. This page says what separates the model from ZisK as it runs today: what it leaves out, the gaps in the framework itself, and the places where the AIRs it does model differ from ZisK's on purpose.

## What the Model Leaves Out

| Area | In ZisK | In our model |
|---|---|---|
| Main | Several instructions per row (`lanes_x_row: 4`), registers (`a_src_reg`, `store_reg`, …), `store_pc`, `m32`, `is_precompiled` | One instruction per row; operands from immediates, memory or the previous result |
| Memory regions | RAM at `0xA000_0000` with `dual_mem` and lanes, `InputData` (free input), `RomData` | One region from address 0, 4 GB, no dual mode or lanes |
| Mem details | Reads can share a step with the access before them | Every access needs a strictly later step |
| Variants | Read-only and write-only `MemAlignByte`, “Large” instances, `BinaryAddHi`, the lanes of `Binary` and `BinaryAdd`, `FrequentOps` virtual tables | Not modelled |
| Precompiles | `BigIntAdd`, `ArithEq` and `ArithEq384` (256-bit arithmetic, secp256k1, BN254), `TwistedEdwards`, `Keccakf`, `Sha256f`, `Poseidon` and `Poseidon2`, `Blake2` and `Blake3`, the DMA family, `JumpDest` (EVM) | None |

Of these, the memory regions matter most: a proof about a real program needs `InputData` and `RomData` as well as RAM, and we model only one mutable region from address 0. `InputData` holds the program's input, which the prover supplies, so the model must say what the run may assume about it, and the theorem must say what the outputs are for that input. `RomData` holds the program's read-only data, so the model must tie its contents to the program, as the ROM does for the instructions.

## Gaps in the Framework

<div class="callout missing">

- **Hand-transcribed AIRs.** There is no PIL front end: each AIR is copied by hand from its PIL. A transcription mistake would make the theorem about the wrong AIR. [The Statement, Unfolded](#statement) lists what has to be compared.
- **No custom columns.** In ZisK, the ROM's columns are custom columns. The prover computes them from the program, commits to them once, and reuses that commitment for every proof of the same program, so the circuit does not depend on the program. Our IR only has fixed and witness columns, so the ROM's columns are fixed: the system is built for one program. Custom columns are mostly a prover optimisation. Modelling them as witness columns, bound to the program's commitment, should be enough.
- **Bus balance is assumed.** The PIOP (LogUp, the commitments, FRI, Fiat–Shamir) is not modelled; we take balance as what it gives us. That includes a bound: every bus carries fewer than `p` interactions. Without it, a message pulled `p` times with no push would balance, since `p · (−1) ≡ 0 (mod p)`. Real proofs are far too small for this, but nothing in the model checks it. We should remove the assumption, for instance by deriving it from bounds on the number of instances and rows.
- **Not modelled at all:** airgroups, proof values, global constraints, virtual tables, and completeness (that an honest prover can always produce an accepted proof).

</div>

## Differences from ZisK

The Lean AIRs follow ZisK's PIL, with a few deliberate differences: where a variant is simpler to verify, or where the framework needs it. Each one is documented in its file, under “Differences from ZisK”, with the reason for it.

### Hand-Transcribed Tables

The tables' fixed columns are written as Lean functions rather than copied from PIL. The binary tables transcribe ZisK's generators, operation by operation ([[Zisk.binaryTable]], [[Zisk.extOut]]). The arithmetic table's rows are listed instead, and were checked against ZisK's generator outside Lean ([[Zisk.arithTableRows]]). A transcription mistake in a table would not be a soundness bug in the proof. It would be a mismatch with ZisK, which makes the theorem about a different table.

### AIR by AIR

Collected from the module docstrings.

{{differences}}
