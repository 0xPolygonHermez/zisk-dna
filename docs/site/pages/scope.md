# Scope and Deviations

[[Zisk.ziskSystem_run]] covers a simplified ZisK: the full structure of its argument, on a reduced set of AIRs. This page says what separates the model from ZisK as it runs today: what it leaves out, the gaps in the framework itself, and the places where the AIRs it does model differ from ZisK's on purpose.

## What the Model Leaves Out

| Area | In ZisK | In our model |
|---|---|---|
| Main | Several instructions per row (`lanes_x_row: 4`), registers (`a_src_reg`, `store_reg`, …), `store_pc`, `m32`, `is_precompiled` | One instruction per row; operands from immediates, memory or the previous result |
| Memory regions | RAM at `0xA000_0000` with `dual_mem` and lanes, `InputData` (free input, free reads for `fcall`s), `RomData` | The RAM at `0xA000_0000`, 512 MB, no dual mode or lanes; `InputData` at `0x1000_0000`, 2 GB, always enabled, without free reads; `RomData` at `0x9000_0000`, 128 MB, always enabled, without lanes |
| Mem details | Reads can share a step with the access before them | Every access needs a strictly later step |
| Variants | Read-only and write-only `MemAlignByte`, “Large” instances, `BinaryAddHi`, the lanes of `Binary` and `BinaryAdd`, `FrequentOps` virtual tables | Not modelled |
| Precompiles | `BigIntAdd`, `ArithEq` and `ArithEq384` (256-bit arithmetic, secp256k1, BN254), `TwistedEdwards`, `Keccakf`, `Sha256f`, `Poseidon` and `Poseidon2`, `Blake2` and `Blake3`, the DMA family, `JumpDest` (EVM) | None |

Of these, the memory regions matter most: a proof about a real program needs `RomData` as well as RAM and `InputData`. `InputData` holds the program's input, which the prover supplies: the theorem says the outputs are those of the run on some input, the one InputData's reads return. `RomData` holds the program's read-only data, tied to the program by the ROM's data rows, which the commitment binds with the instructions; they also write the program's read-write data into the RAM. The model asks the program's first instruction to make no memory access, as ZisK's BIOS's does not, since the data is written at the store of the first step. Two parts of `InputData` are still missing: free reads at its first word, which give a program the results of its `fcall`s, and the proof value `enable_input_data`, which lets a proof leave the region out.

## Gaps in the Framework

<div class="callout missing">

- **Hand-transcribed AIRs.** There is no PIL front end: each AIR is copied by hand from its PIL. A transcription mistake would make the theorem about the wrong AIR. [The Statement, Unfolded](#statement) lists what has to be compared.
- **Ideal commitments.** In ZisK, the ROM's columns are custom columns: a preprocessing step commits them once per program and hands the commitment to the verifier, and every proof opens it. The model has the cached columns and the opening check ([[PilLean.Air.Opens]]), but an ideal commitment: opening it gives exactly the columns it binds ([[PilLean.Commitment]]). A real commitment is binding only computationally.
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
