# What is missing

[[Zisk.ziskSystem_run]] covers a simplified ZisK: the full structure of its argument, on a reduced set of AIRs. This page lists what separates it from ZisK as it runs today, and the gaps in the framework itself.

## In ZisK, not in the model

| Area | In ZisK | In our model |
|---|---|---|
| Main | Several instructions per row (`lanes_x_row: 4`), registers (`a_src_reg`, `store_reg`, …), `store_pc`, `m32`, `is_precompiled` | One instruction per row; operands from immediates, memory or the previous result |
| Memory regions | RAM at `0xA000_0000` with `dual_mem` and lanes, `InputData` (free input), `RomData` | One region from address 0, 4 GB, no dual mode or lanes |
| Mem details | Reads can share a step with the access before them | Every access needs a strictly later step |
| Variants | Read-only and write-only `MemAlignByte`, "Large" instances, `BinaryAddHi`, the lanes of `Binary` and `BinaryAdd`, `FrequentOps` virtual tables | Not modelled |
| Precompiles | `BigIntAdd`, `ArithEq` and `ArithEq384` (256-bit arithmetic, secp256k1, BN254), `TwistedEdwards`, `Keccakf`, `Sha256f`, `Poseidon` and `Poseidon2`, `Blake2` and `Blake3`, the DMA family, `JumpDest` (EVM) | None |

Some AIRs also deviate from ZisK on purpose, in padding and strict steps; see [Deviations and findings](#deviations).

## Gaps in the framework

<div class="callout missing">

- **Hand-transcribed AIRs.** There is no PIL front end: each AIR is copied by hand from its PIL. A transcription mistake would make the theorem about the wrong AIR. [The statement, unfolded](#statement) lists what has to be compared.
- **Bus balance is assumed.** The PIOP (LogUp, the commitments, FRI, Fiat–Shamir) is not modelled. "Every bus balances, with fewer than `p` interactions" is taken as what it gives.
- **Not modelled at all:** airgroups, proof values, global constraints, virtual tables, and completeness (that an honest prover can always produce an accepted proof).

</div>

## A suggested order

1. **Main's registers and lanes.** They change Main's semantics and the layout of the memory bus, so other work builds on them.
2. **ZisK's memory layout.** RAM, `InputData` and `RomData`, Mem's dual mode, and reads at a shared step.
3. **Precompiles, one at a time.** The DMA family relays on the memory bus like MemAlign, so [[PilLean.resolve]] should carry over.
4. **A PIL front end**, to close the transcription gap.
