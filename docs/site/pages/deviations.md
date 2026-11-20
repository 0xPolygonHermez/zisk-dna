# Deviations and findings

The Lean AIRs follow ZisK's PIL, with a few deliberate differences. Each one is documented in its file under "Differences from ZisK", which this page collects. This page also records what the verification found in ZisK itself.

## Findings

<div class="callout trusted">

### The `last_step_bound` comment in Mem is wrong

ZisK's `mem.pil` range-checks `segment_last_step`, and its comment justifies the check with two facts, either of which is said to suffice:

1. every step a lane emits is a step Main used;
2. each segment hands on a step below the bound.

The first is false. MemAlign's word address and step are not range-checked, so ops that only feed each other on the memory bus can pull words at any step, and Mem must push those reads ([[PilLean.resolve]], [[Zisk.ziskSystem_resolve]]). The second fact still protects the log. That is how the proof argues: segments end below `2³⁸` ([[Zisk.MemLastStep]]), so no address repeats a step ([[PilLean.steps_distinct]]), and the reads at stray steps are dropped from the log without harm ([[Zisk.Mem.keptAccesses]]).

No exploit is known: the check itself is sound. But the comment names a reason that does not hold, and anyone who relies on that first reason to remove the range check would open the attack the check prevents. We recommend fixing the comment in ZisK.

</div>

<div class="callout">

### Arith's 32-bit remainders depend on how Binary encodes them

For a negative remainder in a 32-bit division, ZisK sends Binary the high limb `d[2] + 2¹⁶ d[3] + 0xFFFFFFFF`. A byte-wise comparison matches that only if the remainder's high half is 0. So Arith's soundness depends on how Binary encodes its operands, which the meaning of the operation bus does not say. Were the high limb not compared on 32 bits, `DIV_W(-7, 4)` could return `-(2³⁰ + 1)` with remainder `-3` and a high half of 1. Our Arith adds one constraint, `m32 · (a[2] + a[3] + d[2] + d[3]) = 0`, which an honest prover always satisfies. See [[Zisk.arithAir]].

</div>

<div class="callout">

### Hand-transcribed tables

The binary tables are transcribed from ZisK's generators, operation by operation ([[Zisk.binaryTable]], [[Zisk.extOut]]); the arithmetic table's rows are listed, and were checked against ZisK's generator outside Lean ([[Zisk.arithTableRows]]). A transcription mistake in a table would be a mismatch with ZisK, not a soundness bug in the proof, but it would make the theorem about a different table.

</div>

## Simplifications that make the model narrower

These change what is modelled rather than how. Each is covered in [What is missing](#missing).

- **One instruction per row.** Main has no lanes and no registers; operands come from immediates, memory or the previous result.
- **One memory region.** Word addresses from 0, without `base_address`, dual mode or lanes. `RomData` and `InputData` are not modelled.
- **No large variants.** `BinaryExtensionLarge`, the lanes of Binary and BinaryAdd, `BinaryAddHi` and the read-only and write-only MemAlignByte are not modelled.

## Differences from ZisK, AIR by AIR

Collected from the module docstrings.

{{differences}}
