# Deviations

The Lean AIRs follow ZisK's PIL, with a few deliberate differences: where a variant is simpler to verify, or where the framework needs it. Each one is documented in its file, under “Differences from ZisK”, with the reason for it. This page collects them, together with the simplifications that narrow the model and the parts of the AIRs that are transcribed rather than copied. What the model leaves out entirely is in [What is Missing](#missing).

## Simplifications That Make the Model Narrower

These change what is modelled rather than how.

- **One instruction per row.** Main has no lanes and no registers; operands come from immediates, memory or the previous result.
- **One memory region.** Word addresses from 0, without `base_address`, dual mode or lanes. `RomData` and `InputData` are not modelled.
- **No large variants.** `BinaryExtensionLarge`, the lanes of Binary and BinaryAdd, `BinaryAddHi` and the read-only and write-only MemAlignByte are not modelled.

## Hand-Transcribed Tables

The tables' fixed columns are written as Lean functions rather than copied from PIL. The binary tables transcribe ZisK's generators, operation by operation ([[Zisk.binaryTable]], [[Zisk.extOut]]). The arithmetic table's rows are listed instead, and were checked against ZisK's generator outside Lean ([[Zisk.arithTableRows]]). A transcription mistake in a table would not be a soundness bug in the proof. It would be a mismatch with ZisK, which makes the theorem about a different table.

## Differences from ZisK, AIR by AIR

Collected from the module docstrings.

{{differences}}
