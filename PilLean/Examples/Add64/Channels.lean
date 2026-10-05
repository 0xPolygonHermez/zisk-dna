import Mathlib.Algebra.Field.ZMod
import PilLean.Security.System
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Add64.Operations

/-!
# 64-bit addition: buses and channels

A small system that proves 64-bit additions:

* the std range table for `[0, 2¹⁶ - 1]` (`PilLean.Examples.Std.rangeTableAir`), on its range
  bus `rangeBusId 0 (2¹⁶ - 1)`;
* `BinaryAdd`, which proves `OP_ADD` operations from 16-bit chunks (bus `OPERATION_BUS_ID`);
* `Consumer`, a stand-in for Main that assumes additions.

This file fixes the field, `ZMod p` for a prime `p > 2³⁶`, and what each bus means.
-/

namespace PilLean.Examples.Add64

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime]

/-- The number a pair of 32-bit limbs stands for. -/
def limbs (lo hi : ZMod p) : ℕ := lo.val + 2 ^ 32 * hi.val

/-- Operation messages `[op, a0, a1, b0, b1, c0, c1, flag, main_step, extended_arg, extra]`.
For `OP_ADD` with 32-bit operand limbs, the result is a pair of 32-bit limbs encoding the sum
modulo 2⁶⁴. -/
def operation : Channel (ZMod p) where
  name := "operation"
  arity := 11
  Guarantees v := v[0] = (OP_ADD : ZMod p) →
    v[1].val < 2 ^ 32 → v[2].val < 2 ^ 32 → v[3].val < 2 ^ 32 → v[4].val < 2 ^ 32 →
    v[5].val < 2 ^ 32 ∧ v[6].val < 2 ^ 32 ∧
      limbs v[5] v[6] = (limbs v[1] v[2] + limbs v[3] v[4]) % 2 ^ 64

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Guarantees _ := True

/-- Every range bus means its range (`withRanges`); the operation bus means `operation`. -/
def channel : ℕ → Channel (ZMod p) :=
  withRanges fun busId => if busId = OPERATION_BUS_ID then operation else unused

def channels : Channels (ZMod p) := fun bus => (channel bus).toRaw

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels, channel]

@[simp] theorem channels_operation : channels (p := p) OPERATION_BUS_ID = operation.toRaw := by
  simp [channels, channel, withRanges_of_lt _ (show OPERATION_BUS_ID < RANGE_BUS_ID_BASE by decide)]

@[simp] theorem rangeBusId_ne_operation (min max : ℕ) : rangeBusId min max ≠ OPERATION_BUS_ID :=
  rangeBusId_ne_of_lt (by decide) min max

@[simp] theorem operation_ne_rangeBusId (min max : ℕ) : OPERATION_BUS_ID ≠ rangeBusId min max :=
  (rangeBusId_ne_operation min max).symm

/-- A natural number below `p` is determined by its image in `ZMod p`. -/
theorem natCast_inj {m n : ℕ} (hm : m < p) (hn : n < p) (h : (m : ZMod p) = n) : m = n := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at h
  exact h

/-- The value of a natural number below `p`. -/
theorem val_natCast_of_lt {n : ℕ} (h : n < p) : (n : ZMod p).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- Two 16-bit chunks recombine to a 32-bit value without wrapping. -/
theorem val_chunks [Fact (2 ^ 36 < p)] {l h : ZMod p} (rl : l.val < 2 ^ 16)
    (rh : h.val < 2 ^ 16) : (h * 2 ^ 16 + l).val = h.val * 2 ^ 16 + l.val := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have e : h * 2 ^ 16 + l = ((h.val * 2 ^ 16 + l.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    norm_num
  rw [e, val_natCast_of_lt (by omega)]

/-- A boolean field element is `0` or `1`. -/
theorem val_le_one_of_bool {x : ZMod p} (h : x * (1 - x) = 0) : x.val ≤ 1 := by
  rcases mul_eq_zero.1 h with h | h
  · simp [h]
  · rw [sub_eq_zero] at h
    rw [← h, ZMod.val_one]

end PilLean.Examples.Add64
