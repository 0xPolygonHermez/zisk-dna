import Mathlib.Tactic.IntervalCases
import PilLean.Security.Air
import PilLean.Examples.Std.RangeTable
import PilLean.Examples.Std.Permutation
import PilLean.Examples.Utils.ZMod
import PilLean.Examples.FibonacciSq.Defs

/-!
# Module

The AIR that proves remainders: every row proves `[x, r]`, where `r` is the remainder of `x`
modulo the public `module`.

```
airtemplate Module(const int N = 2**8) {
    col fixed LN = [0...,1];
    col witness x;
    col witness qi[2], ri[2], di[2];

    range_check(qi[0], 0, 2**16 - 1);  range_check(qi[1], 0, 2**16 - 1);
    range_check(ri[0], 0, 2**16 - 1);  range_check(ri[1], 0, 2**15 - 1);
    range_check(di[0], 0, 2**16 - 1);  range_check(di[1], 0, 2**15 - 1);

    const expr q = qi[0] + 2**16 * qi[1];    // < 2^32
    const expr r = ri[0] + 2**16 * ri[1];    // < 2^31
    const expr d = di[0] + 2**16 * di[1];    // < 2^31

    x === q * module + r;
    module === r + d + 1;                  // r < module

    airval last_segment;
    last_segment * (1 - last_segment) === 0;

    permutation_proves(MODULE_ID, [x, r], sel: 1 - LN * last_segment);
}
```

The range checks make both equations hold on the values, since neither side reaches `p`:
`module = r + d + 1` stays below `2³²`, so `r < module`; and `q * module + r` stays below
`2⁶⁴ - 2³²`, so it is `x`, and `r` is its remainder (`rem_of_bounds`). This needs a field with
`p > 2⁶⁴ - 2³²`, such as Goldilocks. Nothing is assumed about `module`: the checks force
`1 ≤ module < 2³²`, and for any other value no row can be proved.
-/

namespace PilLean.Examples.FibonacciSq

open PilLean.Examples.Utils

open PilLean.Examples.Std

variable {p : ℕ}

/-- Messages `[x, r]` of the module bus: `r` is the remainder of `x` modulo the public
`module`. -/
def moduleChannel : Channel (ZMod p) where
  name := "module"
  arity := 2
  Predicate publics v := v[1].val = v[0].val % (publics MODULE).val

namespace ModuleAir

/-! Witness columns: `x` (0), `qi` (1, 2), `ri` (3, 4), `di` (5, 6). Fixed columns: `LN` (0).
Air values: `last_segment` (0). -/

def x : Expr := .witness 0 0
def qi (k : ℕ) : Expr := .witness (1 + k) 0
def ri (k : ℕ) : Expr := .witness (3 + k) 0
def di (k : ℕ) : Expr := .witness (5 + k) 0
/-- `col fixed LN = [0...,1]`: 1 on the last row only. -/
def LN : Expr := .fixed 0 0
def lastSegment : Expr := .airval 0
def module : Expr := .pub MODULE

/-- `lo + 2**16 * hi` -/
def chunks (lo hi : Expr) : Expr := .add lo (.mul (.const (2 ^ 16)) hi)

def q : Expr := chunks (qi 0) (qi 1)
def r : Expr := chunks (ri 0) (ri 1)
def d : Expr := chunks (di 0) (di 1)

/-- `permutation_proves(MODULE_ID, [x, r], sel: 1 - LN * last_segment)` -/
def proveRem : BusTerm :=
  permutationProves MODULE_BUS_ID [x, r] (.sub (.const 1) (.mul LN lastSegment))

end ModuleAir

open ModuleAir in
def moduleAir : Air where
  name := "Module"
  N := 2 ^ 8
  witness := ["x", "qi[0]", "qi[1]", "ri[0]", "ri[1]", "di[0]", "di[1]"]
  fixed := [{ name := "LN", value := fun i => if i = 2 ^ 8 - 1 then 1 else 0 }]
  airvals := ["last_segment"]
  constraints := [
    .sub (.mul lastSegment (.sub (.const 1) lastSegment)) (.const 0),
    .sub x (.add (.mul q module) r),
    .sub module (.add (.add r d) (.const 1)) ]
  busTerms := [
    rangeCheck (qi 0) 0 (2 ^ 16 - 1), rangeCheck (qi 1) 0 (2 ^ 16 - 1),
    rangeCheck (ri 0) 0 (2 ^ 16 - 1), rangeCheck (ri 1) 0 (2 ^ 15 - 1),
    rangeCheck (di 0) 0 (2 ^ 16 - 1), rangeCheck (di 1) 0 (2 ^ 15 - 1),
    proveRem ]

variable [Fact p.Prime] [Fact (2 ^ 64 - 2 ^ 32 < p)]

/-- Module is sound in every system that gives the module bus and the 16- and 15-bit range buses
their meanings: every remainder it proves is the remainder of its `x`. -/
theorem moduleAir_soundness (channels : Channels (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h15 : channels (rangeBusId 0 (2 ^ 15 - 1)) = (rangeChannel 0 (2 ^ 15 - 1)).toRaw) :
    moduleAir.Soundness channels [rangeBusId 0 (2 ^ 16 - 1), rangeBusId 0 (2 ^ 15 - 1)]
      fun _ => True := by
  open ModuleAir in
  have hp := (Fact.out : 2 ^ 64 - 2 ^ 32 < p)
  apply Air.soundness_of_rows
  · intro inst hc hg i hi y hy
    have r0 : rowAt (2 ^ 8) i 0 = i := rowAt_zero hi
    have r0' : rowAt 256 i 0 = i := rowAt_zero hi
    -- the row's constraints: `x = q * module + r` and `module = r + d + 1`
    have hrow : ∀ e ∈ moduleAir.constraints, e.eval (moduleAir.env inst) i = 0 :=
      fun e he => hc e he i hi
    simp only [moduleAir, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hrow
    obtain ⟨-, ex, em⟩ := hrow
    simp only [Expr.eval, Air.env, x, q, r, d, qi, ri, di, chunks, module, r0, Nat.reduceAdd,
      Int.cast_pow, Int.cast_ofNat, Int.cast_one, sub_eq_zero] at ex em
    -- the chunk checks: 16-bit columns 1, 2, 3, 5 and 15-bit columns 4, 6
    have g16 (c : ℕ) (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 5) : (inst.witness c i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees h16 (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (.witness c 0) 0 (2 ^ 16 - 1))
        (by rcases hc with rfl | rfl | rfl | rfl <;> simp [Air.rowTerms, moduleAir, qi, ri, di])
        (by simp) hi)
      simp [Air.env, rowAt_zero hi] at g
      omega
    have g15 (c : ℕ) (hc : c = 4 ∨ c = 6) : (inst.witness c i).val < 2 ^ 15 := by
      have g := rangeCheck_guarantees h15 (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (.witness c 0) 0 (2 ^ 15 - 1))
        (by rcases hc with rfl | rfl <;> simp [Air.rowTerms, moduleAir, ri, di])
        (by simp) hi)
      simp [Air.env, rowAt_zero hi] at g
      omega
    -- the chunks recombine without wrapping: `q < 2³²`, `r, d < 2³¹`
    have vq := val_lo_hi (B := 2 ^ 16) (by omega) (g16 1 (by omega)) (g16 2 (by omega))
    have vr := val_lo_hi (B := 2 ^ 15) (by omega) (g16 3 (by omega)) (g15 4 (by omega))
    have vd := val_lo_hi (B := 2 ^ 15) (by omega) (g16 5 (by omega)) (g15 6 (by omega))
    have hrem := rem_of_bounds (R := 2 ^ 31) (D := 2 ^ 31) (Q := 2 ^ 32) ex em
      (by rw [vr]; have := g16 3 (by omega); have := g15 4 (by omega); omega)
      (by rw [vd]; have := g16 5 (by omega); have := g15 6 (by omega); omega)
      (by rw [vq]; have := g16 1 (by omega); have := g16 2 (by omega); omega)
      (by omega) (by omega)
    simp [Air.rowInteractions, Air.rowTerms, moduleAir, proveRem] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the range checks are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h16 _ _ _)
    any_goals (exact rangeCheck_requirements h15 _ _ _)
    -- the remainder: its requirement is `rem_of_bounds`, whatever the selector
    show Interaction.Requirements (channels MODULE_BUS_ID) _ _
    rw [h_mod]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, moduleChannel, Interaction.msgVector, Expr.eval, Air.env,
      x, r, ri, chunks, r0']
    norm_num at hrem ⊢
    exact hrem.2
  · intro inst _ _ y hy
    simp [Air.instanceInteractions, Air.instanceTerms, moduleAir, ModuleAir.proveRem] at hy
  · intros
    trivial

/-- Module relies on the two range buses, and adds requirements to the module bus only: its range
checks are pulls. -/
def moduleFormal (channels : Channels (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h16 : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h15 : channels (rangeBusId 0 (2 ^ 15 - 1)) = (rangeChannel 0 (2 ^ 15 - 1)).toRaw) :
    FormalAir (ZMod p) channels where
  air := moduleAir
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), rangeBusId 0 (2 ^ 15 - 1)]
  soundness := moduleAir_soundness channels h_mod h16 h15
  -- a space after `[`: `[MOD` starts Mathlib's `a ≡ b [MOD n]` notation
  requirementBuses := [ MODULE_BUS_ID]
  requirementBuses_complete := by
    intro inst _ y hy hbus
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hy
    rcases hy with ⟨i, _, hy⟩ | hy
    · simp [Air.rowInteractions, Air.rowTerms, moduleAir, ModuleAir.proveRem] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (exact rangeCheck_requirements h16 _ _ _)
      any_goals (exact rangeCheck_requirements h15 _ _ _)
      simp [BusTerm.eval] at hbus
    · simp [Air.instanceInteractions, Air.instanceTerms, moduleAir, ModuleAir.proveRem] at hy

end PilLean.Examples.FibonacciSq
