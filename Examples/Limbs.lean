import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import PilLean.Std.Lookup
import PilLean.Std.RangeTable
import PilLean.Utils.ZMod

/-!
# Limbs

From equations in the field to equations on numbers: a 32-bit addition in two 16-bit limbs.

```pil
airtemplate Add32(const int N = 2**4) {
    col witness a[2], b[2], c[2], carry[2], mul;     // limbs: x = x[0] + 2**16 * x[1]

    range_check(c[0], 0, 2**16 - 1);
    range_check(c[1], 0, 2**16 - 1);
    carry[0] * (1 - carry[0]) === 0;
    carry[1] * (1 - carry[1]) === 0;

    a[0] + b[0] === c[0] + 2**16 * carry[0];
    a[1] + b[1] + carry[0] === c[1] + 2**16 * carry[1];

    lookup_proves(ADD_ID, [a[0], a[1], b[0], b[1], c[0], c[1]], mul);
}
```

The verifier checks equations in `ZMod p`, but what the bus promises is about numbers: `c` is
`(a + b) mod 2³²` (`addChannel`). The bridge is size: if both sides of an equation are numbers
below `p`, equal in the field means equal as numbers (`natCast_inj`). With 16-bit limbs and
boolean carries, both sides of each limb equation stay below `2¹⁷`, so for `p > 2¹⁷` they hold on
numbers, and the carries chain them into the 32-bit sum (`add32`). That is why ZisK splits every
value into chunks and range-checks them, and why it assumes `p > 2³⁶`: a 32-bit value would not
fit a lookup table, and a 64-bit sum would not stay below `p`.

The operands are not checked here: the bus promises the sum only for operands whose limbs are
16-bit, as ZisK's operation bus does for 32-bit limbs. The result is checked, and it must be.
`Unchecked` is the same AIR without the two range checks. Its row `a = b = 0`, `carry = [1, 0]`,
`c = [-2¹⁶, 1]` satisfies every constraint, and `c` is even right in the field:
`-2¹⁶ + 2¹⁶ · 1 = 0`. But `c[0]` is `p - 2¹⁶`, not a 16-bit limb, so the push is false:
`Unchecked` is sound for no rank (`uncheckedAir_not_sound`).

`Add32`'s push relies on the guarantees of its range checks, so it needs the ranges below its
additions (`Add32Ranks`), as ZisK's BinaryAdd does.
-/

namespace Examples.Limbs

open PilLean

open PilLean.Std

open PilLean.Utils

/-- The bus ID of the addition bus. -/
def ADD_BUS_ID : ℕ := 1

variable {p : ℕ} [Fact p.Prime]

/-- The number with 16-bit limbs `x0` and `x1`: `x0 + 2¹⁶ · x1`, on values. -/
def limbs (x0 x1 : ZMod p) : ℕ := x0.val + 2 ^ 16 * x1.val

/-- Messages `[a0, a1, b0, b1, c0, c1]` of the addition bus: if `a` and `b` have 16-bit limbs, so
does `c`, and `c = (a + b) mod 2³²`. -/
def addChannel : Channel (ZMod p) where
  name := "add"
  arity := 6
  Predicate _ v := v[0].val < 2 ^ 16 → v[1].val < 2 ^ 16 → v[2].val < 2 ^ 16 →
    v[3].val < 2 ^ 16 → v[4].val < 2 ^ 16 ∧ v[5].val < 2 ^ 16 ∧
      limbs v[4] v[5] = (limbs v[0] v[1] + limbs v[2] v[3]) % 2 ^ 32

namespace Add32

/-! Witness columns: `a` (0, 1), `b` (2, 3), `c` (4, 5), `carry` (6, 7), `mul` (8). -/

def a (k : ℕ) : Expr := .witness k 0
def b (k : ℕ) : Expr := .witness (2 + k) 0
def c (k : ℕ) : Expr := .witness (4 + k) 0
def carry (k : ℕ) : Expr := .witness (6 + k) 0
def mul : Expr := .witness 8 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `a[0] + b[0] === c[0] + 2**16 * carry[0]` -/
def sum0 : Expr := a 0 + b 0 - (c 0 + .const (2 ^ 16) * carry 0)

/-- `a[1] + b[1] + carry[0] === c[1] + 2**16 * carry[1]` -/
def sum1 : Expr := a 1 + b 1 + carry 0 - (c 1 + .const (2 ^ 16) * carry 1)

/-- `lookup_proves(ADD_ID, [a[0], a[1], b[0], b[1], c[0], c[1]], mul)` -/
def proveAdd : BusTerm := lookupProves ADD_BUS_ID [a 0, a 1, b 0, b 1, c 0, c 1] mul

/-- The constraints, shared by both AIRs. -/
def constraints : List Expr := [boolean (carry 0), boolean (carry 1), sum0, sum1]

/-- The witness columns, shared by both AIRs. -/
def columns : List String := ["a[0]", "a[1]", "b[0]", "b[1]", "c[0]", "c[1]", "carry[0]",
  "carry[1]", "mul"]

end Add32

open Add32 in
/-- The AIR, with its result range-checked. -/
def add32Air : Air where
  name := "Add32"
  N := 16
  witness := columns
  constraints := constraints
  busTerms := [rangeCheck (c 0) 0 (2 ^ 16 - 1), rangeCheck (c 1) 0 (2 ^ 16 - 1), proveAdd]

open Add32 in
/-- The same AIR, without the range checks. -/
def uncheckedAir : Air where
  name := "Unchecked"
  N := 16
  witness := columns
  constraints := constraints
  busTerms := [proveAdd]

/-! ## From the Field to Numbers -/

/-- **The arithmetic of one row.** If the limb equations hold in the field, every limb is below
`2¹⁶` and the carries are boolean, then `c = (a + b) mod 2³²`, on numbers. -/
lemma add32 (hp : 2 ^ 17 < p) {a0 a1 b0 b1 c0 c1 k0 k1 : ZMod p}
    (hk0 : k0 = 0 ∨ k0 = 1) (hk1 : k1 = 0 ∨ k1 = 1)
    (e0 : a0 + b0 = c0 + 2 ^ 16 * k0) (e1 : a1 + b1 + k0 = c1 + 2 ^ 16 * k1)
    (ha0 : a0.val < 2 ^ 16) (ha1 : a1.val < 2 ^ 16) (hb0 : b0.val < 2 ^ 16)
    (hb1 : b1.val < 2 ^ 16) (hc0 : c0.val < 2 ^ 16) (hc1 : c1.val < 2 ^ 16) :
    limbs c0 c1 = (limbs a0 a1 + limbs b0 b1) % 2 ^ 32 := by
  have bk0 : k0.val ≤ 1 := by rcases hk0 with rfl | rfl <;> simp [ZMod.val_one]
  have bk1 : k1.val ≤ 1 := by rcases hk1 with rfl | rfl <;> simp [ZMod.val_one]
  -- every element is the image of its value
  have cast (x : ZMod p) : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  -- the limb equations hold on the values, since neither side reaches `2¹⁷`
  have n0 : a0.val + b0.val = c0.val + 2 ^ 16 * k0.val := by
    refine natCast_inj (p := p) (by omega) (by omega) ?_
    push_cast
    rw [← cast a0, ← cast b0, ← cast c0, ← cast k0]
    linear_combination e0
  have n1 : a1.val + b1.val + k0.val = c1.val + 2 ^ 16 * k1.val := by
    refine natCast_inj (p := p) (by omega) (by omega) ?_
    push_cast
    rw [← cast a1, ← cast b1, ← cast c1, ← cast k0, ← cast k1]
    linear_combination e1
  -- then `a + b = c + 2³² · carry[1]`, with `c < 2³²`
  simp only [limbs]
  omega

/-! ## Add32 -/

/-- What Add32 needs of the rank: the 16-bit ranges below the additions. -/
def Add32Ranks (rank : Rank (ZMod p)) : Prop :=
  ∀ m m', rank (rangeBusId 0 (2 ^ 16 - 1)) m < rank ADD_BUS_ID m'

open Add32 in
/-- The constraints of a row of Add32, on the row's values: boolean carries, and the two limb
equations. -/
lemma add32Air_row {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : add32Air.ConstraintsHold publics inst) {i : ℕ} (hi : i < add32Air.N) :
    let w := inst.witness
    (w 6 i = 0 ∨ w 6 i = 1) ∧ (w 7 i = 0 ∨ w 7 i = 1) ∧
      w 0 i + w 2 i = w 4 i + 2 ^ 16 * w 6 i ∧ w 1 i + w 3 i + w 6 i = w 5 i + 2 ^ 16 * w 7 i := by
  have hrow : ∀ e ∈ constraints, e.eval (add32Air.env publics inst) i = 0 :=
    fun e he => hc e he i hi
  simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hrow
  obtain ⟨k0, k1, e0, e1⟩ := hrow
  simp [boolean, sum0, sum1, a, b, c, carry, Air.env, rowAt_zero hi, sub_eq_zero] at k0 k1 e0 e1
  exact ⟨k0.imp_right Eq.symm, k1.imp_right Eq.symm, by linear_combination e0,
    by linear_combination e1⟩

open Add32 in
/-- Add32 is sound in every system that gives the addition bus and the 16-bit range bus their
meanings, for any rank that meets `Add32Ranks`. -/
theorem add32Air_soundness (hp : 2 ^ 17 < p) (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_add : channels ADD_BUS_ID = addChannel.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_rank : Add32Ranks rank) :
    add32Air.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro publics inst hc i hi x hx hg
    simp [Air.rowInteractions, Air.rowTerms, add32Air, proveAdd] at hx
    rcases hx with rfl | rfl | rfl
    -- the range checks are pulls, with no requirement
    any_goals (exact rangeCheck_requirements h_range _ _ _)
    -- the addition: the range guarantees of the two result limbs
    have range (j : ℕ) (hj : j < 2) : (inst.witness (4 + j) i).val < 2 ^ 16 := by
      have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
        (t := rangeCheck (c j) 0 (2 ^ 16 - 1))
        (by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Air.rowTerms, add32Air])
        hi (h_rank _ _))
      simp [Air.env, c, rowAt_zero hi] at g
      omega
    have r0 : (inst.witness 4 i).val < 2 ^ 16 := range 0 (by omega)
    have r1 : (inst.witness 5 i).val < 2 ^ 16 := range 1 (by omega)
    -- then its requirement is the arithmetic of `add32`
    obtain ⟨k0, k1, e0, e1⟩ := add32Air_row hc hi
    have r : rowAt 16 i 0 = i := rowAt_zero hi
    show Interaction.Requirements (channels ADD_BUS_ID) _ _
    rw [h_add]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, addChannel, Interaction.msgVector, a, b, c, Air.env, r]
    intro ha0 ha1 hb0 hb1
    exact ⟨r0, r1, add32 hp k0 k1 e0 e1 ha0 ha1 hb0 hb1 r0 r1⟩
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, add32Air, proveAdd] at hx
  · intros
    trivial

/-- Add32, as a formal AIR: it needs `Add32Ranks` of the rank. -/
def add32Formal (hp : 2 ^ 17 < p) (channels : Channels (ZMod p))
    (h_add : channels ADD_BUS_ID = addChannel.toRaw)
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw) :
    FormalAir (ZMod p) channels where
  air := add32Air
  ranks := Add32Ranks
  soundness rank h := add32Air_soundness hp channels rank h_add h_range h

/-! ## Without the Range Checks -/

/-- The bad row, on every row: `a = b = 0`, `carry = [1, 0]`, `c = [-2¹⁶, 1]`, `mul = 1`. -/
def badInst : Instance (ZMod p) where
  witness col _ := if col = 4 then -2 ^ 16 else if col = 5 ∨ col = 6 ∨ col = 8 then 1 else 0
  airval _ := 0
  cached _ _ := 0

/-- Unchecked is sound for no rank, over any field with `p > 2¹⁷`. The bad row satisfies every
constraint, and its push needs no guarantee, as it is the AIR's only interaction; but its `c[0]`
is `p - 2¹⁶`, not a 16-bit limb. -/
theorem uncheckedAir_not_sound (hp : 2 ^ 17 < p) (channels : Channels (ZMod p))
    (h_add : channels ADD_BUS_ID = addChannel.toRaw) (rank : Rank (ZMod p)) :
    ¬ uncheckedAir.Soundness channels rank fun _ _ => True := by
  intro sound
  have h1 : (1 : ZMod p) ≠ -1 := one_ne_neg_one (by omega)
  -- the bad row satisfies the constraints
  have hc : uncheckedAir.ConstraintsHold (fun _ => (0 : ZMod p)) badInst := by
    intro e he i _
    simp only [uncheckedAir, Add32.constraints, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      norm_num [Add32.boolean, Add32.sum0, Add32.sum1, Add32.a, Add32.b, Add32.c, Add32.carry,
        Air.env, badInst]
  have hx : Add32.proveAdd.eval (uncheckedAir.env (fun _ => (0 : ZMod p)) badInst) 0 ∈
      uncheckedAir.interactions (fun _ => (0 : ZMod p)) badInst :=
    uncheckedAir.mem_interactions_of_row badInst (by decide)
      (List.mem_map.2 ⟨Add32.proveAdd, by simp [Air.rowTerms, uncheckedAir, Add32.proveAdd], rfl⟩)
  -- every interaction is the push, with no guarantee
  have req := (sound _ _ hc (Air.opens_of_nil rfl _ _)).1 _ hx fun y hy _ => by
    obtain ⟨t, ht, ⟨-, i, _, rfl⟩ | ⟨hs, rfl⟩⟩ := Air.mem_interactions_terms hy
    · simp only [uncheckedAir, List.mem_singleton] at ht
      subst ht
      show Interaction.Guarantees (channels ADD_BUS_ID) _ _
      rw [h_add]
      intro _ hm
      simp [BusTerm.eval, BusKind.sign, Add32.proveAdd, Add32.mul, Air.env, badInst] at hm
      exact absurd hm h1
    · simp only [uncheckedAir, List.mem_singleton] at ht
      subst ht
      simp [Add32.proveAdd] at hs
  -- its requirement: `c[0] < 2¹⁶`, false
  rw [show (Add32.proveAdd.eval (uncheckedAir.env (fun _ => (0 : ZMod p)) badInst) 0).busId =
    ADD_BUS_ID from rfl, h_add] at req
  have := req (by simp [Interaction.SameSize, BusTerm.eval, Add32.proveAdd, Channel.toRaw,
      addChannel])
    (by simpa [BusTerm.eval, BusKind.sign, Add32.proveAdd, Add32.mul, Air.env, badInst] using h1)
    (by simp [BusTerm.eval, BusKind.sign, Add32.proveAdd, Add32.mul, Air.env, badInst])
  simp [Channel.toRaw, addChannel, Interaction.msgVector, BusTerm.eval, Add32.proveAdd, Add32.a,
    Add32.b, Add32.c, Air.env, badInst] at this
  -- `-2¹⁶` is `p - 2¹⁶`, at least `2¹⁶`
  have v : ((2 : ZMod p) ^ 16).val = 2 ^ 16 := by
    rw [show (2 : ZMod p) ^ 16 = ((2 ^ 16 : ℕ) : ZMod p) by norm_num]
    exact val_natCast_of_lt (by omega)
  have ne : (2 : ZMod p) ^ 16 ≠ 0 := fun h => by simp [h] at v
  rw [ZMod.neg_val, v] at this
  simp only [ne, ite_false] at this
  omega

end Examples.Limbs
