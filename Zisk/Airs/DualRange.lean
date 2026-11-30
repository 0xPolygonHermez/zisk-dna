import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.Buses

/-!
# Dual Ranges

A table of pairs `(a, b)` with `a` in `[min1, max1]` and `b` in `[min2, max2]`: one lookup checks two
small ranges at once.

Row `i` holds `A = min1 + i / COUNT_B` and `B = min2 + i mod COUNT_B`, with
`COUNT_B = max2 - min2 + 1`: every `A` repeated for every `B`. ZisK's
`precompiles/dma/pil/dual_range.pil`:

```pil
// DualByte: virtual DualRange(N: 0, min1: 0, max1: 255, min2: 0, max2: 255)
airtemplate DualRange(int N = 0, const int id, const int min1, const int max1, const int min2, const int max2 ) {
    // Number of elements in B
    const int COUNT_B = (max2 - min2 + 1);
    N = (max1 - min1 + 1) * COUNT_B;

    // Repeat each A element COUNT_B times so every A value pairs with every B value
    col fixed A = [min1:COUNT_B..max1:COUNT_B]...;
    col fixed B = [min2..max2]...;

    col witness multiplicity;
    lookup_proves(id, mul: multiplicity, expressions: [A, B]);
}
```
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- Messages `[a, b]` of a dual range: `a` in `[min1, max1]` and `b` in `[min2, max2]`. -/
def dualRange (min1 max1 min2 max2 : ℕ) : Channel (ZMod p) where
  name := "dual range"
  arity := 2
  Predicate _ v := min1 ≤ v[0].val ∧ v[0].val ≤ max1 ∧ min2 ≤ v[1].val ∧ v[1].val ≤ max2

/-- The pairs of bytes, ZisK's `DualByte`: `DualRange(id: DUAL_RANGE_BYTE_ID, min1: 0,
max1: P2_8 - 1, min2: 0, max2: P2_8 - 1)`. -/
abbrev dualByte : Channel (ZMod p) := dualRange 0 (2 ^ 8 - 1) 0 (2 ^ 8 - 1)

/-! ## Looking Up a Pair of Bytes -/

/-- `range_dual_byte(byte_a, byte_b, sel)`: `lookup_assumes(DUAL_RANGE_BYTE_ID, [byte_a, byte_b],
sel)`. -/
@[simp] def rangeDualByte (byteA byteB : Expr) (sel : Expr := 1) : BusTerm :=
  lookupAssumes DUAL_RANGE_BYTE_BUS_ID [byteA, byteB] sel

/-- What a lookup lets its AIR assume where its selector is 1: both are bytes. -/
lemma rangeDualByte_guarantees {channels : Channels (ZMod p)}
    (h_table : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) {a b sel : Expr}
    {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p} (hsel : sel.eval env i = 1)
    (g : ((rangeDualByte a b sel).eval env i).Guarantees (channels DUAL_RANGE_BYTE_BUS_ID)
      publics) :
    (a.eval env i).val < 2 ^ 8 ∧ (b.eval env i).val < 2 ^ 8 := by
  have := BusTerm.assumes_guarantees (t := rangeDualByte a b sel) h_table rfl
    (by simpa using hsel) rfl g
  simp [dualByte, dualRange] at this
  omega

/-- A lookup whose selector is 0 or 1 is a pull: it adds no requirement. -/
lemma rangeDualByte_requirements {channels : Channels (ZMod p)}
    (h_table : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) (a b sel : Expr)
    (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p}
    (hsel : sel.eval env i = 0 ∨ sel.eval env i = 1) :
    ((rangeDualByte a b sel).eval env i).Requirements (channels DUAL_RANGE_BYTE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := rangeDualByte a b sel) h_table rfl (by simpa using hsel)

/-! ## The Table -/

/-- `COUNT_B = max2 - min2 + 1`: the values of `B`. -/
def countB (min2 max2 : ℕ) : ℕ := max2 - min2 + 1

/-- `A[i] = min1 + i / COUNT_B`: `[min1:COUNT_B..max1:COUNT_B]`. -/
def dualA (min1 min2 max2 i : ℕ) : ℕ := min1 + i / countB min2 max2

/-- `B[i] = min2 + i mod COUNT_B`: `[min2..max2]...`. -/
def dualB (min2 max2 i : ℕ) : ℕ := min2 + i % countB min2 max2

/-- The table of a dual range on bus `busId`: row `i` holds `A[i]` and `B[i]`, every pair once. -/
def dualRangeAir (busId min1 max1 min2 max2 : ℕ) : Air where
  name := "DualRange"
  N := (max1 - min1 + 1) * countB min2 max2
  witness := ["multiplicity"]
  fixed := [{ name := "A", value := fun i => (dualA min1 min2 max2 i : ℤ) },
    { name := "B", value := fun i => (dualB min2 max2 i : ℤ) }]
  busTerms := [lookupProves busId [.fixed 0 0, .fixed 1 0] (.witness 0 0)]

/-- The table is sound in every system that gives its bus the dual range's meaning, if the ranges
are below `p`: row `i` pushes a pair in the ranges, whatever its multiplicity. -/
theorem dualRangeAir_soundness (busId min1 max1 min2 max2 : ℕ) (channels : Channels (ZMod p))
    (rank : Rank (ZMod p))
    (h_table : channels busId = (dualRange min1 max1 min2 max2).toRaw) (h1 : min1 ≤ max1)
    (h2 : min2 ≤ max2) (hp1 : max1 < p) (hp2 : max2 < p) :
    (dualRangeAir busId min1 max1 min2 max2).Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, dualRangeAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have hi' : i < (max1 - min1 + 1) * countB min2 max2 := hi
    have r : rowAt ((max1 - min1 + 1) * countB min2 max2) i 0 = i := rowAt_zero hi'
    have hc : 0 < countB min2 max2 := by unfold countB; omega
    -- the row's pair is in the ranges
    have ha : i / countB min2 max2 ≤ max1 - min1 :=
      Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi'))
    have hb : i % countB min2 max2 < countB min2 max2 := Nat.mod_lt _ hc
    have hb' : i % countB min2 max2 ≤ max2 - min2 := by unfold countB at hb ⊢; omega
    have va : (dualA min1 min2 max2 i : ZMod p).val = dualA min1 min2 max2 i :=
      val_natCast_of_lt (by unfold dualA; omega)
    have vb : (dualB min2 max2 i : ZMod p).val = dualB min2 max2 i :=
      val_natCast_of_lt (by unfold dualB; omega)
    simp [dualRange, Air.env, r, va, vb]
    unfold dualA dualB
    generalize i / countB min2 max2 = q at *
    generalize i % countB min2 max2 = q' at *
    omega
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, dualRangeAir] at hx
  · intros
    trivial

/-- The table of a dual range as a formal AIR of any system that gives its bus the dual range's
meaning. -/
def dualRangeFormal (busId min1 max1 min2 max2 : ℕ) (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_table : channels busId = (dualRange min1 max1 min2 max2).toRaw) (h1 : min1 ≤ max1)
    (h2 : min2 ≤ max2) (hp1 : max1 < p) (hp2 : max2 < p) : FormalAir (ZMod p) channels commitment where
  air := dualRangeAir busId min1 max1 min2 max2
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    dualRangeAir_soundness busId min1 max1 min2 max2 channels rank h_table h1 h2 hp1 hp2

end Zisk
