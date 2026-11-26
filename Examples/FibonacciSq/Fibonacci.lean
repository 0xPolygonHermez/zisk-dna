import Examples.FibonacciSq.Defs
import Examples.FibonacciSq.Module
import PilLean.Std.Direct
import PilLean.Std.Fixed
import PilLean.Security.BusTerm

/-!
# FibonacciSquare

```pil
airtemplate FibonacciSquare(const int N = 2**8) {
    col fixed L1 = [1,0...];
    col witness a,b;

    // Inputs/Outputs, as air values
    airval a_first, b_first, b_last;
    L1 * (a - a_first) === 0;
    L1 * (b - b_first) === 0;
    L1' * (b - b_last) === 0;

    (a' - b) * (1 - L1') === 0;

    permutation_assumes(MODULE_ID, [a*a + b*b, b'], 1 - L1');
    direct_update_proves(IO_ID, [a_first, b_first, b_last]);
}
```

Row `i + 1` holds `(b, (a² + b²) mod module)` of row `i`, starting from `(a_first, b_first)` on
row 0, and `b_last` is `b` on the last row. The squares are taken in the field, and the remainder
comes from the module bus. Once per instance, the AIR pushes `[a_first, b_first, b_last]` on the
input/output bus; the system pulls `[in1, in2, out]` from it with a global term, which ties the air
values to the public inputs.
-/

namespace Examples.FibonacciSq

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- One step: `(a, b)` becomes `(b, (a² + b²) mod m)`, the squares taken in the field. -/
def fibStep (m : ZMod p) (s : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (s.2, ((s.1 * s.1 + s.2 * s.2).val % m.val : ℕ))

/-- Messages `[x, y, z]` of the input/output bus: `z` is `b` after `255` steps from `(x, y)`,
modulo the public `module`. -/
def ioChannel : Channel (ZMod p) where
  name := "io"
  arity := 3
  Predicate publics v := v[2] = ((fibStep (publics MODULE))^[255] (v[0], v[1])).2

/-- The arity of the input/output bus, without unfolding its meaning: `simp` would otherwise
expand the `255` steps one by one. -/
@[simp] lemma ioChannel_arity : (ioChannel (p := p)).arity = 3 := rfl

namespace FibonacciSquare

/-! Witness columns: `a` (0), `b` (1). Fixed columns: `L1` (0). Air values: `a_first` (0),
`b_first` (1), `b_last` (2). -/

def a : Expr := .witness 0 0
def b : Expr := .witness 1 0
/-- `a'`, `b'`: the next row. -/
def a' : Expr := .witness 0 1
def b' : Expr := .witness 1 1
/-- `col fixed L1 = [1,0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `L1'`: 1 on the last row only. -/
def L1' : Expr := .fixed 0 1
def aFirst : Expr := .airval 0
def bFirst : Expr := .airval 1
def bLast : Expr := .airval 2

/-- `permutation_assumes(MODULE_ID, [a*a + b*b, b'], 1 - L1')` -/
def pullRem : BusTerm :=
  permutationAssumes MODULE_BUS_ID [.add (.mul a a) (.mul b b), b'] (.sub (.const 1) L1')

/-- `direct_update_proves(IO_ID, [a_first, b_first, b_last])` -/
def pushIO : BusTerm :=
  directUpdateProves IO_BUS_ID [aFirst, bFirst, bLast]

end FibonacciSquare

open FibonacciSquare in
def fibonacciSquareAir : Air where
  name := "FibonacciSquare"
  N := 256  -- `2**8`
  witness := ["a", "b"]
  fixed := [firstRow]
  airvals := ["a_first", "b_first", "b_last"]
  constraints := [
    .sub (.mul L1 (.sub a aFirst)) (.const 0),
    .sub (.mul L1 (.sub b bFirst)) (.const 0),
    .sub (.mul L1' (.sub b bLast)) (.const 0),
    .sub (.mul (.sub a' b) (.sub (.const 1) L1')) (.const 0) ]
  busTerms := [pullRem, pushIO]

namespace FibonacciSquare

variable [Fact p.Prime] {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {i : ℕ}

omit [Fact p.Prime] in
lemma hL1 : fibonacciSquareAir.fixed[0]? = some firstRow := rfl
omit [Fact p.Prime] in
lemma hN : fibonacciSquareAir.N = 256 := rfl

/-- The pull is a pull or nothing: its selector `1 - L1'` is 1 or 0, so it adds no
requirement. -/
lemma pullRem_requirements {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw) (hi : i < fibonacciSquareAir.N) :
    (pullRem.eval (fibonacciSquareAir.env publics inst) i).Requirements (channels MODULE_BUS_ID)
      publics :=
  BusTerm.assumes_requirements h_mod rfl
    (by rw [pullRem, permutationAssumes, Expr.eval_sub', L1', eval_firstRow_next hL1 hi]
        split <;> simp)

/-- The guarantee of the pull on a row other than the last: the next row's `b` is the remainder
of `a² + b²`. -/
lemma pullRem_guarantees {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw) (hi : i + 1 < fibonacciSquareAir.N)
    (g : (pullRem.eval (fibonacciSquareAir.env publics inst) i).Guarantees (channels MODULE_BUS_ID)
      publics) :
    inst.witness 1 (i + 1) =
      (fibStep (publics MODULE) (inst.witness 0 i, inst.witness 1 i)).2 := by
  have hi' : i < fibonacciSquareAir.N := by omega
  have g := BusTerm.assumes_guarantees h_mod rfl
    (by rw [pullRem, permutationAssumes, Expr.eval_sub', L1', eval_firstRow_next hL1 hi']
        simp [hN, show i ≠ 255 by rw [hN] at hi; omega]) rfl g
  simp [moduleChannel, pullRem, a, b, b', Air.eval_witness_cur _ _ hi',
    Air.eval_witness_next _ _ hi] at g
  show inst.witness 1 (i + 1) = (((inst.witness 0 i * inst.witness 0 i +
    inst.witness 1 i * inst.witness 1 i).val % (publics MODULE).val : ℕ) : ZMod p)
  rw [← g, ZMod.natCast_zmod_val]

/-- Every row holds the step it is at: row `i` is `(a, b)` after `i` steps from
`(a_first, b_first)`. -/
lemma fib_rows {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (hc : fibonacciSquareAir.ConstraintsHold publics inst) {sel : Interaction (ZMod p) → Prop}
    (hg : fibonacciSquareAir.Guarantees channels publics inst sel)
    (hsel : ∀ y, y.busId = MODULE_BUS_ID → sel y) :
    ∀ i < 256, (inst.witness 0 i, inst.witness 1 i) =
      (fibStep (publics MODULE))^[i] (inst.airval 0, inst.airval 1) := by
  intro i
  induction i with
  | zero =>
    -- row 0 holds the inputs
    intro h0
    have h0' : 0 < fibonacciSquareAir.N := by rw [hN]; omega
    have e1 := hc (.sub (.mul L1 (.sub a aFirst)) (.const 0)) (by simp [fibonacciSquareAir]) 0 h0'
    have e2 := hc (.sub (.mul L1 (.sub b bFirst)) (.const 0)) (by simp [fibonacciSquareAir]) 0 h0'
    simp [L1, a, b, aFirst, bFirst, firstRow_fixed hL1, rowAt_zero h0', sub_eq_zero] at e1 e2
    simp [e1, e2]
  | succ i ih =>
    intro hi
    have hi' : i + 1 < fibonacciSquareAir.N := by rw [hN]; omega
    -- `a` on the next row is `b`, off the last row
    have e4 := hc (.sub (.mul (.sub a' b) (.sub (.const 1) L1')) (.const 0))
      (by simp [fibonacciSquareAir]) i (by omega)
    simp [L1', a', b, firstRow_fixed hL1, rowAt_zero (show i < fibonacciSquareAir.N by omega),
      rowAt_one hi', sub_eq_zero] at e4
    -- `b` on the next row is the remainder, by the guarantee of the pull
    have hb := pullRem_guarantees h_mod hi' (Air.guarantees_of_rowTerm hg (t := pullRem)
      (by simp [Air.rowTerms, fibonacciSquareAir, pullRem]) (by omega) (hsel _ rfl))
    rw [Function.iterate_succ_apply', ← ih (by omega), e4, hb]
    rfl

/-- The push of the inputs and the output: once per instance, with multiplicity 1, so it must
establish that `b_last` is `b` after `255` steps from `(a_first, b_first)`. -/
lemma pushIO_requirements {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw)
    (hc : fibonacciSquareAir.ConstraintsHold publics inst) {sel : Interaction (ZMod p) → Prop}
    (hg : fibonacciSquareAir.Guarantees channels publics inst sel)
    (hsel : ∀ y, y.busId = MODULE_BUS_ID → sel y) :
    (pushIO.eval (fibonacciSquareAir.env publics inst) 0).Requirements (channels IO_BUS_ID)
      publics := by
  -- `b_last` is `b` on the last row, which is the last step
  have hlast : 255 < fibonacciSquareAir.N := by rw [hN]; omega
  have e3 := hc (.sub (.mul L1' (.sub b bLast)) (.const 0)) (by simp [fibonacciSquareAir]) _ hlast
  rw [Expr.eval_sub', Expr.eval_mul', L1', eval_firstRow_next hL1 hlast] at e3
  simp [hN, b, bLast, sub_eq_zero] at e3
  have hrow := fib_rows h_mod hc hg hsel 255 (by omega)
  -- the push has multiplicity 1, and its message is `[a_first, b_first, b_last]`
  apply BusTerm.proves_requirements h_io rfl rfl
  intro _
  show inst.airval 2 = ((fibStep (publics MODULE))^[255] (inst.airval 0, inst.airval 1)).2
  rw [← hrow, ← e3]

end FibonacciSquare

variable [Fact p.Prime]

omit [Fact p.Prime] in
/-- What FibonacciSquare needs of the rank: the remainders below the inputs and outputs. -/
def FibonacciSquareRanks (rank : Rank (ZMod p)) : Prop :=
  ∀ m m', rank MODULE_BUS_ID m < rank IO_BUS_ID m'

open FibonacciSquare in
/-- FibonacciSquare is sound in every system that gives the module bus and the input/output bus
their meanings. -/
theorem fibonacciSquareAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw) (h_rank : FibonacciSquareRanks rank) :
    fibonacciSquareAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · -- the only interaction of a row is its pull, with no requirement
    intro _ inst _ i hi y hy _
    simp [Air.rowInteractions, Air.rowTerms, fibonacciSquareAir, pullRem, pushIO] at hy
    subst hy
    exact pullRem_requirements h_mod hi
  · -- the push of the inputs and the output, from the remainders below it
    intro _ inst hc y hy hg
    simp [Air.instanceInteractions, Air.instanceTerms, fibonacciSquareAir, pullRem, pushIO] at hy
    subst hy
    exact pushIO_requirements h_mod h_io hc hg fun z hz => by rw [hz]; exact h_rank _ _
  · intros
    trivial

/-- FibonacciSquare: it needs `FibonacciSquareRanks` of the rank. -/
def fibonacciSquareFormal (channels : Channels (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw) : FormalAir (ZMod p) channels where
  air := fibonacciSquareAir
  ranks := FibonacciSquareRanks
  soundness rank h := fibonacciSquareAir_soundness channels rank h_mod h_io h

end Examples.FibonacciSq
