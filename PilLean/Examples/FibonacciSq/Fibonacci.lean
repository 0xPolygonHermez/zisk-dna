import PilLean.Examples.FibonacciSq.Defs
import PilLean.Examples.FibonacciSq.Module
import PilLean.Examples.Std.Direct

/-!
# FibonacciSquare

```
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

namespace PilLean.Examples.FibonacciSq

open PilLean.Examples.Utils

open PilLean.Examples.Std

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
@[simp] theorem ioChannel_arity : (ioChannel (p := p)).arity = 3 := rfl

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
  fixed := [{ name := "L1", value := fun i => if i = 0 then 1 else 0 }]
  airvals := ["a_first", "b_first", "b_last"]
  constraints := [
    .sub (.mul L1 (.sub a aFirst)) (.const 0),
    .sub (.mul L1 (.sub b bFirst)) (.const 0),
    .sub (.mul L1' (.sub b bLast)) (.const 0),
    .sub (.mul (.sub a' b) (.sub (.const 1) L1')) (.const 0) ]
  busTerms := [pullRem, pushIO]

namespace FibonacciSquare

variable [Fact p.Prime] {inst : Instance (ZMod p)} {i : ℕ}

/-! What an expression reads on a row: the row count, the witness, the air values and the public
inputs. -/

omit [Fact p.Prime] in
theorem env_N : (fibonacciSquareAir.env inst).N = 256 := rfl
omit [Fact p.Prime] in
theorem env_witness : (fibonacciSquareAir.env inst).witness = inst.witness := rfl
omit [Fact p.Prime] in
theorem env_airval : (fibonacciSquareAir.env inst).airval = inst.airval := rfl
omit [Fact p.Prime] in
theorem env_publics : (fibonacciSquareAir.env inst).publics = inst.publics := rfl

/-- `L1` is 1 on the first row and 0 on the others. -/
theorem eval_L1 (hi : i < 256) :
    L1.eval (fibonacciSquareAir.env inst) i = if i = 0 then 1 else 0 := by
  have r : rowAt 256 i 0 = i := rowAt_zero hi
  simp [L1, Air.env, fibonacciSquareAir, r]

/-- `L1'` is 1 on the last row and 0 on the others. -/
theorem eval_L1' (hi : i < 256) :
    L1'.eval (fibonacciSquareAir.env inst) i = if i = 255 then 1 else 0 := by
  by_cases h : i + 1 < 256
  · have r : rowAt 256 i 1 = i + 1 := rowAt_of_lt h
    simp [L1', Air.env, fibonacciSquareAir, r, show i ≠ 255 by omega]
  · have hi' : i = 255 := by omega
    subst hi'
    have r : rowAt 256 255 1 = 0 := rowAt_last_one (N := 256) (by norm_num)
    simp [L1', Air.env, fibonacciSquareAir, r]

/-- The pull is a pull or nothing: its selector `1 - L1'` is 1 or 0, so it adds no
requirement. -/
theorem pullRem_requirements {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw) (hi : i < 256) :
    (pullRem.eval (fibonacciSquareAir.env inst) i).Requirements (channels MODULE_BUS_ID)
      inst.publics := by
  rw [h_mod]
  intro _ hne h0
  simp only [pullRem, permutationAssumes, BusTerm.eval, BusKind.sign, Expr.eval, eval_L1' hi]
    at hne h0
  split_ifs at hne h0 <;> simp_all

/-- The guarantee of the pull on a row other than the last: the next row's `b` is the remainder
of `a² + b²`. -/
theorem pullRem_guarantees {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw) (hi : i + 1 < 256)
    (g : (pullRem.eval (fibonacciSquareAir.env inst) i).Guarantees (channels MODULE_BUS_ID)
      inst.publics) :
    inst.witness 1 (i + 1) =
      (fibStep (inst.publics MODULE) (inst.witness 0 i, inst.witness 1 i)).2 := by
  rw [h_mod] at g
  have r0 : rowAt 256 i 0 = i := rowAt_zero (by omega)
  have r1 : rowAt 256 i 1 = i + 1 := rowAt_of_lt hi
  simp [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, moduleChannel,
    Interaction.msgVector, Interaction.SameSize, pullRem, a, b, b', L1', Expr.eval, Air.env,
    fibonacciSquareAir, r0, r1] at g
  show inst.witness 1 (i + 1) = (((inst.witness 0 i * inst.witness 0 i +
    inst.witness 1 i * inst.witness 1 i).val % (inst.publics MODULE).val : ℕ) : ZMod p)
  rw [← g, ZMod.natCast_zmod_val]

/-- Every row holds the step it is at: row `i` is `(a, b)` after `i` steps from
`(a_first, b_first)`. -/
theorem fib_rows {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (hc : fibonacciSquareAir.ConstraintsHold inst)
    (hg : fibonacciSquareAir.Guarantees channels [ MODULE_BUS_ID] inst) :
    ∀ i < 256, (inst.witness 0 i, inst.witness 1 i) =
      (fibStep (inst.publics MODULE))^[i] (inst.airval 0, inst.airval 1) := by
  -- each constraint, on a row
  have holds (e : Expr) (he : e ∈ fibonacciSquareAir.constraints) {j : ℕ} (hj : j < 256) :
      e.eval (fibonacciSquareAir.env inst) j = 0 := hc e he j hj
  intro i
  induction i with
  | zero =>
    -- row 0 holds the inputs
    intro h0
    have e1 := holds (.sub (.mul L1 (.sub a aFirst)) (.const 0))
      (by simp [fibonacciSquareAir]) h0
    have e2 := holds (.sub (.mul L1 (.sub b bFirst)) (.const 0))
      (by simp [fibonacciSquareAir]) h0
    have r : rowAt 256 0 0 = 0 := rowAt_zero h0
    simp [Expr.eval, eval_L1 h0, a, b, aFirst, bFirst, env_N, env_witness, env_airval, r,
      sub_eq_zero] at e1 e2
    simp [e1, e2]
  | succ i ih =>
    intro hi
    -- `a` on the next row is `b`, off the last row
    have e4 := holds (.sub (.mul (.sub a' b) (.sub (.const 1) L1')) (.const 0))
      (by simp [fibonacciSquareAir]) (show i < 256 by omega)
    have r0 : rowAt 256 i 0 = i := rowAt_zero (by omega)
    have r1 : rowAt 256 i 1 = i + 1 := rowAt_of_lt hi
    simp [Expr.eval, eval_L1' (show i < 256 by omega), a', b, env_N, env_witness, r0, r1,
      show i ≠ 255 by omega, sub_eq_zero] at e4
    -- `b` on the next row is the remainder, by the guarantee of the pull
    have hb := pullRem_guarantees h_mod hi (Air.guarantees_of_rowTerm hg (t := pullRem)
      (by simp [Air.rowTerms, fibonacciSquareAir, pullRem]) (by simp [pullRem])
      (show i < fibonacciSquareAir.N by simp only [fibonacciSquareAir]; omega))
    rw [Function.iterate_succ_apply', ← ih (by omega), e4, hb]
    rfl

/-- The push of the inputs and the output: once per instance, with multiplicity 1, so it must
establish that `b_last` is `b` after `255` steps from `(a_first, b_first)`. -/
theorem pushIO_requirements {channels : Channels (ZMod p)}
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw)
    (hc : fibonacciSquareAir.ConstraintsHold inst)
    (hg : fibonacciSquareAir.Guarantees channels [ MODULE_BUS_ID] inst) :
    (pushIO.eval (fibonacciSquareAir.env inst) 0).Requirements (channels IO_BUS_ID)
      inst.publics := by
  -- `b_last` is `b` on the last row, which is the last step
  have hlast : 255 < 256 := by norm_num
  have e3 := hc (.sub (.mul L1' (.sub b bLast)) (.const 0))
    (by simp [fibonacciSquareAir]) _ hlast
  have r0 : rowAt 256 255 0 = 255 := rowAt_zero hlast
  simp [Expr.eval, eval_L1' hlast, b, bLast, env_N, env_witness, env_airval, r0,
    sub_eq_zero] at e3
  have hrow := fib_rows h_mod hc hg _ hlast
  rw [h_io]
  intro _ _ _
  simp only [pushIO, directUpdateProves, BusTerm.eval, Channel.toRaw, ioChannel,
    Interaction.msgVector]
  show inst.airval 2 = ((fibStep (inst.publics MODULE))^[255] (inst.airval 0, inst.airval 1)).2
  rw [← hrow, ← e3]

end FibonacciSquare

variable [Fact p.Prime]

open FibonacciSquare in
/-- FibonacciSquare is sound in every system that gives the module bus and the input/output bus
their meanings. -/
theorem fibonacciSquareAir_soundness (channels : Channels (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw) :
    fibonacciSquareAir.Soundness channels [ MODULE_BUS_ID] fun _ => True := by
  apply Air.soundness_of_rows
  · -- the only interaction of a row is its pull, with no requirement
    intro inst _ _ i hi y hy
    simp [Air.rowInteractions, Air.rowTerms, fibonacciSquareAir, pullRem, pushIO] at hy
    subst hy
    exact pullRem_requirements h_mod hi
  · -- the push of the inputs and the output
    intro inst hc hg y hy
    simp [Air.instanceInteractions, Air.instanceTerms, fibonacciSquareAir, pullRem, pushIO] at hy
    subst hy
    exact pushIO_requirements h_mod h_io hc hg
  · intros
    trivial

/-- FibonacciSquare relies on the module bus, and adds requirements to the input/output bus only:
its other interactions are pulls. -/
def fibonacciSquareFormal (channels : Channels (ZMod p))
    (h_mod : channels MODULE_BUS_ID = moduleChannel.toRaw)
    (h_io : channels IO_BUS_ID = ioChannel.toRaw) : FormalAir (ZMod p) channels where
  air := fibonacciSquareAir
  guaranteeBuses := [ MODULE_BUS_ID]
  soundness := fibonacciSquareAir_soundness channels h_mod h_io
  requirementBuses := [IO_BUS_ID]
  requirementBuses_complete := by
    intro inst _ y hy hbus
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hy
    rcases hy with ⟨i, hi, hy⟩ | hy
    · simp [Air.rowInteractions, Air.rowTerms, fibonacciSquareAir, FibonacciSquare.pullRem,
        FibonacciSquare.pushIO] at hy
      subst hy
      exact FibonacciSquare.pullRem_requirements h_mod hi
    · simp [Air.instanceInteractions, Air.instanceTerms, fibonacciSquareAir,
        FibonacciSquare.pullRem, FibonacciSquare.pushIO] at hy
      subst hy
      simp [BusTerm.eval] at hbus

end PilLean.Examples.FibonacciSq
