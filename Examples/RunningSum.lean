import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import PilLean.Security.System
import PilLean.Std.RangeTable
import PilLean.Utils.ZMod

/-!
# A running sum, across instances

Continuations in miniature: a sum `0 + 1 + ⋯ + (n - 1)` computed in segments, one per instance,
which pass their state on through a state bus.

```
airtemplate RunningSum(const int N) {
    col fixed L1 = [1, 0...];
    const expr LN = L1';
    col witness i, s;

    range_check(i, 0, 2**16 - 1);

    (i' - i - 1) * (1 - LN) === 0;
    (s' - s - i) * (1 - LN) === 0;

    // the state the segment starts from, and the one it ends in
    lookup_assumes(STATE_ID, [i, s], sel: L1);
    lookup_proves(STATE_ID, [i + 1, s + i], mul: LN);
}
```

Row `r` of a segment holds the step `i` and the sum `s` of the steps before it. A message
`[i, s]` on the state bus means that `s` is the sum of the steps below `i`. The system pushes the
initial state `[0, 0]` and pulls the final one, `[n, out]`, with global terms built from the
public inputs. Then `out` is the sum below `n`, whatever segments the prover used
(`runningSum_correct`).

The state bus is the AIR's own: it pulls from it and pushes to it. That is not circular because
the step `i` is a rank: within a segment, the state pushed is at a later step than the one pulled.
The range check keeps `i` from wrapping around `p`, which needs `p > 2¹⁷`.
-/

namespace Examples.RunningSum

open PilLean

open PilLean.Std

open PilLean.Utils

/-- The bus ID of the state bus. -/
def STATE_BUS_ID : ℕ := 1

/-! Public inputs, in declaration order: `n`, `out`. -/

/-- `n`: the number of steps. -/
def STEPS : ℕ := 0
/-- `out`: the sum. -/
def OUT : ℕ := 1

variable {p : ℕ}

/-- The sum of the steps below `n`, `0 + 1 + ⋯ + (n - 1)`, in the field. -/
def sumBelow (n : ℕ) : ZMod p := ∑ k ∈ Finset.range n, (k : ZMod p)

/-- Messages `[i, s]` of the state bus: `s` is the sum of the steps below `i`. -/
def stateChannel : Channel (ZMod p) where
  name := "running sum"
  arity := 2
  Predicate _ v := v[1] = sumBelow v[0].val

/-- The rank of a state: its step. -/
def stateRank (msg : Array (ZMod p)) : ℕ := (msg[0]?.getD 0).val

namespace SumAir

/-! Witness columns: `i` (0), `s` (1). Fixed columns: `L1` (0). -/

def i : Expr := .witness 0 0
def s : Expr := .witness 1 0
/-- `i'`, `s'`: the next row. -/
def i' : Expr := .witness 0 1
def s' : Expr := .witness 1 1
/-- `col fixed L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `const expr LN = L1'`: 1 on the last row only. -/
def LN : Expr := .fixed 0 1

/-- `lookup_assumes(STATE_ID, [i, s], sel: L1)` -/
def pullStart : BusTerm := lookupAssumes STATE_BUS_ID [i, s] L1

/-- `lookup_proves(STATE_ID, [i + 1, s + i], mul: LN)` -/
def pushEnd : BusTerm := lookupProves STATE_BUS_ID [.add i (.const 1), .add s i] LN

end SumAir

open SumAir in
def runningSumAir (N : ℕ) : Air where
  name := "RunningSum"
  N := N
  witness := ["i", "s"]
  fixed := [{ name := "L1", value := fun r => if r = 0 then 1 else 0 }]
  constraints := [
    .sub (.mul (.sub (.sub i' i) (.const 1)) (.sub (.const 1) LN)) (.const 0),
    .sub (.mul (.sub (.sub s' s) i) (.sub (.const 1) LN)) (.const 0) ]
  busTerms := [rangeCheck i 0 (2 ^ 16 - 1), pullStart, pushEnd]

namespace SumAir

variable [Fact p.Prime] {N : ℕ} {inst : Instance (ZMod p)} {r : ℕ}

/-! What an expression reads on a row: the row count and the witness. -/

omit [Fact p.Prime] in
theorem env_N : ((runningSumAir N).env inst).N = N := rfl
omit [Fact p.Prime] in
theorem env_witness : ((runningSumAir N).env inst).witness = inst.witness := rfl

/-- `L1` is 1 on the first row and 0 on the others. -/
theorem eval_L1 (hr : r < N) :
    L1.eval ((runningSumAir N).env inst) r = if r = 0 then 1 else 0 := by
  simp [L1, Air.env, runningSumAir, rowAt_zero hr]

/-- `LN` is 1 on the last row and 0 on the others. -/
theorem eval_LN (hr : r < N) :
    LN.eval ((runningSumAir N).env inst) r = if r = N - 1 then 1 else 0 := by
  by_cases h : r + 1 < N
  · have e : rowAt N r 1 = r + 1 := rowAt_of_lt h
    simp [LN, Air.env, runningSumAir, e, show r ≠ N - 1 by omega]
  · have hr' : r = N - 1 := by omega
    subst hr'
    have e : rowAt N (N - 1) 1 = 0 := rowAt_last_one (by omega)
    simp [LN, Air.env, runningSumAir, e]

/-- The step on a row is below `2¹⁶`, by its range check. -/
theorem range {channels : Channels (ZMod p)}
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    {buses : List ℕ} (hbus : rangeBusId 0 (2 ^ 16 - 1) ∈ buses)
    (hg : (runningSumAir N).Guarantees channels buses inst) (hr : r < N) :
    (inst.witness 0 r).val < 2 ^ 16 := by
  have g := rangeCheck_guarantees h_range (Air.guarantees_of_rowTerm hg
    (t := rangeCheck i 0 (2 ^ 16 - 1)) (by simp [Air.rowTerms, runningSumAir]) hbus hr)
  simp [Air.env, i, runningSumAir, rowAt_zero hr] at g
  omega

/-- Off the last row, the next row is one step further, and adds the step to the sum. -/
theorem step (hc : (runningSumAir N).ConstraintsHold inst) (hr : r + 1 < N) :
    inst.witness 0 (r + 1) = inst.witness 0 r + 1 ∧
      inst.witness 1 (r + 1) = inst.witness 1 r + inst.witness 0 r := by
  have hr' : r < N := by omega
  have h1 := hc (.sub (.mul (.sub (.sub i' i) (.const 1)) (.sub (.const 1) LN)) (.const 0))
    (by simp [runningSumAir]) r hr'
  have h2 := hc (.sub (.mul (.sub (.sub s' s) i) (.sub (.const 1) LN)) (.const 0))
    (by simp [runningSumAir]) r hr'
  have e0 : rowAt N r 0 = r := rowAt_zero hr'
  have e1 : rowAt N r 1 = r + 1 := rowAt_of_lt hr
  simp only [Expr.eval, eval_LN hr', show r ≠ N - 1 by omega, ite_false, i, i', s, s', env_N,
    env_witness, e0, e1, Int.cast_one, Int.cast_zero, sub_zero, mul_one] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

variable [Fact (2 ^ 17 < p)]

/-- The step does not wrap around: row `r` is `r` steps after row 0. -/
theorem step_val (hc : (runningSumAir N).ConstraintsHold inst)
    (range : ∀ r < N, (inst.witness 0 r).val < 2 ^ 16) :
    ∀ r < N, (inst.witness 0 r).val = (inst.witness 0 0).val + r := by
  have hp := (Fact.out : 2 ^ 17 < p)
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    rw [(step hc hr).1, ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt
      (by have := range r (by omega); omega), ih (by omega)]
    omega

/-- From a state with the right sum on the first row, every row has the right sum. -/
theorem sum_rows (hc : (runningSumAir N).ConstraintsHold inst)
    (range : ∀ r < N, (inst.witness 0 r).val < 2 ^ 16)
    (h0 : inst.witness 1 0 = sumBelow (inst.witness 0 0).val) :
    ∀ r < N, inst.witness 1 r = sumBelow (inst.witness 0 r).val := by
  have hp := (Fact.out : 2 ^ 17 < p)
  intro r
  induction r with
  | zero => intro _; exact h0
  | succ r ih =>
    intro hr
    obtain ⟨hi, hs⟩ := step hc hr
    rw [hs, ih (by omega), hi, ZMod.val_add, ZMod.val_one,
      Nat.mod_eq_of_lt (by have := range r (by omega); omega), sumBelow, sumBelow,
      Finset.sum_range_succ, ZMod.natCast_zmod_val]

omit [Fact p.Prime] [Fact (2 ^ 17 < p)] in
/-- The rank of the state pulled on row `r`: its step. -/
theorem rank_pullStart (hr : r < N) :
    stateRank (pullStart.eval ((runningSumAir N).env inst) r).msg = (inst.witness 0 r).val := by
  simp [stateRank, pullStart, BusTerm.eval, i, env_N, env_witness, rowAt_zero hr]

omit [Fact (2 ^ 17 < p)] in
/-- The rank of the state pushed on row `r`: one more than its step. -/
theorem rank_pushEnd (hr : r < N) :
    stateRank (pushEnd.eval ((runningSumAir N).env inst) r).msg =
      (inst.witness 0 r + 1).val := by
  simp [stateRank, pushEnd, BusTerm.eval, Expr.eval, i, env_N, env_witness, rowAt_zero hr]

end SumAir

/-- Every interaction on the state bus is the start pull or the end push, on some row. -/
theorem runningSumAir_mem_state {N : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (runningSumAir N).interactions inst) (h_bus : x.busId = STATE_BUS_ID) :
    ∃ r < N, x = SumAir.pullStart.eval ((runningSumAir N).env inst) r ∨
      x = SumAir.pushEnd.eval ((runningSumAir N).env inst) r := by
  simp only [Air.interactions, Air.rowInteractions, Air.instanceInteractions, Air.rowTerms,
    Air.instanceTerms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter] at hx
  rcases hx with ⟨r, hr, t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, hscope⟩, rfl⟩
  · refine ⟨r, hr, ?_⟩
    simp only [runningSumAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exfalso
      simp [BusTerm.eval] at h_bus
      exact rangeBusId_ne_of_lt (by decide) _ _ h_bus
    · exact .inl rfl
    · exact .inr rfl
  · simp only [runningSumAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp_all [SumAir.pullStart, SumAir.pushEnd]

section Soundness

variable [Fact p.Prime] [Fact (2 ^ 17 < p)]

open SumAir in
/-- RunningSum is sound in every system that gives the 16-bit range bus and the state bus their
meanings: the state it pushes has the right sum, if the one it pulls does. -/
theorem runningSumAir_soundness (N : ℕ) (channels : Channels (ZMod p))
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_state : channels STATE_BUS_ID = stateChannel.toRaw) :
    (runningSumAir N).Soundness channels [rangeBusId 0 (2 ^ 16 - 1), STATE_BUS_ID]
      fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst hc hg r hr x hx
    have hr : r < N := hr
    simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [runningSumAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · -- the range check is a pull, with no requirement
      exact rangeCheck_requirements h_range _ _ _
    · -- the start pull has selector 0 or 1, so it adds no requirement
      show Interaction.Requirements (channels STATE_BUS_ID) _ _
      rw [h_state]
      intro _ hne h0
      simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, eval_L1 hr] at hne h0
      split_ifs at hne h0 <;> simp_all
    · -- the end push, on the last row: the state after the segment has the right sum
      show Interaction.Requirements (channels STATE_BUS_ID) _ _
      rw [h_state]
      intro _ _ hne
      simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, eval_LN hr] at hne
      have hl : r = N - 1 := by by_contra h; simp [h] at hne
      subst hl
      have hN : 0 < N := by omega
      have range := fun r (hr : r < N) => SumAir.range h_range (by simp) hg hr
      -- the state the segment started from has the right sum
      have g := Air.guarantees_of_rowTerm hg (t := pullStart)
        (by simp [Air.rowTerms, runningSumAir, pullStart]) (by simp [pullStart]) (i := 0) hN
      change Interaction.Guarantees (channels STATE_BUS_ID) _ _ at g
      rw [h_state] at g
      have g0 := g (by simp [Interaction.SameSize, BusTerm.eval, pullStart, Channel.toRaw,
        stateChannel]) (by simp [pullStart, BusTerm.eval, BusKind.sign, eval_L1 hN])
      simp [Channel.toRaw, stateChannel, Interaction.msgVector, BusTerm.eval, pullStart, i, s,
        Air.env, runningSumAir, rowAt_zero hN] at g0
      have hsum := sum_rows hc range g0 (N - 1) hr
      simp [Channel.toRaw, stateChannel, Interaction.msgVector, BusTerm.eval, pushEnd, Expr.eval,
        i, s, Air.env, runningSumAir, rowAt_zero hr]
      rw [hsum, ZMod.val_add, ZMod.val_one,
        Nat.mod_eq_of_lt (by have := range (N - 1) hr; have := (Fact.out : 2 ^ 17 < p); omega),
        sumBelow, sumBelow, Finset.sum_range_succ, ZMod.natCast_zmod_val]
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, runningSumAir, pullStart, pushEnd] at hx
  · intros
    trivial

open SumAir in
/-- RunningSum relies on the range bus and its state bus, and adds requirements to the state bus
only: within an instance, the state it pushes is at a later step than the one it pulls. -/
def runningSumFormal (N : ℕ) (channels : Channels (ZMod p))
    (h_range : channels (rangeBusId 0 (2 ^ 16 - 1)) = (rangeChannel 0 (2 ^ 16 - 1)).toRaw)
    (h_state : channels STATE_BUS_ID = stateChannel.toRaw) : FormalAir (ZMod p) channels where
  air := runningSumAir N
  guaranteeBuses := [rangeBusId 0 (2 ^ 16 - 1), STATE_BUS_ID]
  soundness := runningSumAir_soundness N channels h_range h_state
  requirementBuses := [STATE_BUS_ID]
  requirementBuses_complete := by
    intro inst _ x hx h_bus
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨r, _, hx⟩ | hx
    · simp only [Air.rowInteractions, Air.rowTerms, List.mem_map, List.mem_filter] at hx
      obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hx
      simp only [runningSumAir, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact rangeCheck_requirements h_range _ _ _
      all_goals simp [BusTerm.eval, pullStart, pushEnd] at h_bus
    · simp [Air.instanceInteractions, Air.instanceTerms, runningSumAir, pullStart, pushEnd] at hx
  stateBuses := [STATE_BUS_ID]
  stateBuses_relied := by simp
  rank _ msg := stateRank msg
  rank_lt := by
    intro inst hc hg x hx y hy hx_bus hy_bus hx_pull hy_zero hy_pull
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_bus hy_bus
    have hp := (Fact.out : 2 ^ 17 < p)
    -- the range guarantees: the range bus is not the state bus
    have hne : rangeBusId 0 (2 ^ 16 - 1) ≠ STATE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
    have range := fun r (hr : r < N) => SumAir.range h_range (by simp; exact hne) hg hr
    have one_ne : (1 : ZMod p) ≠ -1 := by
      intro h
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    -- the pull is the start pull, on the first row
    obtain ⟨r, hr, rfl | rfl⟩ := runningSumAir_mem_state hx hx_bus
    swap
    · exfalso
      simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, eval_LN hr] at hx_pull
      split at hx_pull <;> simp_all
    simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, eval_L1 hr] at hx_pull
    have hr0 : r = 0 := by by_contra h; simp [h] at hx_pull
    subst hr0
    -- the push is the end push, on the last row
    obtain ⟨q, hq, rfl | rfl⟩ := runningSumAir_mem_state hy hy_bus
    · exfalso
      simp only [pullStart, lookupAssumes, BusTerm.eval, BusKind.sign, eval_L1 hq]
        at hy_zero hy_pull
      split at hy_zero <;> simp_all
    simp only [pushEnd, lookupProves, BusTerm.eval, BusKind.sign, eval_LN hq] at hy_zero
    have hqN : q = N - 1 := by by_contra h; simp [h] at hy_zero
    subst hqN
    -- and the step is one further for each row in between
    rw [rank_pullStart hr, rank_pushEnd hq, ZMod.val_add, ZMod.val_one,
      Nat.mod_eq_of_lt (by have := range (N - 1) hq; omega), step_val hc range (N - 1) hq]
    omega

end Soundness

/-! ## The system -/

/-- Buses this system does not use. -/
def unused : Channel (ZMod p) where
  name := "unused"
  arity := 0
  Predicate _ _ := True

/-- Every range bus means its range, and the state bus `stateChannel`. -/
def channels : Channels (ZMod p) :=
  fun busId => (withRanges (fun b => if b = STATE_BUS_ID then stateChannel else unused) busId).toRaw

@[simp] theorem channels_range (min max : ℕ) :
    channels (p := p) (rangeBusId min max) = (rangeChannel min max).toRaw := by
  simp [channels]

@[simp] theorem channels_state : channels (p := p) STATE_BUS_ID = stateChannel.toRaw := by
  simp [channels, withRanges_of_lt _ (show STATE_BUS_ID < RANGE_BUS_ID_BASE by decide)]

/-- The push of the initial state: step 0, sum 0. -/
def initialState : BusTerm :=
  { kind := .proves, busId := STATE_BUS_ID, msg := [.const 0, .const 0] }

/-- The pull of the final state: step `n`, sum `out`. -/
def finalState : BusTerm :=
  { kind := .assumes, busId := STATE_BUS_ID, msg := [.pub STEPS, .pub OUT] }

variable [Fact p.Prime] [Fact (2 ^ 17 < p)]

/-- The range table first, then RunningSum with `N` rows per instance. -/
def runningSumSystem (N : ℕ) : FormalSystem (ZMod p) where
  channels := channels
  airs := [
    rangeTableFormal 0 (2 ^ 16 - 1) (2 ^ 16) _ (channels_range _ _) (by norm_num)
      (by have := (Fact.out : 2 ^ 17 < p); omega),
    runningSumFormal N _ (channels_range _ _) channels_state ]
  arity := by
    simp [Air.RespectsArity, rangeTableFormal, rangeTableAir, runningSumFormal, runningSumAir,
      SumAir.pullStart, SumAir.pushEnd, Channel.toRaw, rangeChannel, stateChannel]
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [initialState, finalState]
  globalArity := by
    simp [initialState, finalState, Channel.toRaw, stateChannel]
  globalRequirements := by
    intro publics t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · -- the initial state has the right sum: the sum below 0 is 0
      show Interaction.Requirements (channels STATE_BUS_ID) _ _
      rw [channels_state]
      intro _ _ _
      simp [BusTerm.eval, initialState, stateChannel, Channel.toRaw, Interaction.msgVector,
        sumBelow]
    · -- the final state is a pull
      show Interaction.Requirements (channels STATE_BUS_ID) _ _
      rw [channels_state]
      intro _ hne
      simp [BusTerm.eval, BusKind.sign, finalState] at hne

/-- The range table relies on nothing; RunningSum relies on the range bus, which only the table
adds requirements to, and on its own state bus. -/
theorem runningSumSystem_ordered (N : ℕ) : (runningSumSystem (p := p) N).Ordered := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ bus h_relied h_req
  have hi : i < 2 := by simpa [FormalSystem.system, runningSumSystem] using hi
  have hj : j < 2 := by simpa [FormalSystem.system, runningSumSystem] using hj
  have : rangeBusId 0 (2 ^ 16 - 1) ≠ STATE_BUS_ID := rangeBusId_ne_of_lt (by decide) _ _
  interval_cases i <;> interval_cases j <;>
    simp_all [FormalSystem.formal, runningSumSystem, rangeTableFormal, runningSumFormal,
      Air.buses, rangeTableAir, eq_comm]
  all_goals exact Fin.mk_lt_mk.2 (by omega)

/-! ## The statement about public inputs -/

/-- The system computes the sum: if the verifier accepts, `out` is `0 + 1 + ⋯ + (n - 1)`,
however many RunningSum instances the prover used. -/
theorem runningSum_correct (N : ℕ) (publics : ℕ → ZMod p)
    (w : (runningSumSystem (p := p) N).system.Witness (ZMod p))
    (accepts : (runningSumSystem (p := p) N).system.Accepts publics w) :
    publics OUT = sumBelow (publics STEPS).val := by
  -- the final state is pulled by a global term, so it gets its guarantee
  have g := ((runningSumSystem (p := p) N).soundness (runningSumSystem_ordered N) publics w
    accepts).1 (finalState.eval (System.globalEnv publics) 0)
    (System.Witness.mem_interactions.2 (.inl (List.mem_map.2
      ⟨finalState, by simp [FormalSystem.system, runningSumSystem], rfl⟩)))
  change Interaction.Guarantees (channels STATE_BUS_ID) _ _ at g
  rw [channels_state] at g
  exact g (by simp [Interaction.SameSize, BusTerm.eval, finalState, Channel.toRaw, stateChannel])
    (by simp [BusTerm.eval, BusKind.sign, finalState])

end Examples.RunningSum
