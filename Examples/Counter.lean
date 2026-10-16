import PilLean.Security.Air

/-!
# A counter

Constraints across rows: a column that starts at 0 and counts up by one on every row.

```
airtemplate Counter(const int N = 2**4) {
    col fixed L1 = [1, 0...];
    col witness x;
    L1 * x === 0;                     // the first row is 0
    (x' - x - 1) * (1 - L1') === 0;   // every row is one more than the one before
}
```

The second constraint links each row to the next, so no single row says what `x` is: the proof
is an induction over the rows, from the first. On the last row `L1'` is 1, so the constraint does
not wrap around to the first row. Unlike the other isolated AIRs, the proof is not row-local
(`Air.soundness_of_rows` still splits the goal, but the spec needs the whole instance).
-/

namespace Examples.Counter

open PilLean

namespace CounterAir

/-! Witness columns: `x` (0). Fixed columns: `L1` (0). -/

def x : Expr := .witness 0 0
/-- `x'`: the next row. -/
def x' : Expr := .witness 0 1
/-- `col fixed L1 = [1, 0...]`: 1 on the first row only. -/
def L1 : Expr := .fixed 0 0
/-- `L1'`: 1 on the last row only. -/
def L1' : Expr := .fixed 0 1

end CounterAir

open CounterAir in
def counterAir : Air where
  name := "Counter"
  N := 16  -- `2**4`
  witness := ["x"]
  fixed := [{ name := "L1", value := fun r => if r = 0 then 1 else 0 }]
  constraints := [
    .sub (.mul L1 x) (.const 0),
    .sub (.mul (.sub (.sub x' x) (.const 1)) (.sub (.const 1) L1')) (.const 0) ]

variable {F : Type} [Field F]

/-- What an instance establishes: row `r` holds `r`. -/
def CounterSpec (inst : Instance F) : Prop :=
  ∀ r < 16, inst.witness 0 r = r

namespace CounterAir

variable {inst : Instance F} {r : ℕ}

/-! What an expression reads on a row: the row count and the witness. -/

theorem env_N : (counterAir.env inst).N = 16 := rfl
theorem env_witness : (counterAir.env inst).witness = inst.witness := rfl

/-- `L1` is 1 on the first row and 0 on the others. -/
theorem eval_L1 (hr : r < 16) : L1.eval (counterAir.env inst) r = if r = 0 then 1 else 0 := by
  have e : rowAt 16 r 0 = r := rowAt_zero hr
  simp [L1, Air.env, counterAir, e]

/-- `L1'` is 1 on the last row and 0 on the others. -/
theorem eval_L1' (hr : r < 16) : L1'.eval (counterAir.env inst) r = if r = 15 then 1 else 0 := by
  by_cases h : r + 1 < 16
  · have e : rowAt 16 r 1 = r + 1 := rowAt_of_lt h
    simp [L1', Air.env, counterAir, e, show r ≠ 15 by omega]
  · have hr' : r = 15 := by omega
    subst hr'
    have e : rowAt 16 15 1 = 0 := rowAt_last_one (N := 16) (by norm_num)
    simp [L1', Air.env, counterAir, e]

end CounterAir

open CounterAir in
/-- The counter is sound over any field: its constraints give `x = r` on row `r`, by induction
from the first row. -/
theorem counterAir_soundness (channels : Channels F) :
    counterAir.Soundness channels [] CounterSpec := by
  apply Air.soundness_of_rows
  · intro inst _ _ r _ y hy
    simp [Air.rowInteractions, Air.rowTerms, counterAir] at hy
  · intro inst _ _ y hy
    simp [Air.instanceInteractions, Air.instanceTerms, counterAir] at hy
  · intro inst hc _ r
    induction r with
    | zero =>
      -- the first row is 0
      intro h0
      have h := hc (.sub (.mul L1 x) (.const 0)) (by simp [counterAir]) 0 h0
      have e : rowAt 16 0 0 = 0 := rowAt_zero h0
      simp [Expr.eval, eval_L1 h0, x, env_N, env_witness, e] at h
      simpa using h
    | succ r ih =>
      -- each row is one more than the one before
      intro hr
      have h := hc (.sub (.mul (.sub (.sub x' x) (.const 1)) (.sub (.const 1) L1')) (.const 0))
        (by simp [counterAir]) r (show r < counterAir.N by simp only [counterAir]; omega)
      have e0 : rowAt 16 r 0 = r := rowAt_zero (by omega)
      have e1 : rowAt 16 r 1 = r + 1 := rowAt_of_lt hr
      simp [Expr.eval, eval_L1' (show r < 16 by omega), show r ≠ 15 by omega, x, x', env_N,
        env_witness, e0, e1, sub_eq_zero] at h
      rw [eq_add_of_sub_eq h, ih (by omega)]
      push_cast
      ring

end Examples.Counter
