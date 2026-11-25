import PilLean.Security.Air
import PilLean.Std.Lookup
import PilLean.Std.Direct

/-!
# Padding

A provider whose unused rows are padding, and the once-per-instance term that cancels them.

```pil
airtemplate Square(const int N = 2**4) {
    col witness x, y;
    y === x * x;
    lookup_proves(SQUARE_ID, [x, y]);

    // the unused rows hold `x = y = 0`; this term cancels them
    airval padding_size;
    direct_update_assumes(SQUARE_ID, [0, 0], padding_size);
}
```

Every row proves `[x, x²]` on the square bus, padding rows included: they prove `[0, 0]`. Once per
instance, the AIR assumes `padding_size` copies of `[0, 0]`, which cancel the padding rows.

That term is an `assumes`, but its multiplicity is `-padding_size`, chosen by the prover. Unless it
is exactly `-1` the term is a push in disguise, and it must establish the bus's meaning for
`[0, 0]`, for any multiplicity. It does, since `0 = 0²`, without any guarantee: so Square is sound
for any rank (`squareFormal`).
-/

namespace Examples.Padding

open PilLean

open PilLean.Std

/-- The bus ID of the square bus. -/
def SQUARE_BUS_ID : ℕ := 1

namespace Square

/-! Witness columns: `x` (0), `y` (1). Air values: `padding_size` (0). -/

def x : Expr := .witness 0 0
def y : Expr := .witness 1 0
def paddingSize : Expr := .airval 0

/-- `lookup_proves(SQUARE_ID, [x, y])` -/
def proveSquare : BusTerm := lookupProves SQUARE_BUS_ID [x, y]

/-- `direct_update_assumes(SQUARE_ID, [0, 0], padding_size)` -/
def padding : BusTerm := directUpdateAssumes SQUARE_BUS_ID [.const 0, .const 0] paddingSize

end Square

open Square in
def squareAir : Air where
  name := "Square"
  N := 16  -- `2**4`
  witness := ["x", "y"]
  airvals := ["padding_size"]
  constraints := [.sub y (.mul x x)]
  busTerms := [proveSquare, padding]

variable {F : Type} [Field F]

/-- Messages `[x, y]` of the square bus: `y = x²`. -/
def squareChannel : Channel F where
  name := "square"
  arity := 2
  Predicate _ v := v[1] = v[0] * v[0]

open Square in
/-- Square is sound in every system that gives its bus the meaning `squareChannel`, whatever
`padding_size` the prover chose. -/
theorem squareAir_soundness (channels : Channels F) (rank : Rank F)
    (h_sq : channels SQUARE_BUS_ID = squareChannel.toRaw) :
    squareAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · -- each row proves `[x, y]`, and its constraint gives `y = x²`
    intro _ inst hc r hr z hz _
    simp [Air.rowInteractions, Air.rowTerms, squareAir, proveSquare, padding] at hz
    subst hz
    have e : rowAt 16 r 0 = r := rowAt_zero hr
    have h := hc (.sub y (.mul x x)) (by simp [squareAir]) r hr
    simp [Expr.eval, Air.env, squareAir, x, y, e, sub_eq_zero] at h
    show Interaction.Requirements (channels SQUARE_BUS_ID) _ _
    rw [h_sq]
    intro _ _ _
    simpa [BusTerm.eval, Channel.toRaw, squareChannel, Interaction.msgVector, Expr.eval, Air.env,
      squareAir, x, y, e] using h
  · -- the padding term carries `[0, 0]`, and `0 = 0²` whatever its multiplicity
    intro _ inst _ z hz _
    simp [Air.instanceInteractions, Air.instanceTerms, squareAir, proveSquare, padding] at hz
    subst hz
    show Interaction.Requirements (channels SQUARE_BUS_ID) _ _
    rw [h_sq]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, squareChannel, Interaction.msgVector]
  · intros
    trivial

variable [DecidableEq F]

/-- Square as a formal AIR. It needs nothing of the rank: its pushes need no guarantee, and it
never uses the guarantee of its padding term. -/
def squareFormal (channels : Channels F) (h_sq : channels SQUARE_BUS_ID = squareChannel.toRaw) :
    FormalAir F channels where
  air := squareAir
  soundness rank _ := squareAir_soundness channels rank h_sq

end Examples.Padding
