import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import PilLean.IR.Air
import PilLean.Semantics.Interaction

/-!
# Semantics of an AIR

An AIR instance is a trace of `N` rows plus its air values. Expressions are evaluated in any
commutative ring; rows wrap around.

The constraints of an instance hold when every constraint evaluates to zero on every row. Its
interactions are its row-scope bus terms evaluated on every row, followed by its
instance-scope bus terms evaluated once.
-/

namespace PilLean

variable {F : Type} [CommRing F]

/-! ## Evaluation -/

/-- The prover's part of one AIR instance. -/
structure Instance (F : Type) where
  /-- The witness values of the instance, indexed by column and row. -/
  witness : ℕ → ℕ → F
  /-- The AIR values of the instance, indexed by their identifier. -/
  airval : ℕ → F
  /-- The values of the cached columns of the instance, indexed by column and row. -/
  cached : ℕ → ℕ → F

/-- What a commitment to cached columns binds: the values of each committed column, by its `id`
and row. -/
abbrev Commitment := ℕ → ℕ → ℤ

/-- The cached columns of an instance open the commitment: each is the committed column of its
`id`, row by row. -/
def Air.Opens (air : Air) (commitment : Commitment) (inst : Instance F) : Prop :=
  ∀ (c : ℕ) (hc : c < air.cached.length), ∀ r < air.N,
    inst.cached c r = (commitment air.cached[c].id r : F)

/-- An AIR without cached columns opens every commitment. -/
lemma Air.opens_of_nil {air : Air} (h : air.cached = []) (commitment : Commitment)
    (inst : Instance F) : air.Opens commitment inst := by
  intro c hc
  simp [h] at hc

/-- Row `i + offset`, wrapping around a trace of `N` rows. -/
def rowAt (N i : ℕ) (offset : ℤ) : ℕ :=
  (((i : ℤ) + offset) % (N : ℤ)).toNat

/-- Offset `0` reads the current row. -/
@[simp] lemma rowAt_zero {N i : ℕ} (h : i < N) : rowAt N i 0 = i := by
  simp only [rowAt, add_zero]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- A non-negative offset `k` reads row `i + k` while it stays inside the trace. -/
lemma rowAt_of_lt {N i k : ℕ} (h : i + k < N) : rowAt N i k = i + k := by
  simp only [rowAt]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Offset `1` reads the next row, off the last row. -/
lemma rowAt_one {N i : ℕ} (h : i + 1 < N) : rowAt N i 1 = i + 1 := rowAt_of_lt h

/-- Offset `-1` reads the previous row, off the first row. -/
lemma rowAt_prev {N i : ℕ} (h : i + 1 < N) : rowAt N (i + 1) (-1) = i := by
  simp only [rowAt]
  rw [show ((i + 1 : ℕ) : ℤ) + -1 = i by omega, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- Offset `1` on the last row wraps around to row `0`. -/
lemma rowAt_last_one {N : ℕ} (h : 0 < N) : rowAt N (N - 1) 1 = 0 := by
  simp only [rowAt]
  rw [show ((N - 1 : ℕ) : ℤ) + 1 = N by omega, Int.emod_self]
  rfl

/-- Everything an expression can read. -/
structure Env (F : Type) where
  /-- The number of rows. -/
  N : ℕ
  /-- The public inputs. -/
  publics : ℕ → F
  /-- The values of the fixed columns, indexed by column and row. -/
  fixed : ℕ → ℕ → F
  /-- The values of the cached columns, indexed by column and row. -/
  cached : ℕ → ℕ → F
  /-- The values of the witness columns, indexed by column and row. -/
  witness : ℕ → ℕ → F
  /-- The air values, indexed by their identifier. -/
  airval : ℕ → F

/-- What the expressions of `air` read. -/
def Air.env (air : Air) (publics : ℕ → F) (inst : Instance F) : Env F where
  N := air.N
  publics := publics
  fixed c i := ((air.fixed[c]?.map (·.value i)).getD 0 : ℤ)
  cached := inst.cached
  witness := inst.witness
  airval := inst.airval

namespace Expr

/-- The value of an expression on row `i`. -/
def eval (env : Env F) (i : ℕ) : Expr → F
  | const c => c
  | pub k => env.publics k
  | witness c off => env.witness c (rowAt env.N i off)
  | fixed c off => env.fixed c (rowAt env.N i off)
  | cached c off => env.cached c (rowAt env.N i off)
  | airval a => env.airval a
  | add a b => a.eval env i + b.eval env i
  | sub a b => a.eval env i - b.eval env i
  | mul a b => a.eval env i * b.eval env i
  | neg a => -a.eval env i

/-- Evaluating a constant gives the constant, cast into the ring. -/
@[simp] lemma eval_const (env : Env F) (i : ℕ) (c : ℤ) : (const c).eval env i = c := rfl
/-- Evaluating a witness column reads it `off` rows away from row `i`, wrapping around. -/
@[simp] lemma eval_witness (env : Env F) (i c : ℕ) (off : ℤ) :
    (witness c off).eval env i = env.witness c (rowAt env.N i off) := rfl
/-- Evaluating a fixed column reads it `off` rows away from row `i`, wrapping around. -/
@[simp] lemma eval_fixed (env : Env F) (i c : ℕ) (off : ℤ) :
    (fixed c off).eval env i = env.fixed c (rowAt env.N i off) := rfl
/-- Evaluating a cached column reads it `off` rows away from row `i`, wrapping around. -/
@[simp] lemma eval_cached (env : Env F) (i c : ℕ) (off : ℤ) :
    (cached c off).eval env i = env.cached c (rowAt env.N i off) := rfl
/-- Evaluating an air value reads it, whatever the row. -/
@[simp] lemma eval_airval (env : Env F) (i a : ℕ) : (airval a).eval env i = env.airval a := rfl
/-- Evaluating a public input reads it, whatever the row. -/
@[simp] lemma eval_pub (env : Env F) (i k : ℕ) : (pub k).eval env i = env.publics k := rfl
/-- Evaluating a sum gives the sum of the values. -/
@[simp] lemma eval_add (env : Env F) (i : ℕ) (a b : Expr) :
    (a + b).eval env i = a.eval env i + b.eval env i := rfl
/-- Evaluating a difference gives the difference of the values. -/
@[simp] lemma eval_sub (env : Env F) (i : ℕ) (a b : Expr) :
    (a - b).eval env i = a.eval env i - b.eval env i := rfl
/-- Evaluating a product gives the product of the values. -/
@[simp] lemma eval_mul (env : Env F) (i : ℕ) (a b : Expr) :
    (a * b).eval env i = a.eval env i * b.eval env i := rfl
/-- Evaluating a negation gives the negated value. -/
@[simp] lemma eval_neg (env : Env F) (i : ℕ) (a : Expr) : (-a).eval env i = -a.eval env i := rfl

-- the same, for expressions written with the constructors
/-- Evaluating `Expr.add a b` gives the sum of the values. -/
@[simp] lemma eval_add' (env : Env F) (i : ℕ) (a b : Expr) :
    (Expr.add a b).eval env i = a.eval env i + b.eval env i := rfl
/-- Evaluating `Expr.sub a b` gives the difference of the values. -/
@[simp] lemma eval_sub' (env : Env F) (i : ℕ) (a b : Expr) :
    (Expr.sub a b).eval env i = a.eval env i - b.eval env i := rfl
/-- Evaluating `Expr.mul a b` gives the product of the values. -/
@[simp] lemma eval_mul' (env : Env F) (i : ℕ) (a b : Expr) :
    (Expr.mul a b).eval env i = a.eval env i * b.eval env i := rfl
/-- Evaluating `Expr.neg a` gives the negated value. -/
@[simp] lemma eval_neg' (env : Env F) (i : ℕ) (a : Expr) :
    (Expr.neg a).eval env i = -a.eval env i := rfl
/-- Evaluating a numeral gives the same numeral in the ring. -/
@[simp] lemma eval_ofNat (env : Env F) (i n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : Expr)).eval env i = (OfNat.ofNat n : F) := by
  change ((n : ℤ) : F) = _
  rw [Int.cast_natCast]
  rfl
/-- Evaluating a natural number gives the same number, cast into the ring. -/
@[simp] lemma eval_natCast (env : Env F) (i n : ℕ) : (n : Expr).eval env i = (n : F) := by
  change ((n : ℤ) : F) = _
  rw [Int.cast_natCast]
/-- Evaluating an integer gives the same integer, cast into the ring. -/
@[simp] lemma eval_intCast (env : Env F) (i : ℕ) (n : ℤ) : (n : Expr).eval env i = (n : F) := rfl
/-- Evaluating `0` gives `0`. -/
@[simp] lemma eval_zero (env : Env F) (i : ℕ) : (0 : Expr).eval env i = 0 := by
  change ((0 : ℤ) : F) = 0
  simp
/-- Evaluating `1` gives `1`. -/
@[simp] lemma eval_one (env : Env F) (i : ℕ) : (1 : Expr).eval env i = 1 := by
  change ((1 : ℤ) : F) = 1
  simp

end Expr

/-- The sign of a bus kind. -/
def BusKind.sign : BusKind → ℤ
  | proves => 1
  | assumes => -1

/-- The interaction a bus term contributes on row `i`. -/
def BusTerm.eval (t : BusTerm) (env : Env F) (i : ℕ) : Interaction F where
  busId := t.busId
  mult := (t.kind.sign : F) * t.mult.eval env i
  msg := (t.msg.map (·.eval env i)).toArray

/-- The interaction of a bus term is on the term's bus. -/
@[simp] lemma BusTerm.eval_busId (t : BusTerm) (env : Env F) (i : ℕ) :
    (t.eval env i).busId = t.busId := rfl

/-- The message of the interaction of a bus term has as many values as the term has message
expressions. -/
@[simp] lemma BusTerm.eval_msg_size (t : BusTerm) (env : Env F) (i : ℕ) :
    (t.eval env i).msg.size = t.msg.length := by
  simp [BusTerm.eval]

namespace Air

/-! ## Reading an Instance -/

variable {publics : ℕ → F}

/-- An instance of `air` has the row count of `air`. -/
@[simp] lemma env_N (air : Air) (inst : Instance F) : (air.env publics inst).N = air.N := rfl
/-- The witness columns an expression reads are those of the instance. -/
@[simp] lemma env_witness (air : Air) (inst : Instance F) :
    (air.env publics inst).witness = inst.witness := rfl
/-- The air values an expression reads are those of the instance. -/
@[simp] lemma env_airval (air : Air) (inst : Instance F) :
    (air.env publics inst).airval = inst.airval := rfl
/-- The public inputs an expression reads are those of the proof. -/
@[simp] lemma env_publics (air : Air) (inst : Instance F) :
    (air.env publics inst).publics = publics := rfl

/-- A witness column at offset 0 reads the current row. -/
lemma eval_witness_cur (air : Air) (inst : Instance F) {c r : ℕ} (hr : r < air.N) :
    (Expr.witness c 0).eval (air.env publics inst) r = inst.witness c r := by
  simp [rowAt_zero hr]

/-- A witness column at offset 1 reads the next row, off the last row. -/
lemma eval_witness_next (air : Air) (inst : Instance F) {c r : ℕ} (hr : r + 1 < air.N) :
    (Expr.witness c 1).eval (air.env publics inst) r = inst.witness c (r + 1) := by
  show inst.witness c (rowAt air.N r 1) = _
  rw [show rowAt air.N r 1 = r + 1 from rowAt_of_lt hr]

/-- A witness column at offset -1 reads the previous row, off the first row. -/
lemma eval_witness_prev (air : Air) (inst : Instance F) {c r : ℕ} (hr : r + 1 < air.N) :
    (Expr.witness c (-1)).eval (air.env publics inst) (r + 1) = inst.witness c r := by
  show inst.witness c (rowAt air.N (r + 1) (-1)) = _
  rw [rowAt_prev hr]

/-! ## Constraints and Interactions -/

/-- What it means for the constraints of an AIR to hold on an instance. -/
def ConstraintsHold (air : Air) (publics : ℕ → F) (inst : Instance F) : Prop :=
  ∀ c ∈ air.constraints, ∀ i < air.N, c.eval (air.env publics inst) i = 0

/-- The constraints that hold on one row. -/
def RowHolds (air : Air) (publics : ℕ → F) (inst : Instance F) (i : ℕ) : Prop :=
  ∀ c ∈ air.constraints, c.eval (air.env publics inst) i = 0

/-- The constraints hold on an instance exactly when they hold on each of its rows. -/
lemma constraintsHold_iff_rowHolds (air : Air) (inst : Instance F) :
    air.ConstraintsHold publics inst ↔ ∀ i < air.N, air.RowHolds publics inst i := by
  constructor
  · intro h i hi c hc
    exact h c hc i hi
  · intro h c hc i hi
    exact h i hi c hc

/-- The interactions of row `i`. -/
def rowInteractions (air : Air) (publics : ℕ → F) (inst : Instance F) (i : ℕ) :
    List (Interaction F) :=
  air.rowTerms.map (·.eval (air.env publics inst) i)

/-- The interactions added once for the instance. Their terms read no column, so the row they
are evaluated on does not matter. -/
def instanceInteractions (air : Air) (publics : ℕ → F) (inst : Instance F) :
    List (Interaction F) :=
  air.instanceTerms.map (·.eval (air.env publics inst) 0)

/-- Everything one instance adds to the buses. -/
def interactions (air : Air) (publics : ℕ → F) (inst : Instance F) : List (Interaction F) :=
  (List.range air.N).flatMap (air.rowInteractions publics inst) ++
    air.instanceInteractions publics inst

/-- The interactions of any row of the instance are among its interactions. -/
lemma mem_interactions_of_row (air : Air) (inst : Instance F) {i : ℕ} (hi : i < air.N)
    {x : Interaction F} (hx : x ∈ air.rowInteractions publics inst i) :
    x ∈ air.interactions publics inst :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩)

/-- The interactions added once for the instance are among its interactions. -/
lemma mem_interactions_of_instance (air : Air) (inst : Instance F) {x : Interaction F}
    (hx : x ∈ air.instanceInteractions publics inst) : x ∈ air.interactions publics inst :=
  List.mem_append_right _ hx

end Air

end PilLean
