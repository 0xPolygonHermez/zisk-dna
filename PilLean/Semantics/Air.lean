import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Basic
import PilLean.IR.Air
import PilLean.Bus.Channel

/-!
# Semantics of an AIR

An AIR instance is a trace of `N` rows plus its air values. Expressions are evaluated in any
commutative ring; rows wrap around, so offset `+1` on the last row reads row `0`, as in PIL2.

The constraints of an instance hold when every constraint evaluates to zero on every row. Its
interactions are its row-scope bus terms evaluated on every row, followed by its
instance-scope bus terms evaluated once.
-/

namespace PilLean

variable {F : Type} [CommRing F]

/-- The prover's part of one AIR instance. -/
structure Instance (F : Type) where
  /-- The public inputs, as this instance sees them. -/
  publics : ℕ → F
  /-- The witness values of the instance, indexed by column and row. -/
  witness : ℕ → ℕ → F
  /-- The AIR values of the instance, indexed by their identifier. -/
  airval : ℕ → F

/-- Row `i + offset`, wrapping around a trace of `N` rows. -/
def rowAt (N i : ℕ) (offset : ℤ) : ℕ :=
  (((i : ℤ) + offset) % (N : ℤ)).toNat

/-- Offset `0` reads the current row. -/
@[simp] theorem rowAt_zero {N i : ℕ} (h : i < N) : rowAt N i 0 = i := by
  simp only [rowAt, add_zero]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- A non-negative offset `k` reads row `i + k` while it stays inside the trace. -/
theorem rowAt_of_lt {N i k : ℕ} (h : i + k < N) : rowAt N i k = i + k := by
  simp only [rowAt]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- Offset `1` on the last row wraps around to row `0`. -/
theorem rowAt_last_one {N : ℕ} (h : 0 < N) : rowAt N (N - 1) 1 = 0 := by
  simp only [rowAt]
  rw [show ((N - 1 : ℕ) : ℤ) + 1 = N by omega, Int.emod_self]
  rfl

/-- Everything an expression can read: the row count, the fixed columns and one instance. -/
structure Env (F : Type) where
  N : ℕ
  fixed : ℕ → ℕ → F
  witness : ℕ → ℕ → F
  airval : ℕ → F
  publics : ℕ → F

def Air.env (air : Air) (inst : Instance F) : Env F where
  N := air.N
  fixed c i := ((air.fixed[c]?.map (·.value i)).getD 0 : ℤ)
  witness := inst.witness
  airval := inst.airval
  publics := inst.publics

namespace Expr

/-- The value of an expression on row `i`. -/
def eval (env : Env F) (i : ℕ) : Expr → F
  | const c => c
  | pub k => env.publics k
  | witness c off => env.witness c (rowAt env.N i off)
  | fixed c off => env.fixed c (rowAt env.N i off)
  | airval a => env.airval a
  | add a b => a.eval env i + b.eval env i
  | sub a b => a.eval env i - b.eval env i
  | mul a b => a.eval env i * b.eval env i
  | neg a => -a.eval env i

@[simp] lemma eval_const (env : Env F) (i : ℕ) (c : ℤ) : (const c).eval env i = c := rfl
@[simp] lemma eval_witness (env : Env F) (i c : ℕ) (off : ℤ) :
    (witness c off).eval env i = env.witness c (rowAt env.N i off) := rfl
@[simp] lemma eval_fixed (env : Env F) (i c : ℕ) (off : ℤ) :
    (fixed c off).eval env i = env.fixed c (rowAt env.N i off) := rfl
@[simp] lemma eval_airval (env : Env F) (i a : ℕ) : (airval a).eval env i = env.airval a := rfl
@[simp] lemma eval_pub (env : Env F) (i k : ℕ) : (pub k).eval env i = env.publics k := rfl
@[simp] lemma eval_add (env : Env F) (i : ℕ) (a b : Expr) :
    (a + b).eval env i = a.eval env i + b.eval env i := rfl
@[simp] lemma eval_sub (env : Env F) (i : ℕ) (a b : Expr) :
    (a - b).eval env i = a.eval env i - b.eval env i := rfl
@[simp] lemma eval_mul (env : Env F) (i : ℕ) (a b : Expr) :
    (a * b).eval env i = a.eval env i * b.eval env i := rfl
@[simp] lemma eval_neg (env : Env F) (i : ℕ) (a : Expr) : (-a).eval env i = -a.eval env i := rfl
@[simp] lemma eval_ofNat (env : Env F) (i n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Expr).eval env i = (OfNat.ofNat n : F) := by
  change ((n : ℤ) : F) = _
  rw [Int.cast_natCast]
  rfl
@[simp] lemma eval_zero (env : Env F) (i : ℕ) : (0 : Expr).eval env i = 0 := by
  change ((0 : ℤ) : F) = 0
  simp
@[simp] lemma eval_one (env : Env F) (i : ℕ) : (1 : Expr).eval env i = 1 := by
  change ((1 : ℤ) : F) = 1
  simp

end Expr

namespace BusKind

/-- PIL's sign: `proves` and `free` terms add `+sel`, `assumes` terms add `-sel`. -/
def sign : BusKind → ℤ
  | proves => 1
  | assumes => -1
  | free => 1

end BusKind

/-- The interaction a bus term contributes on row `i`. -/
def BusTerm.eval (t : BusTerm) (env : Env F) (i : ℕ) : Interaction F where
  busId := t.busId
  mult := (t.kind.sign : F) * t.sel.eval env i
  msg := (t.msg.map (·.eval env i)).toArray
  assumeGuarantees := t.kind = .assumes

@[simp] lemma BusTerm.eval_busId (t : BusTerm) (env : Env F) (i : ℕ) :
    (t.eval env i).busId = t.busId := rfl

@[simp] lemma BusTerm.eval_msg_size (t : BusTerm) (env : Env F) (i : ℕ) :
    (t.eval env i).msg.size = t.msg.length := by
  simp [BusTerm.eval]

namespace Air

/-- Every constraint vanishes on every row. -/
def ConstraintsHold (air : Air) (inst : Instance F) : Prop :=
  ∀ c ∈ air.constraints, ∀ i < air.N, c.eval (air.env inst) i = 0

/-- The constraints that hold on one row. Row-local soundness proofs start from this. -/
def RowHolds (air : Air) (inst : Instance F) (i : ℕ) : Prop :=
  ∀ c ∈ air.constraints, c.eval (air.env inst) i = 0

lemma constraintsHold_iff_rowHolds (air : Air) (inst : Instance F) :
    air.ConstraintsHold inst ↔ ∀ i < air.N, air.RowHolds inst i := by
  constructor
  · intro h i hi c hc
    exact h c hc i hi
  · intro h c hc i hi
    exact h i hi c hc

/-- The interactions of row `i`. -/
def rowInteractions (air : Air) (inst : Instance F) (i : ℕ) : List (Interaction F) :=
  air.rowTerms.map (·.eval (air.env inst) i)

/-- The interactions added once for the instance. Their terms read no column, so the row they
are evaluated on does not matter. -/
def instanceInteractions (air : Air) (inst : Instance F) : List (Interaction F) :=
  air.instanceTerms.map (·.eval (air.env inst) 0)

/-- Everything one instance adds to the buses. -/
def interactions (air : Air) (inst : Instance F) : List (Interaction F) :=
  (List.range air.N).flatMap (air.rowInteractions inst) ++ air.instanceInteractions inst

theorem mem_interactions_of_row (air : Air) (inst : Instance F) {i : ℕ} (hi : i < air.N)
    {x : Interaction F} (hx : x ∈ air.rowInteractions inst i) : x ∈ air.interactions inst :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hx⟩)

theorem mem_interactions_of_instance (air : Air) (inst : Instance F) {x : Interaction F}
    (hx : x ∈ air.instanceInteractions inst) : x ∈ air.interactions inst :=
  List.mem_append_right _ hx

/-- An AIR that respects the bus arities produces only messages of the right size. -/
theorem interactions_size (air : Air) (inst : Instance F) {arity : ℕ → ℕ}
    (h : air.RespectsArity arity) : ∀ x ∈ air.interactions inst, x.msg.size = arity x.busId := by
  intro x hx
  simp only [interactions, rowInteractions, instanceInteractions, rowTerms, instanceTerms,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  rcases hx with ⟨_, _, t, ⟨ht, _⟩, rfl⟩ | ⟨t, ⟨ht, _⟩, rfl⟩ <;> simp [h t ht]

/-- With a channel assigned to each bus, every interaction of the instance has its channel's
arity. -/
theorem interactions_sameSize (air : Air) (inst : Instance F) (channel : ℕ → RawChannel F)
    (h : air.RespectsArity (fun b => (channel b).arity)) :
    ∀ x ∈ air.interactions inst, x.SameSize (channel x.busId) :=
  air.interactions_size inst h

end Air

end PilLean
