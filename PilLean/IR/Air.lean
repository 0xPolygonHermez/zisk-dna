import PilLean.IR.Expr

/-!
# AIRs

An AIR as PIL2 describes it before the std library's bus arguments are lowered to stage-2
columns: witness and fixed columns, air values, polynomial constraints, and bus terms.

The bus terms are what `lookup_*`, `permutation_*`, `range_check` and `direct_update_*` add to
a bus. Their meaning is multiset balance (`PilLean.Semantics`); how the std library proves that
balance (LogUp sums, intermediate columns, challenges) is below this IR.

Arrays of columns are flattened: `a[2][2]` is four witness columns. Names are kept for reading
and for emitting pilout later; expressions refer to columns by index.
-/

namespace PilLean

/-- A fixed column with its values given in closed form, as a function of the row. -/
structure FixedColumn where
  name : String
  value : ℕ → ℤ

/-- How a bus term contributes to its bus. -/
inductive BusKind where
  | proves
  | assumes
  /-- the selector is a signed multiplicity chosen by the author -/
  | free
  deriving Repr, DecidableEq

/-- Whether a bus term is added once per row or once per AIR instance. -/
inductive BusScope where
  | row
  | instance
  deriving Repr, DecidableEq

/-- A bus term in the AIR. -/
structure BusTerm where
  /-- Whether this term is added once per row or once per AIR instance. -/
  scope : BusScope := .row
  /-- The kind of contribution this bus term makes. -/
  kind : BusKind
  /-- The bus this term contributes to. -/
  busId : ℕ
  /-- The selector expression for this bus term. -/
  sel : Expr := 1
  /-- The list of message expressions sent by this bus term. -/
  msg : List Expr

structure Air where
  /-- The name of the AIR. -/
  name : String
  /-- The number of rows in the AIR. -/
  N : ℕ
  /-- The list of witness column names. -/
  witness : List String
  /-- The list of fixed columns. -/
  fixed : List FixedColumn := []
  /-- The list of air value names. -/
  airvals : List String := []
  /-- The list of constraints in the AIR. -/
  constraints : List Expr := []
  /-- The list of bus terms in the AIR. -/
  busTerms : List BusTerm := []

namespace Air

def rowTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .row)

def instanceTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .instance)

/-- The buses of all the AIR's bus terms. -/
def buses (air : Air) : List ℕ :=
  air.busTerms.map (·.busId)

/-- The buses the AIR has `assumes` terms on: the only buses where it relies on guarantees. -/
def assumedBuses (air : Air) : List ℕ :=
  (air.busTerms.filter (·.kind = .assumes)).map (·.busId)

def ExprWellScoped (air : Air) (e : Expr) : Prop :=
  e.WellScoped air.witness.length air.fixed.length air.airvals.length

/-- The structural conditions pil2-compiler checks: a positive row count, references in range,
and once-per-instance terms that read no column. -/
structure WellFormed (air : Air) : Prop where
  N_pos : 0 < air.N
  constraints : ∀ c ∈ air.constraints, air.ExprWellScoped c
  sel : ∀ t ∈ air.busTerms, air.ExprWellScoped t.sel
  msg : ∀ t ∈ air.busTerms, ∀ e ∈ t.msg, air.ExprWellScoped e
  instance_degree : ∀ t ∈ air.instanceTerms, t.sel.degree = 0 ∧ ∀ e ∈ t.msg, e.degree = 0

/-- Every bus term sends messages of its bus's arity. The arities come from the channels a
proof assigns to the buses, so this is a condition on the whole system rather than part of
`WellFormed`. It is what makes multiset balance coincide with what LogUp proves, since the
std library's message compression does not encode the length (`PilLean.Bus.Channel`). -/
def RespectsArity (air : Air) (arity : ℕ → ℕ) : Prop :=
  ∀ t ∈ air.busTerms, t.msg.length = arity t.busId

end Air

end PilLean
