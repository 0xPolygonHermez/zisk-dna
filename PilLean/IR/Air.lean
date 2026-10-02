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

/-- How a bus term contributes to its bus. PIL's sign convention: a `proves` or `free` term
adds `+sel`, an `assumes` term adds `-sel`. -/
inductive BusKind where
  | proves
  | assumes
  /-- the selector is a signed multiplicity chosen by the author -/
  | free
  deriving Repr, DecidableEq

/-- Whether a bus term is added once per row or once per AIR instance.

PIL2's std library adds a term once per instance when it is a direct update
(`direct_update_*`), and also when its selector and all its expressions have degree 0.
The scope is recorded explicitly so the semantics does not depend on that configuration. -/
inductive BusScope where
  | row
  | instance
  deriving Repr, DecidableEq

structure BusTerm where
  kind : BusKind
  /-- the PIL opid -/
  bus : ℕ
  scope : BusScope := .row
  sel : Expr := 1
  msg : List Expr

structure Air where
  name : String
  /-- number of rows; PIL2 requires a power of two -/
  N : ℕ
  witness : List String
  fixed : List FixedColumn := []
  airvals : List String := []
  /-- each constraint is asserted to be zero on every row -/
  constraints : List Expr := []
  busTerms : List BusTerm := []

namespace Air

def rowTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .row)

def instanceTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .instance)

/-- The buses of all the AIR's bus terms. -/
def buses (air : Air) : List ℕ :=
  air.busTerms.map (·.bus)

/-- The buses the AIR has `assumes` terms on: the only buses where it relies on guarantees. -/
def assumedBuses (air : Air) : List ℕ :=
  (air.busTerms.filter (·.kind = .assumes)).map (·.bus)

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
  ∀ t ∈ air.busTerms, t.msg.length = arity t.bus

end Air

end PilLean
