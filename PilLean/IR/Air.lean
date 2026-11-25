import PilLean.IR.Expr

/-!
# AIRs

An AIR describes a table of `N` rows. Its columns are witness columns, filled in by the prover,
fixed columns, known in advance, or cached columns, filled in by the prover and committed apart;
air values are single values the prover chooses once per instance. A valid instance makes every polynomial constraint vanish on every
row, and its bus terms add messages to buses shared with other AIRs.

Expressions refer to columns and air values by index; names are kept only for reading and
for code generation.
-/

namespace PilLean

/-- A fixed column with its values given in closed form, as a function of the row. -/
structure FixedColumn where
  /-- The name of the column. -/
  name : String
  /-- The value of the column at each row. -/
  value : ℕ → ℤ

/-- A cached column. The prover fills it in, like a witness column, but
commits it apart: once per program, in a preprocessing step that hands the commitment to the
verifier. Every proof about the program then opens that same commitment (`Air.Opens`). -/
structure CachedColumn where
  /-- The name of the column. -/
  name : String
  /-- Which column of the commitment it opens. -/
  id : ℕ

/-- Whether a bus term is added once per row or once per AIR instance. -/
inductive BusScope where
  /-- The term is added once per row. -/
  | row
  /-- The term is added once per AIR instance. -/
  | instance
  deriving Repr, DecidableEq

/-- How a bus term contributes to its bus. -/
inductive BusKind where
  /-- A term whose multiplicity counts positively, written `proves` in PIL. -/
  | proves
  /-- A term whose multiplicity counts negatively, written `assumes` in PIL. -/
  | assumes
  deriving Repr, DecidableEq

/-- A bus term in the AIR. -/
structure BusTerm where
  /-- Whether this term is added once per row or once per AIR instance. -/
  scope : BusScope := .row
  /-- The kind of contribution this bus term makes. -/
  kind : BusKind
  /-- The bus this term contributes to. -/
  busId : ℕ
  /-- How many copies of the message this term adds. -/
  mult : Expr := 1
  /-- The list of message expressions sent by this bus term. -/
  msg : List Expr

/-- An AIR, as data: its name, its number of rows, its columns and air values, its polynomial
constraints, and its bus terms. -/
structure Air where
  /-- The name of the AIR. -/
  name : String
  /-- The number of rows in the AIR. -/
  N : ℕ
  /-- The list of witness column names. -/
  witness : List String
  /-- The list of fixed columns. -/
  fixed : List FixedColumn := []
  /-- The list of cached columns. -/
  cached : List CachedColumn := []
  /-- The list of air value names. -/
  airvals : List String := []
  /-- The list of constraints in the AIR. -/
  constraints : List Expr := []
  /-- The list of bus terms in the AIR. -/
  busTerms : List BusTerm := []

namespace Air

/-- The bus terms of the AIR that are added once per row. -/
def rowTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .row)

/-- The bus terms of the AIR that are added once per AIR instance. -/
def instanceTerms (air : Air) : List BusTerm :=
  air.busTerms.filter (·.scope = .instance)

/-- The buses of all the AIR's bus terms. -/
def buses (air : Air) : List ℕ :=
  air.busTerms.map (·.busId)

/-- The buses the AIR has `assumes` terms on: the only buses where it relies on guarantees. -/
def assumedBuses (air : Air) : List ℕ :=
  (air.busTerms.filter (·.kind = .assumes)).map (·.busId)

/-- Every column and air value the expression `e` reads exists in the AIR. -/
def ExprWellScoped (air : Air) (e : Expr) : Prop :=
  e.WellScoped air.witness.length air.fixed.length air.cached.length air.airvals.length

/-- Structural conditions: a positive row count, references in range, and once-per-instance
terms that read no column. -/
structure WellFormed (air : Air) : Prop where
  /-- The AIR has at least one row. -/
  N_pos : 0 < air.N
  /-- Every constraint reads only columns and air values the AIR has. -/
  constraints : ∀ c ∈ air.constraints, air.ExprWellScoped c
  /-- Every multiplicity reads only columns and air values the AIR has. -/
  mult : ∀ t ∈ air.busTerms, air.ExprWellScoped t.mult
  /-- Every message expression reads only columns and air values the AIR has. -/
  msg : ∀ t ∈ air.busTerms, ∀ e ∈ t.msg, air.ExprWellScoped e
  /-- The once-per-instance terms read no column: their multiplicity and message have degree 0. -/
  instance_degree : ∀ t ∈ air.instanceTerms, t.mult.degree = 0 ∧ ∀ e ∈ t.msg, e.degree = 0

/-- Every bus term sends messages of its bus's arity. The arities come from the channels a
proof assigns to the buses, so this is a condition on the whole system rather than part of
`WellFormed`. -/
def RespectsArity (air : Air) (arity : ℕ → ℕ) : Prop :=
  ∀ t ∈ air.busTerms, t.msg.length = arity t.busId

end Air

end PilLean
