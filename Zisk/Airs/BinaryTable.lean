import Mathlib.Data.Nat.Bitwise
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import Zisk.Operations
import PilLean.Utils.Bytes
import PilLean.Utils.ZMod

/-!
# The binary table

A cut-down `state-machines/binary/pil/binary_table.pil`: the table of byte operations that the
Binary AIR looks up.

```
airtemplate BinaryTable(const int N = 2**20) {
    col fixed POS_IND;  // indicates if this is the highest byte
    col fixed OP;       // the operation code
    col fixed A;        // the first operand byte
    col fixed B;        // the second operand byte
    col fixed CIN;      // the input carry
    col fixed C;        // the result byte
    col fixed COUT;     // the carry out

    col witness multiplicity;
    lookup_proves(BINARY_TABLE_ID, [POS_IND, OP, A, B, CIN, C, COUT], multiplicity);
}
```
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- The byte operations of the table. -/
def tableOps : List ℕ := [OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ]

/-- What byte operation `op` gives on bytes `a`, `b` and carry `cin`, on the highest byte if
`last`. -/
def byteOp (op : ℕ) (last : Bool) (a b cin : ℕ) : ℕ × ℕ :=
  if op = OP_XOR then (a ^^^ b, 0)
  else if op = OP_AND then (a &&& b, 0)
  else if op = OP_LTU then (0, ltStep a b cin)
  else if op = OP_LT then (0, if last then ltSignedStep a b cin else ltStep a b cin)
  else (0, if last then 1 - neStep a b cin else neStep a b cin)

/-- On bytes and a carry of 0 or 1, a byte operation gives a byte and a carry of 0 or 1. -/
theorem byteOp_bound (op : ℕ) (last : Bool) {a b cin : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8)
    (hcin : cin ≤ 1) : (byteOp op last a b cin).1 < 2 ^ 8 ∧ (byteOp op last a b cin).2 ≤ 1 := by
  unfold byteOp ltSignedStep ltStep neStep signBit
  split_ifs <;> simp <;>
    first | omega | exact Nat.xor_lt_two_pow ha hb | exact Nat.and_lt_two_pow _ hb

/-- Messages `[pos_ind, op, a, b, cin, c, cout]` of the binary table: `a` and `b` are bytes, `op`
is one of the table's operations, and `c`, `cout` are what it gives on them, on the highest byte
if `pos_ind = 1`. -/
def binaryTable : Channel (ZMod p) where
  name := "binary table"
  arity := 7
  Predicate _ v := v[1].val ∈ tableOps ∧ v[2].val < 2 ^ 8 ∧ v[3].val < 2 ^ 8 ∧
    (v[5].val, v[6].val) = byteOp v[1].val (v[0].val = 1) v[2].val v[3].val v[4].val

/-! ## Looking up the table -/

/-- `lookup_assumes(BINARY_TABLE_ID, [pos_ind, op, a, b, cin, c, cout])` -/
@[simp] def binaryLookup (pos op a b cin c cout : Expr) : BusTerm :=
  lookupAssumes BINARY_TABLE_BUS_ID [pos, op, a, b, cin, c, cout]

/-- What a lookup lets its AIR assume: the operation is one of the table's, the operands are
bytes, and the result and carry out are what the operation gives. -/
theorem binaryLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    {pos op x y cin z cout : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((binaryLookup pos op x y cin z cout).eval env i).Guarantees
      (channels BINARY_TABLE_BUS_ID) publics) :
    (op.eval env i).val ∈ tableOps ∧ (x.eval env i).val < 2 ^ 8 ∧ (y.eval env i).val < 2 ^ 8 ∧
      ((z.eval env i).val, (cout.eval env i).val) =
        byteOp (op.eval env i).val ((pos.eval env i).val = 1) (x.eval env i).val
          (y.eval env i).val (cin.eval env i).val := by
  simpa [binaryTable] using
    BusTerm.assumes_guarantees (t := binaryLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
theorem binaryLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    (pos op x y cin z cout : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((binaryLookup pos op x y cin z cout).eval env i).Requirements
      (channels BINARY_TABLE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := binaryLookup ..) h_table rfl (by simp)

/-! ## The table -/

/-- Column `OP` on row `i`. -/
def tableOp (i : ℕ) : ℕ :=
  if i < 2 ^ 17 then OP_XOR
  else if i < 2 ^ 18 then OP_AND
  else if i < 2 ^ 19 then OP_LTU
  else if i < 2 ^ 19 + 2 ^ 18 then OP_LT
  else OP_EQ
/-- Column `A` on row `i`. -/
def tableA (i : ℕ) : ℕ := i % 2 ^ 8
/-- Column `B` on row `i`. -/
def tableB (i : ℕ) : ℕ := i / 2 ^ 8 % 2 ^ 8
/-- Column `POS_IND` on row `i`. -/
def tablePos (i : ℕ) : ℕ := i / 2 ^ 16 % 2
/-- Column `CIN` on row `i`. -/
def tableCin (i : ℕ) : ℕ := if i < 2 ^ 18 then 0 else i / 2 ^ 17 % 2
/-- Columns `C` and `COUT` on row `i`. -/
def tableOut (i : ℕ) : ℕ × ℕ :=
  byteOp (tableOp i) (tablePos i = 1) (tableA i) (tableB i) (tableCin i)

def binaryTableAir : Air where
  name := "BinaryTable"
  N := 2 ^ 20
  witness := ["multiplicity"]
  fixed := [{ name := "POS_IND", value := fun i => (tablePos i : ℤ) },
    { name := "OP", value := fun i => (tableOp i : ℤ) },
    { name := "A", value := fun i => (tableA i : ℤ) },
    { name := "B", value := fun i => (tableB i : ℤ) },
    { name := "CIN", value := fun i => (tableCin i : ℤ) },
    { name := "C", value := fun i => ((tableOut i).1 : ℤ) },
    { name := "COUT", value := fun i => ((tableOut i).2 : ℤ) }]
  busTerms := [lookupProves BINARY_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0,
    .fixed 4 0, .fixed 5 0, .fixed 6 0] (.witness 0 0)]

/-- The table is sound in every system that gives its bus the meaning `binaryTable`: row `i`
pushes `[POS_IND, OP, A, B, CIN, C, COUT]`, whose last two columns are what the operation gives on
the others, whatever its multiplicity. The columns are natural numbers read back from the field,
which needs every value below `p`: they are bytes or op codes, so `2⁸ < p` suffices. -/
theorem binaryTableAir_soundness (channels : Channels (ZMod p))
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 8 < p) :
    binaryTableAir.Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, binaryTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have hi : i < 2 ^ 20 := hi
    -- every column is below `2⁸`
    have hA : tableA i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hB : tableB i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hPos : tablePos i < 2 := Nat.mod_lt _ (by norm_num)
    have hCin : tableCin i ≤ 1 := by
      unfold tableCin; split_ifs <;> omega
    have hOp : tableOp i ∈ tableOps := by
      unfold tableOp; split_ifs <;> simp [tableOps]
    have hOp' : tableOp i < 2 ^ 8 := by
      unfold tableOp; split_ifs <;> simp [OP_XOR, OP_AND, OP_LTU, OP_LT, OP_EQ]
    obtain ⟨hC, hCout⟩ := byteOp_bound (tableOp i) (tablePos i = 1) hA hB hCin
    change (tableOut i).1 < 2 ^ 8 at hC
    change (tableOut i).2 ≤ 1 at hCout
    -- so reading them back from the field gives the columns
    have r : rowAt 1048576 i 0 = i := rowAt_zero hi
    simp [binaryTable, Air.env, r, Nat.mod_eq_of_lt (show tableA i < p by omega),
      Nat.mod_eq_of_lt (show tableB i < p by omega), Nat.mod_eq_of_lt (show tablePos i < p by omega),
      Nat.mod_eq_of_lt (show tableCin i < p by omega), Nat.mod_eq_of_lt (show tableOp i < p by omega),
      Nat.mod_eq_of_lt (show (tableOut i).1 < p by omega),
      Nat.mod_eq_of_lt (show (tableOut i).2 < p by omega)]
    exact ⟨hOp, hA, hB, rfl⟩
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, binaryTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning `binaryTable`. -/
def binaryTableFormal (channels : Channels (ZMod p))
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 8 < p) :
    FormalAir (ZMod p) channels where
  air := binaryTableAir
  guaranteeBuses := []
  soundness := binaryTableAir_soundness channels h_table hp

end Zisk
