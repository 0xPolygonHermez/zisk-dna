import Mathlib.Data.Nat.Bitwise
import PilLean.Security.Air
import PilLean.Examples.Std.Lookup
import PilLean.Examples.Zisk.Operations
import PilLean.Examples.Utils.ZMod

/-!
# The binary table

A cut-down `state-machines/binary/pil/binary_table.pil`: the table of byte operations that the
Binary AIR looks up, here with xor and and.

```
airtemplate BinaryTable(const int N = 2**17) {
    col fixed OP = [OP_XOR:2**16, OP_AND:2**16];
    col fixed A = [0..255]...;              // i % 256
    col fixed B = [0:256..255:256]...;      // i / 256 % 256
    col fixed C;                            // A ^ B on the xor rows, A & B on the and rows
    col witness multiplicity;
    lookup_proves(BINARY_TABLE_ID, [OP, A, B, C], multiplicity);
}
```

The first 2¹⁶ rows hold every pair of bytes with their xor, the next 2¹⁶ with their and.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

variable {p : ℕ}

/-- Messages `[op, a, b, c]` of the binary table: `a` and `b` are bytes, and the message is a
row of one of the table's operations, xor or and.

Saying which operations the table holds is part of the meaning, not only what each one
computes: a lookup with any other operation code cannot balance, and an AIR that looks up the
table with an operation column (Binary's `b_op`) learns from it that the column holds one of
these. -/
def binaryTable : Channel (ZMod p) where
  name := "binary table"
  arity := 4
  Guarantees v := v[1].val < 2 ^ 8 ∧ v[2].val < 2 ^ 8 ∧
    ((v[0] = (OP_XOR : ZMod p) ∧ v[3].val = v[1].val ^^^ v[2].val) ∨
      (v[0] = (OP_AND : ZMod p) ∧ v[3].val = v[1].val &&& v[2].val))

/-! ## Looking up the table -/

/-- `lookup_assumes(BINARY_TABLE_ID, [op, a, b, c])` -/
@[simp] def binaryLookup (op a b c : Expr) : BusTerm :=
  lookupAssumes BINARY_TABLE_BUS_ID [op, a, b, c]

/-- What a lookup lets its AIR assume: the operands are bytes, and the operation is consistent
with the corresponding result. -/
theorem binaryLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    {op x y z : Expr} {env : Env (ZMod p)} {i : ℕ}
    (g : ((binaryLookup op x y z).eval env i).Guarantees
      (channels (binaryLookup op x y z).busId)) :
    (x.eval env i).val < 2 ^ 8 ∧ (y.eval env i).val < 2 ^ 8 ∧
      ((op.eval env i = (OP_XOR : ZMod p) ∧
          (z.eval env i).val = (x.eval env i).val ^^^ (y.eval env i).val) ∨
        (op.eval env i = (OP_AND : ZMod p) ∧
          (z.eval env i).val = (x.eval env i).val &&& (y.eval env i).val)) := by
  simp only [binaryLookup, lookupAssumes] at g
  rw [h_table] at g
  simpa [Interaction.Guarantees, BusTerm.eval, BusKind.sign, Channel.toRaw, binaryTable,
    Interaction.msgVector, Interaction.SameSize] using g

/-- A lookup is a pull: it adds no requirement. -/
theorem binaryLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    (op x y z : Expr) (env : Env (ZMod p)) (i : ℕ) :
    ((binaryLookup op x y z).eval env i).Requirements
      (channels (binaryLookup op x y z).busId) := by
  simp only [binaryLookup, lookupAssumes]
  rw [h_table]
  intro _ hne
  simp [BusTerm.eval, BusKind.sign] at hne

/-! ## The table -/

/-- Column `OP` on row `i`. -/
def tableOp (i : ℕ) : ℕ := if i < 2 ^ 16 then OP_XOR else OP_AND
/-- Column `A` on row `i`. -/
def tableA (i : ℕ) : ℕ := i % 2 ^ 8
/-- Column `B` on row `i`. -/
def tableB (i : ℕ) : ℕ := i / 2 ^ 8 % 2 ^ 8
/-- Column `C` on row `i`. -/
def tableC (i : ℕ) : ℕ := if i < 2 ^ 16 then tableA i ^^^ tableB i else tableA i &&& tableB i

def binaryTableAir : Air where
  name := "BinaryTable"
  N := 2 ^ 17
  witness := ["multiplicity"]
  fixed := [{ name := "OP", value := fun i => (tableOp i : ℤ) },
    { name := "A", value := fun i => (tableA i : ℤ) },
    { name := "B", value := fun i => (tableB i : ℤ) },
    { name := "C", value := fun i => (tableC i : ℤ) }]
  busTerms := [lookupProves BINARY_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0]
    (.witness 0 0)]

/-- The table is sound in every system that gives its bus the meaning `binaryTable`. -/
theorem binaryTableAir_soundness (channels : Channels (ZMod p))
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 8 < p) :
    binaryTableAir.Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, binaryTableAir] at hx
    subst hx
    show Interaction.Requirements (channels BINARY_TABLE_BUS_ID) _
    rw [h_table]
    intro _ _ _
    have hi : i < 131072 := hi
    have r : rowAt 131072 i 0 = i := rowAt_zero hi
    have hA : tableA i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hB : tableB i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hC : tableC i < 2 ^ 8 := by
      unfold tableC
      split
      · exact Nat.xor_lt_two_pow hA hB
      · exact Nat.and_lt_two_pow _ hB
    simp [BusTerm.eval, Channel.toRaw, binaryTable, Interaction.msgVector, Air.env, r,
      Nat.mod_eq_of_lt (show tableA i < p by omega),
      Nat.mod_eq_of_lt (show tableB i < p by omega), Nat.mod_eq_of_lt (show tableC i < p by omega)]
    refine ⟨hA, hB, ?_⟩
    by_cases h : i < 65536
    · left
      simp [tableOp, tableC, h]
    · right
      simp [tableOp, tableC, h]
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

end PilLean.Examples.Zisk
