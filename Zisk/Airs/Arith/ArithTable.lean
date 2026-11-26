import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.OperationBus

/-!
# The Arithmetic Table

The combinations of flags Arith may use for each operation, and the slots of the ranges of its
chunks (`Zisk.ArithRangeTable`).

## Differences from ZisK

* The rows are listed (`arithTableRows`) rather than generated: they were checked against ZisK's
  generator outside Lean.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- The rows `(OP, FLAGS, RANGE_AB, RANGE_CD)` of the table. -/
def arithTableRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0xB0, 512, 3, 3), (0xB0, 4608, 3, 3), (0xB1, 0, 3, 3), (0xB1, 4096, 3, 3),
    (0xB3, 2048, 9, 11), (0xB3, 2068, 2, 5), (0xB3, 6144, 9, 11), (0xB3, 6148, 2, 11),
    (0xB4, 2560, 13, 11), (0xB4, 2572, 0, 11), (0xB4, 2580, 7, 5), (0xB4, 2584, 15, 5),
    (0xB4, 6656, 13, 11), (0xB4, 6660, 7, 11), (0xB4, 6664, 15, 11), (0xB5, 2048, 13, 11),
    (0xB5, 2060, 0, 11), (0xB5, 2068, 7, 5), (0xB5, 2072, 15, 5), (0xB5, 6144, 13, 11),
    (0xB5, 6148, 7, 11), (0xB5, 6152, 15, 11), (0xB6, 513, 3, 8), (0xB6, 577, 3, 1),
    (0xB6, 4609, 3, 8), (0xB8, 1026, 3, 3), (0xB8, 1154, 3, 3), (0xB8, 5122, 3, 3),
    (0xB8, 9218, 3, 3), (0xB8, 9346, 3, 3), (0xB8, 13314, 3, 3), (0xB9, 2, 3, 3),
    (0xB9, 130, 3, 3), (0xB9, 4098, 3, 3), (0xB9, 8194, 3, 3), (0xB9, 8322, 3, 3),
    (0xB9, 12290, 3, 3), (0xBA, 3074, 13, 13), (0xBA, 3086, 0, 13), (0xBA, 3126, 7, 0),
    (0xBA, 3130, 15, 0), (0xBA, 3206, 7, 13), (0xBA, 3254, 7, 0), (0xBA, 7170, 13, 13),
    (0xBA, 7178, 15, 13), (0xBA, 7218, 13, 0), (0xBA, 7226, 15, 0), (0xBA, 11266, 13, 13),
    (0xBA, 11278, 0, 13), (0xBA, 11286, 7, 7), (0xBA, 11290, 15, 7), (0xBA, 11398, 7, 13),
    (0xBA, 11550, 0, 7), (0xBA, 15362, 13, 13), (0xBA, 15370, 15, 13), (0xBB, 2050, 13, 13),
    (0xBB, 2062, 0, 13), (0xBB, 2102, 7, 0), (0xBB, 2106, 15, 0), (0xBB, 2182, 7, 13),
    (0xBB, 2230, 7, 0), (0xBB, 6146, 13, 13), (0xBB, 6154, 15, 13), (0xBB, 6194, 13, 0),
    (0xBB, 6202, 15, 0), (0xBB, 10242, 13, 13), (0xBB, 10254, 0, 13), (0xBB, 10262, 7, 7),
    (0xBB, 10266, 15, 7), (0xBB, 10374, 7, 13), (0xBB, 10526, 0, 7), (0xBB, 14338, 13, 13),
    (0xBB, 14346, 15, 13), (0xBC, 1027, 8, 3), (0xBC, 1219, 1, 3), (0xBC, 5123, 8, 3),
    (0xBC, 9219, 8, 3), (0xBC, 9283, 1, 3), (0xBC, 9411, 1, 3), (0xBC, 13315, 8, 3),
    (0xBD, 3, 3, 10), (0xBD, 131, 3, 10), (0xBD, 195, 3, 4), (0xBD, 4099, 3, 10),
    (0xBD, 4163, 3, 4), (0xBD, 8195, 3, 10), (0xBD, 8323, 3, 10), (0xBD, 12291, 3, 10),
    (0xBE, 3075, 12, 12), (0xBE, 3131, 14, 16), (0xBE, 3151, 16, 12), (0xBE, 3191, 6, 16),
    (0xBE, 3271, 6, 12), (0xBE, 3319, 6, 16), (0xBE, 7171, 12, 12), (0xBE, 7179, 14, 12),
    (0xBE, 7219, 12, 16), (0xBE, 7227, 14, 16), (0xBE, 11267, 12, 12), (0xBE, 11291, 14, 6),
    (0xBE, 11343, 16, 12), (0xBE, 11351, 6, 6), (0xBE, 11463, 6, 12), (0xBE, 11615, 16, 6),
    (0xBE, 15363, 12, 12), (0xBE, 15371, 14, 12), (0xBF, 2051, 12, 12), (0xBF, 2063, 16, 12),
    (0xBF, 2167, 6, 16), (0xBF, 2171, 14, 16), (0xBF, 2183, 6, 12), (0xBF, 2295, 6, 16),
    (0xBF, 6147, 12, 12), (0xBF, 6155, 14, 12), (0xBF, 6259, 12, 16), (0xBF, 6267, 14, 16),
    (0xBF, 10243, 12, 12), (0xBF, 10255, 16, 12), (0xBF, 10263, 6, 6), (0xBF, 10267, 14, 6),
    (0xBF, 10375, 6, 12), (0xBF, 10527, 16, 6), (0xBF, 14339, 12, 12), (0xBF, 14347, 14, 12)]

/-- Every entry of the table is below `2¹⁴`. -/
lemma arithTableRows_lt : ∀ r ∈ arithTableRows,
    r.1 < 2 ^ 14 ∧ r.2.1 < 2 ^ 14 ∧ r.2.2.1 < 2 ^ 14 ∧ r.2.2.2 < 2 ^ 14 := by
  decide +kernel

/-- Messages `[op, flags, range_ab, range_cd]` of the arithmetic table: a row of the table. -/
def arithTable : Channel (ZMod p) where
  name := "arith table"
  arity := 4
  Predicate _ v := (v[0].val, v[1].val, v[2].val, v[3].val) ∈ arithTableRows

/-! ## Looking Up the Table -/

/-- `arith_table_assumes(op, m32, div, na, nb, np, nr, sext, div_by_zero, div_overflow, main_mul,
main_div, signed, result_is_zero, remainder_is_zero, range_ab, range_cd)`, with the flags packed. -/
@[simp] def arithTableLookup (op flags rangeAB rangeCD : Expr) : BusTerm :=
  lookupAssumes ARITH_TABLE_BUS_ID [op, flags, rangeAB, rangeCD]

/-- What a lookup lets its AIR assume: its message is a row of the table. -/
lemma arithTableLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw)
    {op flags rangeAB rangeCD : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((arithTableLookup op flags rangeAB rangeCD).eval env i).Guarantees
      (channels ARITH_TABLE_BUS_ID) publics) :
    ((op.eval env i).val, (flags.eval env i).val, (rangeAB.eval env i).val,
      (rangeCD.eval env i).val) ∈ arithTableRows := by
  simpa [arithTable] using
    BusTerm.assumes_guarantees (t := arithTableLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
lemma arithTableLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw) (op flags rangeAB rangeCD : Expr)
    (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((arithTableLookup op flags rangeAB rangeCD).eval env i).Requirements
      (channels ARITH_TABLE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := arithTableLookup ..) h_table rfl (by simp)

/-! ## The Table -/

/-- Row `i` of the table: the `i`-th combination, or the first on a padding row. -/
def arithTableRow (i : ℕ) : ℕ × ℕ × ℕ × ℕ := arithTableRows.getD i (0xB0, 512, 3, 3)

/-- Every row of the table, padding included, is one of its combinations. -/
lemma arithTableRow_mem (i : ℕ) : arithTableRow i ∈ arithTableRows := by
  unfold arithTableRow
  by_cases h : i < arithTableRows.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- The table: one row per combination. -/
def arithTableAir : Air where
  name := "ArithTable"
  N := 128
  witness := ["multiplicity"]
  fixed := [{ name := "OP", value := fun i => ((arithTableRow i).1 : ℤ) },
    { name := "FLAGS", value := fun i => ((arithTableRow i).2.1 : ℤ) },
    { name := "RANGE_AB", value := fun i => ((arithTableRow i).2.2.1 : ℤ) },
    { name := "RANGE_CD", value := fun i => ((arithTableRow i).2.2.2 : ℤ) }]
  busTerms := [lookupProves ARITH_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0]
    (.witness 0 0)]

/-- The table is sound in every system that gives its bus the meaning `arithTable`: row `i`
pushes one of the combinations, whatever its multiplicity. Its entries are natural numbers read
back from the field, below `2¹⁴`. -/
theorem arithTableAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw) (hp : 2 ^ 14 < p) :
    arithTableAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, arithTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have r : rowAt 128 i 0 = i := rowAt_zero hi
    have hmem := arithTableRow_mem i
    obtain ⟨h1, h2, h3, h4⟩ := arithTableRows_lt _ hmem
    simp [arithTable, Air.env, r, Nat.mod_eq_of_lt (show (arithTableRow i).1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.2.1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.2.2 < p by omega)]
    exact hmem
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, arithTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning `arithTable`. -/
def arithTableFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_table : channels ARITH_TABLE_BUS_ID = arithTable.toRaw) (hp : 2 ^ 14 < p) :
    FormalAir (ZMod p) channels commitment where
  air := arithTableAir
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    arithTableAir_soundness channels rank h_table hp

end Zisk
