import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.Operations

/-!
# The arithmetic table

A cut-down `state-machines/arith/pil/arith_table.pil`: the combinations of flags Arith may use for
each operation, and the slots of the ranges of its chunks (`Zisk.ArithRangeTable`).

```
airtemplate ArithTable(int N = 0) {
    col fixed OP;
    col fixed FLAGS;
    col fixed RANGE_AB;
    col fixed RANGE_CD;

    // for each operation, every combination of its flags na, nb, np, nr, sext, div_by_zero,
    // div_overflow, result_is_zero and remainder_is_zero that the filters let through:
    //   FLAGS = m32 + 2 * div + 4 * na + 8 * nb + 16 * np + 32 * nr + 64 * sext +
    //           128 * div_by_zero + 256 * div_overflow + 512 * main_mul + 1024 * main_div +
    //           2048 * signed + 4096 * result_is_zero + 8192 * remainder_is_zero
    //   RANGE_AB, RANGE_CD: the slots of the ranges of a3, a1, b3, b1 and of c3, c1, d3, d1

    col witness multiplicity;
    lookup_proves(ARITH_TABLE_ID, mul: multiplicity, expressions: [OP, FLAGS, RANGE_AB, RANGE_CD]);
}

function arith_table_assumes(const expr op, const expr flag_m32, const expr flag_div, ...,
                             const expr range_ab, const expr range_cd) {
    lookup_assumes(ARITH_TABLE_ID, expressions: [op, flag_m32 + 2 * flag_div + ... +
                                                 8192 * flag_remainder_is_zero,
                                                 range_ab, range_cd]);
}
```

ZisK's table holds the rows of its 14 multiplications and divisions. This one holds the 25 rows of
the six multiplications, `MULU`, `MULUH`, `MULSUH`, `MUL`, `MULH` and `MUL_W`, as the PIL
generator gives them: Arith does not divide yet. On these rows `div`, `nr`, `div_by_zero`,
`div_overflow`, `main_div` and `remainder_is_zero` are 0. Padding rows repeat the first row, as in
ZisK.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- The rows `(OP, FLAGS, RANGE_AB, RANGE_CD)` of the table. -/
def arithTableRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0xb0, 512, 3, 3), (0xb0, 4608, 3, 3),
    (0xb1, 0, 3, 3), (0xb1, 4096, 3, 3),
    (0xb3, 2048, 9, 11), (0xb3, 2068, 2, 5), (0xb3, 6144, 9, 11), (0xb3, 6148, 2, 11),
    (0xb4, 2560, 13, 11), (0xb4, 2572, 0, 11), (0xb4, 2580, 7, 5), (0xb4, 2584, 15, 5),
    (0xb4, 6656, 13, 11), (0xb4, 6660, 7, 11), (0xb4, 6664, 15, 11),
    (0xb5, 2048, 13, 11), (0xb5, 2060, 0, 11), (0xb5, 2068, 7, 5), (0xb5, 2072, 15, 5),
    (0xb5, 6144, 13, 11), (0xb5, 6148, 7, 11), (0xb5, 6152, 15, 11),
    (0xb6, 513, 3, 8), (0xb6, 577, 3, 1), (0xb6, 4609, 3, 8)]

/-- Every entry of the table is below `2¹⁴`. -/
theorem arithTableRows_lt : ∀ r ∈ arithTableRows,
    r.1 < 2 ^ 14 ∧ r.2.1 < 2 ^ 14 ∧ r.2.2.1 < 2 ^ 14 ∧ r.2.2.2 < 2 ^ 14 := by
  decide

/-- Messages `[op, flags, range_ab, range_cd]` of the arithmetic table: a row of the table. -/
def arithTable : Channel (ZMod p) where
  name := "arith table"
  arity := 4
  Predicate _ v := (v[0].val, v[1].val, v[2].val, v[3].val) ∈ arithTableRows

/-! ## Looking up the table -/

/-- `arith_table_assumes(op, m32, div, na, nb, np, nr, sext, div_by_zero, div_overflow, main_mul,
main_div, signed, result_is_zero, remainder_is_zero, range_ab, range_cd)`, with the flags packed. -/
@[simp] def arithTableLookup (op flags rangeAB rangeCD : Expr) : BusTerm :=
  lookupAssumes ARITH_TABLE_ID [op, flags, rangeAB, rangeCD]

/-- What a lookup lets its AIR assume: its message is a row of the table. -/
theorem arithTableLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw)
    {op flags rangeAB rangeCD : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((arithTableLookup op flags rangeAB rangeCD).eval env i).Guarantees
      (channels ARITH_TABLE_ID) publics) :
    ((op.eval env i).val, (flags.eval env i).val, (rangeAB.eval env i).val,
      (rangeCD.eval env i).val) ∈ arithTableRows := by
  simpa [arithTable] using
    BusTerm.assumes_guarantees (t := arithTableLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
theorem arithTableLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw) (op flags rangeAB rangeCD : Expr)
    (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((arithTableLookup op flags rangeAB rangeCD).eval env i).Requirements
      (channels ARITH_TABLE_ID) publics :=
  BusTerm.assumes_requirements (t := arithTableLookup ..) h_table rfl (by simp)

/-! ## The table -/

/-- Row `i` of the table: the `i`-th combination, or the first on a padding row. -/
def arithTableRow (i : ℕ) : ℕ × ℕ × ℕ × ℕ := arithTableRows.getD i (0xb0, 512, 3, 3)

/-- Every row of the table, padding included, is one of its combinations. -/
theorem arithTableRow_mem (i : ℕ) : arithTableRow i ∈ arithTableRows := by
  unfold arithTableRow
  by_cases h : i < arithTableRows.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    decide

/-- The table: one row per combination, on 32 rows. -/
def arithTableAir : Air where
  name := "ArithTable"
  N := 32
  witness := ["multiplicity"]
  fixed := [{ name := "OP", value := fun i => ((arithTableRow i).1 : ℤ) },
    { name := "FLAGS", value := fun i => ((arithTableRow i).2.1 : ℤ) },
    { name := "RANGE_AB", value := fun i => ((arithTableRow i).2.2.1 : ℤ) },
    { name := "RANGE_CD", value := fun i => ((arithTableRow i).2.2.2 : ℤ) }]
  busTerms := [lookupProves ARITH_TABLE_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0]
    (.witness 0 0)]

/-- The table is sound in every system that gives its bus the meaning `arithTable`: row `i`
pushes one of the combinations, whatever its multiplicity. Its entries are natural numbers read
back from the field, below `2¹⁴`. -/
theorem arithTableAir_soundness (channels : Channels (ZMod p))
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw) (hp : 2 ^ 14 < p) :
    arithTableAir.Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, arithTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have r : rowAt 32 i 0 = i := rowAt_zero hi
    have hmem := arithTableRow_mem i
    obtain ⟨h1, h2, h3, h4⟩ := arithTableRows_lt _ hmem
    simp [arithTable, Air.env, r, Nat.mod_eq_of_lt (show (arithTableRow i).1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.2.1 < p by omega),
      Nat.mod_eq_of_lt (show (arithTableRow i).2.2.2 < p by omega)]
    exact hmem
  · intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, arithTableAir] at hx
  · intros
    trivial

/-- The table as a formal AIR of any system that gives its bus the meaning `arithTable`. -/
def arithTableFormal (channels : Channels (ZMod p))
    (h_table : channels ARITH_TABLE_ID = arithTable.toRaw) (hp : 2 ^ 14 < p) :
    FormalAir (ZMod p) channels where
  air := arithTableAir
  guaranteeBuses := []
  soundness := arithTableAir_soundness channels h_table hp

end Zisk
