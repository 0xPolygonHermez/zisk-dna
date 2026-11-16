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
Binary AIR looks up. Its rows are `[POS_IND, OP, A, B, CIN, C, FLAGS]`.

```
airtemplate BinaryTable(int N = 0) {
    col fixed A = [0..255]...;
    col fixed B = [0:P2_8..255:P2_8]...;

    // Indicator of the byte position (<=2 bits)
    //  - 2 indicates the first byte
    //  - 1 indicates the last byte
    //  - 0 indicates a middle byte
    col fixed POS_IND = [...];
    col fixed CIN = [...];      // Input carry (<=4 bits)
    col fixed OP = [...];       // Operation opcode

    col fixed C;     // Output C (8 bits)
    col fixed FLAGS; // Combined flags (8 bits): cout + 16*result_is_a + 32*use_first_byte + 64*c_is_signed

    for (int i = 0; i < N; i++) {
        const int [pos_ind, op, a, b, cin] = [POS_IND[i], OP[i], A[i], B[i], CIN[i]];
        const int pfirst = (pos_ind == 2) ? 1 : 0;
        const int plast = (pos_ind == 1) ? 1 : 0;
        int c = 0;
        int cout = 0;
        int result_is_a = 0;
        int use_first_byte = 0;
        int c_is_signed = 0;
        switch (op) {
            case OP_LT_ABS_NP: // |a| < |b| where a < 0 and b > 0
                // |a| = (a ^ 0xFF) + 1, so cin = 0bYX packs the carry X of the comparison and the
                // carry Y of the negation; the first byte starts them at X = 0, Y = 1
                const int clt = pfirst ? 0 : cin & 0x01;
                const int cneg = pfirst ? 1 : (cin & 0x02) >> 1;
                const int _a = (a ^ 0xFF) + cneg;
                const int abs_a = _a & 0xFF;
                if (abs_a < b) { cout = 1; } else if (abs_a == b) { cout = clt; } else { cout = 0; }
                cout += 2*(_a >> 8);
                c = 0;
                use_first_byte = 1;

            case OP_LT_ABS_PN: // |a| < |b| where a > 0 and b < 0
                const int _a = a;
                const int _b = b ^ 0xFF;
                const int sub = pfirst ? _a - (_b + 1) : _a - _b;
                if (sub < 0) { cout = 1; } else if (sub == 0) { cout = cin; } else { cout = 0; }
                c = 0;
                use_first_byte = 1;

            case OP_LTU,OP_LT:
                if (a < b) { cout = 1; } else if (a == b) { cout = cin; } else { cout = 0; }
                c = 0;
                if (op == OP_LT && plast && (a & SIGN_BYTE) != (b & SIGN_BYTE)) {
                    cout = (a & SIGN_BYTE) ? 1 : 0;
                }

            case OP_GT:
                if (a > b) { cout = 1; } else if (a == b) { cout = cin; } else { cout = 0; }
                c = 0;
                if (plast && (a & SIGN_BYTE) != (b & SIGN_BYTE)) {
                    cout = (b & SIGN_BYTE) ? 1 : 0;
                }

            case OP_EQ:
                if (cin == 0 && a == b) { cout = 0; } else { cout = 1; }
                c = 0;
                if (plast) { cout = 1 - cout; }

            case OP_AND: c = a & b;
            case OP_XOR: c = a ^ b;
        }
        C[i] = c;
        FLAGS[i] = cout + 16*result_is_a + 32*use_first_byte + 64*c_is_signed;
    }

    col witness multiplicity;
    lookup_proves(BINARY_TABLE_ID, [POS_IND, OP, A, B, CIN, C, FLAGS], multiplicity);
}
```

The rows of each operation range over every byte `A`, `B`, and over its positions and input
carries: positions 0 and 1 for all of them, and 2 for the two that use the first byte
(`LT_ABS_NP`, `LT_ABS_PN`); carries 0 and 1 for the comparisons, 0 for the bitwise operations, and
0 to 3 for `LT_ABS_NP`, whose carry packs two.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ}

/-- The table's sign extension with zeros: not a ZisK operation, but the high bytes of a 32-bit
one. -/
def OP_SEXT_00 : ℕ := 0x200

/-- The table's sign extension with ones. -/
def OP_SEXT_FF : ℕ := 0x201

/-- The byte operations of the table. -/
def tableOps : List ℕ :=
  [OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN]

/-- `use_first_byte` of an operation: 1 for the comparisons of absolute values, whose first byte
starts their chain differently, 0 for the others. -/
def usesFirstByte (op : ℕ) : ℕ := if op = OP_LT_ABS_NP ∨ op = OP_LT_ABS_PN then 1 else 0

/-- The largest position indicator of an operation's rows: 2 (the first byte) for those that use
the first byte, 1 (the last byte) for the others. -/
def maxPos (op : ℕ) : ℕ := 1 + usesFirstByte op

/-- The largest input carry of an operation's rows: 3 for `LT_ABS_NP`, which packs two carries, 0
for the bitwise operations, 1 for the other comparisons. -/
def maxCin (op : ℕ) : ℕ :=
  if op = OP_LT_ABS_NP then 3 else if op = OP_XOR ∨ op = OP_AND then 0 else 1

/-- What byte operation `op` gives on bytes `a`, `b` and carry `cin`, at position `pos` (2 the
first byte, 1 the last, 0 one in the middle): the result byte and the carry out. -/
def byteOp (op pos a b cin : ℕ) : ℕ × ℕ :=
  if op = OP_XOR then (a ^^^ b, 0)
  else if op = OP_AND then (a &&& b, 0)
  else if op = OP_LTU then (0, ltStep a b cin)
  else if op = OP_LT then (0, if pos = 1 then ltSignedStep a b cin else ltStep a b cin)
  else if op = OP_GT then (0, if pos = 1 then ltSignedStep b a cin else ltStep b a cin)
  else if op = OP_EQ then (0, if pos = 1 then 1 - neStep a b cin else neStep a b cin)
  else if op = OP_LT_ABS_NP then (0, npStep a b (if pos = 2 then 2 else cin))
  else (0, ltStep a (255 - b + if pos = 2 then 1 else 0) cin)

/-- The flags column of a row: its carry out, and `32 · use_first_byte`. -/
def byteFlags (op pos a b cin : ℕ) : ℕ := (byteOp op pos a b cin).2 + 32 * usesFirstByte op

/-- On bytes and an input carry of at most 3, a byte operation gives a byte and a carry of at most
3. -/
theorem byteOp_bound (op pos : ℕ) {a b cin : ℕ} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8)
    (hcin : cin ≤ 3) : (byteOp op pos a b cin).1 < 2 ^ 8 ∧ (byteOp op pos a b cin).2 ≤ 3 := by
  -- every step gives a carry of at most 3 from one of at most 3
  have lt (x y c : ℕ) (hc : c ≤ 3) : ltStep x y c ≤ 3 := by unfold ltStep; split_ifs <;> omega
  have slt (x y c : ℕ) (hc : c ≤ 3) : ltSignedStep x y c ≤ 3 := by
    unfold ltSignedStep signBit; split_ifs <;> first | omega | exact lt x y c hc
  have ne (x y c : ℕ) : neStep x y c ≤ 1 := by unfold neStep; split_ifs <;> omega
  have np (c : ℕ) (hc : c ≤ 3) : npStep a b c ≤ 3 := by
    unfold npStep
    have : ltStep ((255 - a + c / 2) % 2 ^ 8) b (c % 2) ≤ 1 := by
      unfold ltStep; split_ifs <;> omega
    have : (255 - a + c / 2) / 2 ^ 8 ≤ 1 := by omega
    omega
  unfold byteOp
  split_ifs <;> simp only <;>
    first
    | exact ⟨Nat.xor_lt_two_pow ha hb, by omega⟩
    | exact ⟨Nat.and_lt_two_pow _ hb, by omega⟩
    | exact ⟨by norm_num, lt _ _ _ hcin⟩
    | exact ⟨by norm_num, slt _ _ _ hcin⟩
    | exact ⟨by norm_num, by have := ne a b cin; omega⟩
    | exact ⟨by norm_num, np _ (by omega)⟩

/-- A row of the table: `op` is one of its operations, at one of its positions and with one of its
input carries, `a` and `b` are bytes, and `c`, `flags` are what the operation gives on them. -/
def TableRow (pos op a b cin c flags : ℕ) : Prop :=
  op ∈ tableOps ∧ pos ≤ maxPos op ∧ cin ≤ maxCin op ∧ a < 2 ^ 8 ∧ b < 2 ^ 8 ∧
    c = (byteOp op pos a b cin).1 ∧ flags = byteFlags op pos a b cin

/-- Messages `[pos_ind, op, a, b, cin, c, flags]` of the binary table: the rows of the table. -/
def binaryTable : Channel (ZMod p) where
  name := "binary table"
  arity := 7
  Predicate _ v := TableRow v[0].val v[1].val v[2].val v[3].val v[4].val v[5].val v[6].val

/-! ## Looking up the table -/

/-- `lookup_assumes(BINARY_TABLE_ID, [pos_ind, op, a, b, cin, c, flags])` -/
@[simp] def binaryLookup (pos op a b cin c flags : Expr) : BusTerm :=
  lookupAssumes BINARY_TABLE_BUS_ID [pos, op, a, b, cin, c, flags]

/-- What a lookup lets its AIR assume: the message is a row of the table. -/
theorem binaryLookup_guarantees {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    {pos op x y cin z flags : Expr} {env : Env (ZMod p)} {i : ℕ} {publics : ℕ → ZMod p}
    (g : ((binaryLookup pos op x y cin z flags).eval env i).Guarantees
      (channels BINARY_TABLE_BUS_ID) publics) :
    TableRow (pos.eval env i).val (op.eval env i).val (x.eval env i).val (y.eval env i).val
      (cin.eval env i).val (z.eval env i).val (flags.eval env i).val := by
  simpa [binaryTable] using
    BusTerm.assumes_guarantees (t := binaryLookup ..) h_table rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
theorem binaryLookup_requirements {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw)
    (pos op x y cin z flags : Expr) (env : Env (ZMod p)) (i : ℕ) {publics : ℕ → ZMod p} :
    ((binaryLookup pos op x y cin z flags).eval env i).Requirements
      (channels BINARY_TABLE_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := binaryLookup ..) h_table rfl (by simp)

/-! ## The table -/

/-- Column `OP` on row `i`: one block of `2²⁰` rows per operation. -/
def tableOp (i : ℕ) : ℕ := tableOps.getD (i / 2 ^ 20) OP_XOR
/-- Column `A` on row `i`. -/
def tableA (i : ℕ) : ℕ := i % 2 ^ 8
/-- Column `B` on row `i`. -/
def tableB (i : ℕ) : ℕ := i / 2 ^ 8 % 2 ^ 8
/-- Column `POS_IND` on row `i`, clamped to the operation's largest. -/
def tablePos (i : ℕ) : ℕ := min (i / 2 ^ 16 % 4) (maxPos (tableOp i))
/-- Column `CIN` on row `i`, clamped to the operation's largest. -/
def tableCin (i : ℕ) : ℕ := min (i / 2 ^ 18 % 4) (maxCin (tableOp i))
/-- Column `C` on row `i`. -/
def tableC (i : ℕ) : ℕ := (byteOp (tableOp i) (tablePos i) (tableA i) (tableB i) (tableCin i)).1
/-- Column `FLAGS` on row `i`. -/
def tableFlags (i : ℕ) : ℕ := byteFlags (tableOp i) (tablePos i) (tableA i) (tableB i) (tableCin i)

def binaryTableAir : Air where
  name := "BinaryTable"
  N := 2 ^ 23
  witness := ["multiplicity"]
  fixed := [{ name := "POS_IND", value := fun i => (tablePos i : ℤ) },
    { name := "OP", value := fun i => (tableOp i : ℤ) },
    { name := "A", value := fun i => (tableA i : ℤ) },
    { name := "B", value := fun i => (tableB i : ℤ) },
    { name := "CIN", value := fun i => (tableCin i : ℤ) },
    { name := "C", value := fun i => (tableC i : ℤ) },
    { name := "FLAGS", value := fun i => (tableFlags i : ℤ) }]
  busTerms := [lookupProves BINARY_TABLE_BUS_ID [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0,
    .fixed 4 0, .fixed 5 0, .fixed 6 0] (.witness 0 0)]

/-- Every operation of the table is below `2⁸`, and uses the first byte or not. -/
theorem tableOps_facts {op : ℕ} (h : op ∈ tableOps) : op < 2 ^ 8 ∧ usesFirstByte op ≤ 1 := by
  simp [tableOps] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [usesFirstByte, OP_XOR, OP_AND, OP_LTU, OP_LT, OP_GT, OP_EQ, OP_LT_ABS_NP, OP_LT_ABS_PN]

/-- The table is sound in every system that gives its bus the meaning `binaryTable`: row `i`
pushes `[POS_IND, OP, A, B, CIN, C, FLAGS]`, a row of the table by construction, whatever its
multiplicity. The columns are natural numbers read back from the field, which needs every value
below `p`: they are below `2⁸`, so `2⁸ < p` suffices. -/
theorem binaryTableAir_soundness (channels : Channels (ZMod p))
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 8 < p) :
    binaryTableAir.Soundness channels [] fun _ => True := by
  apply Air.soundness_of_rows
  · intro inst _ _ i hi x hx
    simp [Air.rowInteractions, Air.rowTerms, binaryTableAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_table rfl rfl
    intro _
    have hi : i < 2 ^ 23 := hi
    -- every column is below `2⁸`
    have hOp : tableOp i ∈ tableOps := by
      unfold tableOp
      rw [List.getD_eq_getElem _ _ (by simp [tableOps]; omega)]
      exact List.getElem_mem _
    obtain ⟨hOp', hu⟩ := tableOps_facts hOp
    have hA : tableA i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hB : tableB i < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
    have hPos : tablePos i ≤ maxPos (tableOp i) := min_le_right _ _
    have hCin : tableCin i ≤ maxCin (tableOp i) := min_le_right _ _
    have hPos' : tablePos i ≤ 2 := by unfold maxPos at hPos; omega
    have hCin' : tableCin i ≤ 3 := by unfold maxCin at hCin; split_ifs at hCin <;> omega
    obtain ⟨hC, hCout⟩ := byteOp_bound (tableOp i) (tablePos i) hA hB hCin'
    have hFlags : tableFlags i ≤ 35 := by unfold tableFlags byteFlags; omega
    -- so reading them back from the field gives the columns
    have r : rowAt 8388608 i 0 = i := rowAt_zero hi
    simp [binaryTable, Air.env, r, Nat.mod_eq_of_lt (show tableA i < p by omega),
      Nat.mod_eq_of_lt (show tableB i < p by omega), Nat.mod_eq_of_lt (show tablePos i < p by omega),
      Nat.mod_eq_of_lt (show tableCin i < p by omega), Nat.mod_eq_of_lt (show tableOp i < p by omega),
      Nat.mod_eq_of_lt (show tableC i < p by unfold tableC; omega),
      Nat.mod_eq_of_lt (show tableFlags i < p by omega)]
    exact ⟨hOp, hPos, hCin, hA, hB, rfl, rfl⟩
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
