import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import PilLean.Security.Air
import Zisk.OperationChannel
import PilLean.Utils.Bytes
import Zisk.Airs.Binary.BinaryRun

/-!
# Binary

The binary operations proven by ZisK, byte by byte against the binary table.

The table carries, in each row, its byte operation's carry out and three flags packed in one value:
`cout + 16·result_is_a + 32·use_first_byte + 64·c_is_signed`. Since every carry is below 16, the
lookups pin the AIR's flags to the table's (`decode_row`). A carry is at most 8 because the next
byte looks it up as an input carry, and the table's input carries are at most 8.

With `mode32 = 0`, the eight bytes run `b_op` on 64-bit values (`binary64`). With `mode32 = 1`,
the low four run it on 32-bit values, byte 3 being the last, and the high four look up the sign
extension that `c_is_signed` picks, which passes the carry on and fills them with `0x00` or `0xFF`
(`binary32`). What the runs compute is in `Zisk.Airs.Binary.BinaryRun`.

Byte 3 of a 32-bit operation looks up position 3, which the table has only for the operations with
a 32-bit variant (`wBaseOps_of_pos3`): so the op code `b_op + 0x10·mode32` the row proves is always a
real one, never the 32-bit "shadow" of an operation that has no 32-bit variant.

## Differences from ZisK

* One operation per row: `lanes_x_row = 1`, and the columns are not indexed by lane.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime]

/-- The limb `x[4k] + 2⁸ x[4k+1] + 2¹⁶ x[4k+2] + 2²⁴ x[4k+3]` of the bytes `x`. -/
def limbOf (x : ℕ → ℕ) (k : ℕ) : ℕ :=
  x (4 * k) + 256 * x (4 * k + 1) + 65536 * x (4 * k + 2) + 16777216 * x (4 * k + 3)

/-- Eight bytes are their two limbs. -/
lemma bytesN_eight (x : ℕ → ℕ) : bytesN x 8 = limbOf x 0 + 2 ^ 32 * limbOf x 1 := by
  simp only [bytesN, limbOf]; ring

/-- Four bytes are their low limb. -/
lemma bytesN_four (x : ℕ → ℕ) : bytesN x 4 = limbOf x 0 := by
  simp only [bytesN, limbOf]; ring

/-- The low 32 bits of eight bytes are the low four. -/
lemma bytesN_eight_mod {x : ℕ → ℕ} (h : ∀ k < 8, x k < 256) :
    bytesN x 8 % 2 ^ 32 = bytesN x 4 := by
  rw [bytesN_eight, ← bytesN_four, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by have := bytesN_lt (x := x) (n := 4) fun k hk => h k (by omega); simpa using this)]

/-- A 64-bit binary operation, run on eight bytes, computes the operation on the 64-bit numbers:
the result limbs, the last carry added to the low one, and the flag. -/
lemma binary64 {op : ℕ} (hop : op ∈ aluOps) {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (h : ∀ k ≤ 7, RunByte op 7 a b c carry cs r k) (hc : ∀ k ≤ 7, c k < 256)
    (hcout : carry 7 ≤ 1) :
    limbOf c 0 + carry 7 + 2 ^ 32 * limbOf c 1 = opResult op (bytesN a 8) (bytesN b 8) ∧
      carry 7 = opFlag op (bytesN a 8) (bytesN b 8) := by
  obtain ⟨e1, e2, -⟩ := binary_run hop (by norm_num) h hc hcout
  obtain ⟨o1, o2⟩ := opResult_of_alu (a := bytesN a 8) (b := bytesN b 8) hop
  rw [o1, o2]
  refine ⟨?_, e2⟩
  rw [show limbOf c 0 + carry 7 + 2 ^ 32 * limbOf c 1 = bytesN c 8 + carry 7 by
    rw [bytesN_eight]; ring]
  exact e1

/-- The 32-bit variant of a binary operation, run on the low four bytes, with the high four the
sign extension `0x00` or `0xFF` of `c_is_signed = s`, which carries the last carry through:
the result is the operation on the low 32 bits, sign-extended unless it is a comparison. -/
lemma binary32 {op : ℕ} (hop : op ∈ wBaseOps) {a b c carry cs : ℕ → ℕ} {r s : ℕ}
    (h : ∀ k ≤ 3, RunByte op 3 a b c carry cs r k) (hc : ∀ k ≤ 3, c k < 256)
    (hcout : carry 3 ≤ 1) (hcs : cs 3 = s)
    (hhigh : c 4 = 255 * s ∧ c 5 = 255 * s ∧ c 6 = 255 * s ∧ c 7 = 255 * s)
    (ha : ∀ k < 8, a k < 256) (hb : ∀ k < 8, b k < 256) :
    limbOf c 0 + carry 3 + 2 ^ 32 * limbOf c 1 = opResult (op + 0x10) (bytesN a 8) (bytesN b 8) ∧
      carry 3 = opFlag (op + 0x10) (bytesN a 8) (bytesN b 8) := by
  have hop' : op ∈ aluOps := by
    simp only [wBaseOps, aluOps, List.mem_cons, List.not_mem_nil, or_false] at hop ⊢; tauto
  obtain ⟨e1, e2, e3⟩ := binary_run hop' (by norm_num) h hc hcout
  obtain ⟨o1, o2⟩ := opResult_of_w (a := bytesN a 8) (b := bytesN b 8) hop
  have e3 := e3 hop
  rw [hcs] at e3
  rw [o1, o2]
  simp only [wResult, bytesN_eight_mod ha, bytesN_eight_mod hb]
  -- the high limb is all zeros or all ones
  have hl1 : limbOf c 1 = s * (2 ^ 32 - 1) := by
    obtain ⟨h4, h5, h6, h7⟩ := hhigh
    simp only [limbOf]; norm_num [h4, h5, h6, h7]; ring
  have hlow : limbOf c 0 + carry 3 = aluResult 32 op (bytesN a 4) (bytesN b 4) := by
    rw [← bytesN_four]; exact e1
  rw [hl1]
  by_cases hcmp : op ∈ cmpOps
  · -- a comparison: no sign extension
    simp only [hcmp, ite_true] at e2 e3 ⊢
    rw [e3, hlow]
    exact ⟨by ring, e2⟩
  · -- otherwise, the high limb is the sign of the result
    simp only [hcmp, ite_false] at e2 e3 ⊢
    rw [e2] at hlow
    refine ⟨?_, e2⟩
    rw [← hlow, add_zero, e3, bytesN_four]
    unfold sext32
    split_ifs <;> omega

/-- Four field elements weighted as bytes read back as the same sum of their values, when that
sum is below `p`. -/
lemma val_limb {x0 x1 x2 x3 : ZMod p}
    (h : x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val < p) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val := by
  rw [← val_natCast_of_lt h]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- The same, with a carry added. -/
lemma val_limb_add {x0 x1 x2 x3 y : ZMod p}
    (h : x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val + y.val < p) :
    (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 + y).val =
      x0.val + 256 * x1.val + 65536 * x2.val + 16777216 * x3.val + y.val := by
  rw [← val_natCast_of_lt h]
  congr 1
  push_cast
  simp only [ZMod.natCast_zmod_val]


/-- A boolean constraint `x * (1 - x) - 0` gives `x = 0` or `x = 1`. -/
lemma bool_cases {x : ZMod p} (h : x * (1 - x) - 0 = 0) : x = 0 ∨ x = 1 := by
  rw [sub_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h).symm

/-- A boolean's value is at most 1. -/
lemma val_le_one_of_cases {x : ZMod p} (h : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rcases h with rfl | rfl <;> simp [ZMod.val_one]

/-- What one lookup of Binary gives. The flags it looks up, `x + 16 r + 32 u + 64 m` with a carry
`x` below 16 and bits `r`, `u`, `m`, are the table's `cout + 16·result_is_a + 32·use_first_byte
+ 64·c_is_signed`: since every carry is below 16, the two decompositions are the same. So the lookup
is a row of the table's byte operation, and `r`, `u` and `m` are its flags. -/
lemma decode_row (hp : 2 ^ 8 < p) {pos op a b cin c x r u m : ZMod p} (hx : x.val ≤ 15)
    (hr : r.val ≤ 1) (hu : u.val ≤ 1) (hm : m.val ≤ 1)
    (h : TableRow pos.val op.val a.val b.val cin.val c.val (x + 16 * r + 32 * u + 64 * m).val) :
    op.val ∈ tableOps ∧ a.val < 256 ∧ b.val < 256 ∧ cin.val ≤ maxCin op.val ∧ c.val < 256 ∧
      u.val = usesFirstByte op.val ∧
      ∃ r' ≤ maxR op.val (lastPos pos.val) cin.val,
        c.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').c ∧
        x.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').cout ∧
        r.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').resultIsA ∧
        m.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').cIsSigned := by
  obtain ⟨hop, -, hcin, ha, hb, r', hr', hc, hflags⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := rowOut_bound hop ha hb hcin hr'
  have hu' := (tableOps_facts hop).2
  -- the flags read back without wrapping around
  have e : x + 16 * r + 32 * u + 64 * m =
      ((x.val + 16 * r.val + 32 * u.val + 64 * m.val : ℕ) : ZMod p) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rw [e, val_natCast_of_lt (by omega)] at hflags
  unfold rowFlags at hflags
  refine ⟨hop, ha, hb, hcin, by omega, by omega, r', hr', hc, by omega, by omega, by omega⟩

/-- The same, for the lookups of the three lowest bytes, whose flags have no sign term. -/
lemma decode_row3 (hp : 2 ^ 8 < p) {pos op a b cin c x r u : ZMod p} (hx : x.val ≤ 15)
    (hr : r.val ≤ 1) (hu : u.val ≤ 1)
    (h : TableRow pos.val op.val a.val b.val cin.val c.val (x + 16 * r + 32 * u).val) :
    op.val ∈ tableOps ∧ a.val < 256 ∧ b.val < 256 ∧ cin.val ≤ maxCin op.val ∧ c.val < 256 ∧
      u.val = usesFirstByte op.val ∧
      ∃ r' ≤ maxR op.val (lastPos pos.val) cin.val,
        c.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').c ∧
        x.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').cout ∧
        r.val = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').resultIsA ∧
        0 = (rowOut op.val (lastPos pos.val) a.val b.val cin.val r').cIsSigned := by
  rw [show x + 16 * r + 32 * u = x + 16 * r + 32 * u + 64 * 0 by ring] at h
  simpa using decode_row hp hx hr hu (by simp) h

/-- A byte of a run, from a decoded lookup at the byte's position and carry in. -/
lemma runByte_of {op m k P Cin : ℕ} {a b c carry cs : ℕ → ℕ} {r : ℕ}
    (hP : P = posAt (usesFirstByte op) m k) (hC : Cin = cinAt carry 0 k) (ha : a k < 256)
    (hb : b k < 256)
    (h : ∃ r' ≤ maxR op P Cin, c k = (rowOut op P (a k) (b k) Cin r').c ∧
      carry k = (rowOut op P (a k) (b k) Cin r').cout ∧
      r = (rowOut op P (a k) (b k) Cin r').resultIsA ∧
      cs k = (rowOut op P (a k) (b k) Cin r').cIsSigned) :
    RunByte op m a b c carry cs r k := by
  subst hP hC; exact ⟨ha, hb, h⟩

/-- A sign extension row passes its carry on, and gives `0x00` or `0xFF` as its `c_is_signed`
says. -/
lemma sext_row {s pos a b cin r' : ℕ} (hs : s ≤ 1) :
    (rowOut (OP_SEXT_00 + s) pos a b cin r').c = 255 * s ∧
      (rowOut (OP_SEXT_00 + s) pos a b cin r').cout = cin ∧
      (rowOut (OP_SEXT_00 + s) pos a b cin r').cIsSigned = s := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl <;>
    simp [rowOut, isMinMax, opcodes]

/-- A row at position 3, the last byte of a 32-bit operation, is one of an operation with a 32-bit
variant: the table has those rows for no other. -/
lemma wBaseOps_of_pos3 {op : ℕ} (h : PosOk op 3) : op ∈ wBaseOps := by
  rcases h with h | h
  · unfold maxPos usesFirstByte at h; split_ifs at h <;> omega
  · exact h.2

/-- The first byte's position, `2·use_first_byte`, is read as itself. -/
lemma lastPos_two_mul (u : ℕ) : lastPos (2 * u) = 2 * u := by
  unfold lastPos; split_ifs <;> omega

namespace Binary

/-! Witness columns: `b_op` (0), `free_in_a` (1–8), `free_in_b` (9–16), `free_in_c` (17–24),
`carry` (25–32), `mode32` (33), `result_is_a` (34), `use_first_byte` (35), `c_is_signed` (36),
`b_op_or_sext` (37), `mode32_and_c_is_signed` (38). -/

/-- Witness column `b_op`: the op code of the operation, without its 32-bit marker. -/
def bOp : Expr := .witness 0 0
/-- Witness column `free_in_a[i]`: byte `i` of the first operand `a`. -/
def freeA (i : ℕ) : Expr := .witness (1 + i) 0
/-- Witness column `free_in_b[i]`: byte `i` of the second operand `b`. -/
def freeB (i : ℕ) : Expr := .witness (9 + i) 0
/-- Witness column `free_in_c[i]`: byte `i` of the result `c`. -/
def freeC (i : ℕ) : Expr := .witness (17 + i) 0
/-- Witness column `carry[i]`: the carry out of byte `i`, the carry into byte `i + 1`; `carry[7]` is
`cout`, the flag of the operation. -/
def carry (i : ℕ) : Expr := .witness (25 + i) 0
/-- Witness column `mode32`: `1` for a 32-bit operation, `0` for a 64-bit one. -/
def mode32 : Expr := .witness 33 0
/-- Witness column `result_is_a`: `1` when the result is `a`, in the `MIN` and `MAX` family. -/
def resultIsA : Expr := .witness 34 0
/-- Witness column `use_first_byte`: `1` when the operation uses the first byte, as `LT_ABS_NP` and
`LT_ABS_PN` do. -/
def useFirstByte : Expr := .witness 35 0
/-- Witness column `c_is_signed`: the sign bit of the result `c`, as the table gives it on the last
byte. -/
def cIsSigned : Expr := .witness 36 0
/-- Witness column `b_op_or_sext`: the operation of the high four bytes: `b_op` in 64-bit mode, and
in 32-bit mode `OP_SEXT_FF` or `OP_SEXT_00`, as `c_is_signed` says. -/
def bOpOrSext : Expr := .witness 37 0
/-- Witness column `mode32_and_c_is_signed`: `mode32 * c_is_signed`. -/
def mode32AndCIsSigned : Expr := .witness 38 0

/-- `mode64 = 1 - mode32` -/
def mode64 : Expr := .sub (.const 1) mode32

/-- `cout = carry[7]` -/
def cout : Expr := carry 7

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := .sub (.mul x (.sub (.const 1) x)) (.const 0)

/-- `b_op_or_sext <== mode32 * (c_is_signed * (OP_SEXT_FF - OP_SEXT_00) + OP_SEXT_00 - b_op) + b_op`
-/
def bOpOrSextDef : Expr :=
  .sub bOpOrSext (.add (.mul mode32 (.sub (.add (.mul cIsSigned
    (.const (OP_SEXT_FF - OP_SEXT_00))) (.const OP_SEXT_00)) bOp)) bOp)

/-- `mode32_and_c_is_signed <== mode32 * c_is_signed` -/
def mode32AndCIsSignedDef : Expr := .sub mode32AndCIsSigned (.mul mode32 cIsSigned)

/-- The position indicator of byte `k`: `2*use_first_byte` on the lowest byte, `3*mode32` on
byte 3, the last byte of a 32-bit operation, `mode64` on the highest, 0 on the others. -/
def pos (k : ℕ) : Expr :=
  if k = 0 then .mul (.const 2) useFirstByte
  else if k = 3 then .mul (.const 3) mode32
  else if k = 7 then mode64
  else .const 0

/-- The operation of byte `k`: `b_op` on the low half, `b_op_or_sext` on the high one. -/
def opOf (k : ℕ) : Expr := if k < 4 then bOp else bOpOrSext

/-- The carry into byte `k`: 0 into the lowest byte, `carry[k-1]` into the others. -/
def cin (k : ℕ) : Expr := if k = 0 then .const 0 else carry (k - 1)

/-- The flags of byte `k`: `carry[k] + 16*result_is_a + 32*use_first_byte`, plus
`64*mode32_and_c_is_signed` from byte 3 on, and `64*c_is_signed` on the highest. -/
def flags (k : ℕ) : Expr :=
  if k < 3 then .add (.add (carry k) (.mul (.const 16) resultIsA)) (.mul (.const 32) useFirstByte)
  else .add (.add (.add (carry k) (.mul (.const 16) resultIsA)) (.mul (.const 32) useFirstByte))
    (.mul (.const 64) (if k = 7 then cIsSigned else mode32AndCIsSigned))

/-- Chunk `k` of a byte array: `0 + 1·x[4k] + 2⁸·x[4k+1] + 2¹⁶·x[4k+2] + 2²⁴·x[4k+3]`. -/
def chunk (x : ℕ → Expr) (k : ℕ) : Expr :=
  .add (.add (.add (.add (.const 0) (.mul (.const 1) (x (4 * k))))
      (.mul (.const (2 ^ 8)) (x (4 * k + 1)))) (.mul (.const (2 ^ 16)) (x (4 * k + 2))))
    (.mul (.const (2 ^ 24)) (x (4 * k + 3)))

/-- `lookup_assumes(BINARY_TABLE_ID, [pos, op, free_in_a[k], free_in_b[k], cin, free_in_c[k],
flags])` -/
def lookupTable (k : ℕ) : BusTerm :=
  binaryLookup (pos k) (opOf k) (freeA k) (freeB k) (cin k) (freeC k) (flags k)

/-- `proves_operation(op: b_op + 0x10 * mode32, a: a, b: b, c: c, flag: cout)`, with
`c[0] += cout` -/
def proveOp : BusTerm :=
  provesOperation (.add bOp (.mul (.const 0x10) mode32)) [chunk freeA 0, chunk freeA 1]
    [chunk freeB 0, chunk freeB 1] [.add (chunk freeC 0) cout, chunk freeC 1] cout

/-- `assumes_padding_operation(op: OP_ADD, padding_size:)` -/
def padding : BusTerm :=
  assumesPaddingOperation (.const OP_ADD) (paddingSize := .airval 0)

end Binary

open Binary in
/-- Binary, as data: its 39 witness columns, its air value `padding_size`, its constraints and its
bus terms, transcribed from ZisK's PIL in `pil/binary.pil`. -/
def binaryAir : Air where
  name := "Binary"
  N := 2 ^ 21
  witness := ["b_op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++
    (List.range 8).map (s!"free_in_b[{·}]") ++ (List.range 8).map (s!"free_in_c[{·}]") ++
    (List.range 8).map (s!"carry[{·}]") ++
    ["mode32", "result_is_a", "use_first_byte", "c_is_signed", "b_op_or_sext",
      "mode32_and_c_is_signed"]
  airvals := ["padding_size"]
  constraints := [boolean mode32, boolean cout, boolean resultIsA, boolean useFirstByte,
    boolean cIsSigned, bOpOrSextDef, mode32AndCIsSignedDef]
  busTerms := [lookupTable 0, lookupTable 1, lookupTable 2, lookupTable 3, lookupTable 4,
    lookupTable 5, lookupTable 6, lookupTable 7, proveOp, padding]

/-- A row of the table gives a byte. -/
lemma tableRow_c_lt {pos op a b cin c flags : ℕ} (h : TableRow pos op a b cin c flags) :
    c < 256 := by
  obtain ⟨hop, -, hcin, ha, hb, r', hr', hc, -⟩ := h
  rw [hc]; exact (rowOut_bound hop ha hb hcin hr').1

open Binary in
/-- The constraints of a row: its flags are bits, and `b_op_or_sext` and
`mode32_and_c_is_signed` are what they define. -/
lemma binaryAir_row_constraints {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : binaryAir.ConstraintsHold publics inst)
    {i : ℕ} (hi : i < binaryAir.N) :
    (inst.witness 33 i = 0 ∨ inst.witness 33 i = 1) ∧
      (inst.witness 32 i = 0 ∨ inst.witness 32 i = 1) ∧
      (inst.witness 34 i = 0 ∨ inst.witness 34 i = 1) ∧
      (inst.witness 35 i = 0 ∨ inst.witness 35 i = 1) ∧
      (inst.witness 36 i = 0 ∨ inst.witness 36 i = 1) ∧
      inst.witness 37 i = inst.witness 33 i * (inst.witness 36 i * 1 + 512 - inst.witness 0 i) +
        inst.witness 0 i ∧
      inst.witness 38 i = inst.witness 33 i * inst.witness 36 i := by
  have cst (e : Expr) (he : e ∈ binaryAir.constraints) : e.eval
    (binaryAir.env publics inst) i = 0 :=
    hc e he i hi
  refine ⟨bool_cases ?_, bool_cases ?_, bool_cases ?_, bool_cases ?_, bool_cases ?_, ?_, ?_⟩
  · simpa [boolean, mode32, Air.eval_witness_cur _ _ hi] using
      cst (boolean mode32) (by simp [binaryAir])
  · simpa [boolean, cout, carry, Air.eval_witness_cur _ _ hi] using
      cst (boolean cout) (by simp [binaryAir])
  · simpa [boolean, resultIsA, Air.eval_witness_cur _ _ hi] using
      cst (boolean resultIsA) (by simp [binaryAir])
  · simpa [boolean, useFirstByte, Air.eval_witness_cur _ _ hi] using
      cst (boolean useFirstByte) (by simp [binaryAir])
  · simpa [boolean, cIsSigned, Air.eval_witness_cur _ _ hi] using
      cst (boolean cIsSigned) (by simp [binaryAir])
  · have h := cst bOpOrSextDef (by simp [binaryAir])
    simp [bOpOrSextDef, bOpOrSext, mode32, cIsSigned, bOp, OP_SEXT_FF, OP_SEXT_00,
      Air.eval_witness_cur _ _ hi] at h
    linear_combination h
  · have h := cst mode32AndCIsSignedDef (by simp [binaryAir])
    simp [mode32AndCIsSignedDef, mode32AndCIsSigned, mode32, cIsSigned,
      Air.eval_witness_cur _ _ hi] at h
    linear_combination h

open Binary in
/-- The lookups of a row, read back as rows of the table. -/
lemma binaryAir_row_lookups {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) {publics : ℕ → ZMod p}
    {inst : Instance (ZMod p)} {sel : Interaction (ZMod p) → Prop}
    (hg : binaryAir.Guarantees channels publics inst sel)
    (hsel : ∀ y, y.busId = BINARY_TABLE_BUS_ID → sel y) {i : ℕ} (hi : i < binaryAir.N) :
    let w := fun c => inst.witness c i
    TableRow (2 * w 35).val (w 0).val (w 1).val (w 9).val (0 : ZMod p).val (w 17).val
        (w 25 + 16 * w 34 + 32 * w 35).val ∧
      TableRow (0 : ZMod p).val (w 0).val (w 2).val (w 10).val (w 25).val (w 18).val
        (w 26 + 16 * w 34 + 32 * w 35).val ∧
      TableRow (0 : ZMod p).val (w 0).val (w 3).val (w 11).val (w 26).val (w 19).val
        (w 27 + 16 * w 34 + 32 * w 35).val ∧
      TableRow (3 * w 33).val (w 0).val (w 4).val (w 12).val (w 27).val (w 20).val
        (w 28 + 16 * w 34 + 32 * w 35 + 64 * w 38).val ∧
      TableRow (0 : ZMod p).val (w 37).val (w 5).val (w 13).val (w 28).val (w 21).val
        (w 29 + 16 * w 34 + 32 * w 35 + 64 * w 38).val ∧
      TableRow (0 : ZMod p).val (w 37).val (w 6).val (w 14).val (w 29).val (w 22).val
        (w 30 + 16 * w 34 + 32 * w 35 + 64 * w 38).val ∧
      TableRow (0 : ZMod p).val (w 37).val (w 7).val (w 15).val (w 30).val (w 23).val
        (w 31 + 16 * w 34 + 32 * w 35 + 64 * w 38).val ∧
      TableRow (1 - w 33).val (w 37).val (w 8).val (w 16).val (w 31).val (w 24).val
        (w 32 + 16 * w 34 + 32 * w 35 + 64 * w 36).val := by
  have g (k : ℕ) (hk : k < 8) := binaryLookup_guarantees h_table
    (Air.guarantees_of_rowTerm hg (t := lookupTable k)
      (by interval_cases k <;> simp [Air.rowTerms, binaryAir, lookupTable]) hi (hsel _ rfl))
  have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num)
  have g2 := g 2 (by norm_num); have g3 := g 3 (by norm_num)
  have g4 := g 4 (by norm_num); have g5 := g 5 (by norm_num)
  have g6 := g 6 (by norm_num); have g7 := g 7 (by norm_num)
  simp only [pos, opOf, cin, flags, freeA, freeB, freeC, carry, bOp, bOpOrSext, mode32, mode64,
    resultIsA, useFirstByte, cIsSigned, mode32AndCIsSigned, Expr.eval_mul', Expr.eval_add',
    Expr.eval_sub', Expr.eval_const, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
    Air.eval_witness_cur _ _ hi, reduceIte, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero] at g0 g1 g2 g3 g4 g5 g6 g7
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩

/-- `x + 16` read back, for `x` below `2¹⁰`. -/
lemma val_add16 (hp : 2 ^ 11 < p) {x : ZMod p} (hx : x.val < 2 ^ 10) :
    (x + 16 * 1).val = x.val + 16 := by
  rw [show x + 16 * 1 = ((x.val + 16 : ℕ) : ZMod p) by push_cast; simp,
    val_natCast_of_lt (by omega)]

open Binary in
/-- On every row, the pushed op code `b_op + 0x10·mode32` is not `PUBOUT`: `b_op` is one of the
table's operations and `mode32` a bit, and no table operation is at `0xA0` or `0x90`. -/
lemma binaryAir_row_op {channels : Channels (ZMod p)}
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p)
    {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} (hc : binaryAir.ConstraintsHold publics inst)
    {sel : Interaction (ZMod p) → Prop} (hg : binaryAir.Guarantees channels publics inst sel)
    (hsel : ∀ y, y.busId = BINARY_TABLE_BUS_ID → sel y) {i : ℕ} (hi : i < binaryAir.N) :
    (inst.witness 0 i + 16 * inst.witness 33 i).val ≠ OP_PUBOUT := by
  obtain ⟨bm32, -⟩ := binaryAir_row_constraints hc hi
  have hop := (binaryAir_row_lookups h_table hg hsel hi).1.1
  simp only at hop
  have hlt := (tableOps_facts hop).1
  rcases bm32 with h | h <;> rw [h]
  · simp only [mul_zero, add_zero]
    intro e; rw [e] at hop; revert hop; decide
  · rw [val_add16 (by omega) hlt]
    intro e
    have : (inst.witness 0 i).val = 0x90 := by simp [OP_PUBOUT] at e; omega
    rw [this] at hop; revert hop; decide

/-- An operation at a position of 1 or more is not a sign extension: those sit at position 0 only. -/
lemma mem_aluOps_of_row {pos op a b cin c flags : ℕ} (h : TableRow pos op a b cin c flags)
    (hpos : 1 ≤ pos) : op ∈ aluOps := by
  obtain ⟨hop, hpos' | ⟨-, hw⟩, -⟩ := h
  · simp only [tableOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; simp [maxPos, isSext, opcodes] at hpos'; omega)
  · simp only [wBaseOps, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The result of a run is a comparison bit with no result bytes, or result bytes with no carry:
so the low limb plus the last carry stays below `2³²`. -/
lemma low_limb_lt {op m : ℕ} {a b c carry cs : ℕ → ℕ} (h : RunResult op m a b c carry cs)
    (hcout : carry m ≤ 1) (hc : ∀ k < 4, c k < 256) (hm : 3 ≤ m) :
    limbOf c 0 + carry m < 2 ^ 32 := by
  obtain ⟨e1, e2, -⟩ := h
  have hl : limbOf c 0 < 2 ^ 32 := by
    have := hc 0 (by omega); have := hc 1 (by omega); have := hc 2 (by omega)
    have := hc 3 (by omega); norm_num [limbOf]; omega
  by_cases hcmp : op ∈ cmpOps
  · -- a comparison: no result bytes
    simp only [hcmp, ite_true] at e2
    have hz : bytesN c (m + 1) = 0 := by omega
    have : limbOf c 0 = 0 := by
      have h4 : bytesN c 4 ≤ bytesN c (m + 1) := by
        clear e1 e2 hz hcout hcmp hl
        induction m, hm using Nat.le_induction with
        | base => rfl
        | succ n _ ih =>
          rw [show bytesN c (n + 1 + 1) = bytesN c (n + 1) + 256 ^ (n + 1) * c (n + 1) from rfl]
          omega
      rw [← bytesN_four]; omega
    omega
  · simp only [hcmp, ite_false] at e2
    omega

/-- What Binary needs of the rank: the binary table below the operations. -/
def BinaryRanks (rank : Rank (ZMod p)) : Prop :=
  ∀ m m', rank BINARY_TABLE_BUS_ID m < rank OPERATION_BUS_ID m'

/-- Binary is sound in every system that gives the operation bus and the binary table bus their
meanings.

Binary relies on the binary table bus and its spec is `True`, so its soundness reduces to its
interactions meeting their requirements, given that its lookups are rows of the table. On each
row it makes eight lookups and one operation push, and each instance makes one padding term:

* The lookups are pulls, with no requirement.
* The operation push `[b_op + 0x10·mode32, a, b, c, cout]` must establish the operation's meaning.
  By the booleanity constraints, the flags are bits; each carry is an input carry of the next
  lookup, so at most 8; so `decode_row` reads every lookup as a row of the table's byte operation
  at the byte's position. With `mode32 = 0`, the eight bytes run `b_op` (`binary64`). With
  `mode32 = 1`, the low four run `b_op` with byte 3 as the last, and the high four look up the
  sign extension `b_op_or_sext` that `c_is_signed` picks, which passes the carry on and fills
  them with `0x00` or `0xFF` (`binary32`). On an operation that is not modelled there, `OpSpec`
  asks for nothing. The limbs are rebuilt from four bytes each, and the field does not wrap
  around, since `p > 2³²`.
* The padding term carries `0 + 0 = 0` with flag 0, which is true whatever its multiplicity. -/
theorem binaryAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p)
    (h_rank : BinaryRanks rank) :
    binaryAir.Soundness channels rank fun _ _ => True := by
  open Binary in
  apply Air.soundness_of_rows
  · -- on row `i`, given the constraints and the guarantees of the lookups below the push
    intro _ inst hc i hi x hx hg
    -- the interaction is one of the row's terms
    simp [Air.rowInteractions, Air.rowTerms, binaryAir, lookupTable, proveOp, padding] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the lookups are pulls, with no requirement
    any_goals (exact binaryLookup_requirements h_table _ _ _ _ _ _ _ _ _)
    -- the operation push: the lookups are below it
    have hp8 : 2 ^ 8 < p := by omega
    have : Fact (1 < p) := ⟨by omega⟩
    have r : rowAt 2097152 i 0 = i := rowAt_zero hi
    obtain ⟨bm32, bcout, br, bu, bcs, hbos, hm32cs⟩ := binaryAir_row_constraints hc hi
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ :=
      binaryAir_row_lookups h_table hg (fun y hy => by rw [hy]; exact h_rank _ _) hi
    simp only at g0 g1 g2 g3 g4 g5 g6 g7
    have hr := val_le_one_of_cases br
    have hu := val_le_one_of_cases bu
    have hcs := val_le_one_of_cases bcs
    -- the bytes are bytes
    have ha0 := g0.2.2.2.1; have ha1 := g1.2.2.2.1; have ha2 := g2.2.2.2.1
    have ha3 := g3.2.2.2.1; have ha4 := g4.2.2.2.1; have ha5 := g5.2.2.2.1
    have ha6 := g6.2.2.2.1; have ha7 := g7.2.2.2.1
    have hb0 := g0.2.2.2.2.1; have hb1 := g1.2.2.2.2.1; have hb2 := g2.2.2.2.2.1
    have hb3 := g3.2.2.2.2.1; have hb4 := g4.2.2.2.2.1; have hb5 := g5.2.2.2.2.1
    have hb6 := g6.2.2.2.2.1; have hb7 := g7.2.2.2.2.1
    have hc0 := tableRow_c_lt g0; have hc1 := tableRow_c_lt g1; have hc2 := tableRow_c_lt g2
    have hc3 := tableRow_c_lt g3; have hc4 := tableRow_c_lt g4; have hc5 := tableRow_c_lt g5
    have hc6 := tableRow_c_lt g6; have hc7 := tableRow_c_lt g7
    -- each carry is an input carry of the next byte, so at most 8; the last one is a bit
    have hx0 := le_eight_of_maxCin g1.2.2.1
    have hx1 := le_eight_of_maxCin g2.2.2.1
    have hx2 := le_eight_of_maxCin g3.2.2.1
    have hx3 := le_eight_of_maxCin g4.2.2.1
    have hx4 := le_eight_of_maxCin g5.2.2.1
    have hx5 := le_eight_of_maxCin g6.2.2.1
    have hx6 := le_eight_of_maxCin g7.2.2.1
    have hx7 := val_le_one_of_cases bcout
    -- the three lowest bytes run `b_op`
    obtain ⟨hop, -, -, -, -, hu0, d0⟩ := decode_row3 hp8 (by omega) hr hu g0
    obtain ⟨-, -, -, -, -, -, d1⟩ := decode_row3 hp8 (by omega) hr hu g1
    obtain ⟨-, -, -, -, -, -, d2⟩ := decode_row3 hp8 (by omega) hr hu g2
    have hpos0 : (2 * inst.witness 35 i).val = 2 * usesFirstByte (inst.witness 0 i).val := by
      rw [← hu0]
      rcases bu with h | h <;> rw [h]
      · simp
      · rw [mul_one, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num,
          val_natCast_of_lt (by omega), ZMod.val_one]
    rw [hpos0, lastPos_two_mul] at d0
    simp only [ZMod.val_zero] at d0 d1 d2
    -- its requirement is the operation's meaning on the rebuilt limbs
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval, Air.env,
      bOp, mode32, chunk, freeA, freeB, freeC, carry, cout, r]
    -- the operands' limbs being 32-bit is not needed: the bytes give it anyway
    intro _ _ _ _ _
    -- each limb is the sum of its four bytes, with no wrap-around in the field
    simp only [limbs, OpSpec]
    rw [val_limb_add (by omega), val_limb (x0 := inst.witness 21 i) (by omega),
      val_limb (x0 := inst.witness 1 i) (by omega), val_limb (x0 := inst.witness 5 i) (by omega),
      val_limb (x0 := inst.witness 9 i) (by omega), val_limb (x0 := inst.witness 13 i) (by omega)]
    have hop' := (tableOps_facts hop).1
    -- the bytes, as numbers
    set av : ℕ → ℕ := fun k => (inst.witness (1 + k) i).val with hav
    set bv : ℕ → ℕ := fun k => (inst.witness (9 + k) i).val with hbv
    set cv : ℕ → ℕ := fun k => (inst.witness (17 + k) i).val with hcv
    set kv : ℕ → ℕ := fun k => (inst.witness (25 + k) i).val with hkv
    have hav8 : ∀ k < 8, av k < 256 := fun k hk => by
      interval_cases k <;> simpa [hav] using ‹_›
    have hbv8 : ∀ k < 8, bv k < 256 := fun k hk => by
      interval_cases k <;> simpa [hbv] using ‹_›
    have hcv8 : ∀ k ≤ 7, cv k < 256 := fun k hk => by
      interval_cases k <;> simpa [hcv] using ‹_›
    have eA : bytesN av 8 = (inst.witness 1 i).val + 256 * (inst.witness 2 i).val +
        65536 * (inst.witness 3 i).val + 16777216 * (inst.witness 4 i).val + 2 ^ 32 *
        ((inst.witness 5 i).val + 256 * (inst.witness 6 i).val + 65536 * (inst.witness 7 i).val +
          16777216 * (inst.witness 8 i).val) := by
      simp only [bytesN_eight, limbOf, hav]
    have eB : bytesN bv 8 = (inst.witness 9 i).val + 256 * (inst.witness 10 i).val +
        65536 * (inst.witness 11 i).val + 16777216 * (inst.witness 12 i).val + 2 ^ 32 *
        ((inst.witness 13 i).val + 256 * (inst.witness 14 i).val +
          65536 * (inst.witness 15 i).val + 16777216 * (inst.witness 16 i).val) := by
      simp only [bytesN_eight, limbOf, hbv]
    have eC0 : limbOf cv 0 = (inst.witness 17 i).val + 256 * (inst.witness 18 i).val +
        65536 * (inst.witness 19 i).val + 16777216 * (inst.witness 20 i).val := by
      simp only [limbOf, hcv]
    have eC1 : limbOf cv 1 = (inst.witness 21 i).val + 256 * (inst.witness 22 i).val +
        65536 * (inst.witness 23 i).val + 16777216 * (inst.witness 24 i).val := by
      simp only [limbOf, hcv]
    rw [← eA, ← eB]
    rcases bm32 with h0 | h1
    · -- 64-bit: the eight bytes run `b_op`
      rw [h0] at hbos hm32cs g3 g7 ⊢
      simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero] at hbos hm32cs g3 g7 ⊢
      rw [hbos, hm32cs] at g4 g5 g6
      rw [hm32cs] at g3
      rw [hbos] at g7
      have hA := mem_aluOps_of_row g7 (by rw [ZMod.val_one])
      obtain ⟨-, -, -, -, -, -, d3⟩ := decode_row hp8 (by omega) hr hu (by simp) g3
      obtain ⟨-, -, -, -, -, -, d4⟩ := decode_row hp8 (by omega) hr hu (by simp) g4
      obtain ⟨-, -, -, -, -, -, d5⟩ := decode_row hp8 (by omega) hr hu (by simp) g5
      obtain ⟨-, -, -, -, -, -, d6⟩ := decode_row hp8 (by omega) hr hu (by simp) g6
      obtain ⟨-, -, -, -, -, -, d7⟩ := decode_row hp8 (by omega) hr hu hcs g7
      simp only [ZMod.val_zero, ZMod.val_one] at d3 d4 d5 d6 d7
      have run : ∀ k ≤ 7, RunByte (inst.witness 0 i).val 7 av bv cv kv
          (fun k => if k = 7 then (inst.witness 36 i).val else 0) (inst.witness 34 i).val k := by
        intro k hk
        interval_cases k
        · exact runByte_of (by simp [posAt]) rfl (hav8 0 (by norm_num)) (hbv8 0 (by norm_num)) d0
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 1 (by norm_num)) (hbv8 1 (by norm_num)) d1
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 2 (by norm_num)) (hbv8 2 (by norm_num)) d2
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 3 (by norm_num)) (hbv8 3 (by norm_num)) d3
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 4 (by norm_num)) (hbv8 4 (by norm_num)) d4
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 5 (by norm_num)) (hbv8 5 (by norm_num)) d5
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 6 (by norm_num)) (hbv8 6 (by norm_num)) d6
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 7 (by norm_num)) (hbv8 7 (by norm_num)) d7
      have hres := binary_run hA (by norm_num) run hcv8 hx7
      have hlow := low_limb_lt hres hx7 (fun k hk => hcv8 k (by omega)) (by norm_num)
      obtain ⟨e1, e2⟩ := binary64 hA run hcv8 hx7
      rw [eC0] at hlow
      rw [eC0, eC1] at e1
      refine ⟨by simpa [hkv] using hlow, by omega, ?_, ?_, ?_⟩
      · rw [← e1]
      · rw [show (inst.witness 32 i) = ((inst.witness 32 i).val : ZMod p) by simp, ← e2]
      · exact opPublic_of_ne (fun e => absurd (e ▸ hA) (by decide))
    · -- 32-bit: the low four bytes run `b_op`, the high four extend its sign
      rw [h1] at hbos hm32cs g3 g7 ⊢
      have hbos' : inst.witness 37 i = inst.witness 36 i + 512 := by rw [hbos]; ring
      rw [one_mul] at hm32cs
      rw [hbos', hm32cs] at g4 g5 g6
      rw [hm32cs] at g3
      rw [hbos', sub_self] at g7
      -- byte 3 is at position 3, the last byte of a 32-bit operation
      have h3 : ((3 : ZMod p) * 1).val = 3 := by
        rw [mul_one, show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_num, val_natCast_of_lt (by omega)]
      have hW := wBaseOps_of_pos3 (h3 ▸ g3.2.1)
      have hA := mem_aluOps_of_row g3 (by rw [h3]; norm_num)
      -- the high bytes look up the sign extension `c_is_signed` picks
      have hsx : (inst.witness 36 i + 512).val = OP_SEXT_00 + (inst.witness 36 i).val := by
        rw [show inst.witness 36 i + 512 = (((inst.witness 36 i).val + 512 : ℕ) : ZMod p) by
          push_cast; simp, val_natCast_of_lt (by omega)]
        simp [OP_SEXT_00]; ring
      obtain ⟨-, -, -, -, -, -, d3⟩ := decode_row hp8 (by omega) hr hu hcs g3
      obtain ⟨-, -, -, -, -, -, d4⟩ := decode_row hp8 (by omega) hr hu hcs g4
      obtain ⟨-, -, -, -, -, -, d5⟩ := decode_row hp8 (by omega) hr hu hcs g5
      obtain ⟨-, -, -, -, -, -, d6⟩ := decode_row hp8 (by omega) hr hu hcs g6
      obtain ⟨-, -, -, -, -, -, d7⟩ := decode_row hp8 (by omega) hr hu hcs g7
      rw [h3] at d3
      rw [hsx] at d4 d5 d6 d7
      obtain ⟨r4, -, ec4, ek4, -, -⟩ := d4
      obtain ⟨r5, -, ec5, ek5, -, -⟩ := d5
      obtain ⟨r6, -, ec6, ek6, -, -⟩ := d6
      obtain ⟨r7, -, ec7, ek7, -, -⟩ := d7
      rw [(sext_row hcs).1] at ec4 ec5 ec6 ec7
      rw [(sext_row hcs).2.1] at ek4 ek5 ek6 ek7
      -- the low four bytes run `b_op`, byte 3 being the last
      have run : ∀ k ≤ 3, RunByte (inst.witness 0 i).val 3 av bv cv kv
          (fun k => if k = 3 then (inst.witness 36 i).val else 0) (inst.witness 34 i).val k := by
        intro k hk
        interval_cases k
        · exact runByte_of (by simp [posAt]) rfl (hav8 0 (by norm_num)) (hbv8 0 (by norm_num)) d0
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 1 (by norm_num)) (hbv8 1 (by norm_num)) d1
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 2 (by norm_num)) (hbv8 2 (by norm_num)) d2
        · exact runByte_of (by simp [posAt, lastPos]) rfl (hav8 3 (by norm_num)) (hbv8 3 (by norm_num)) d3
      have hc4 : ∀ k ≤ 3, cv k < 256 := fun k hk => hcv8 k (by omega)
      have hk3 : (inst.witness 32 i).val = (inst.witness 28 i).val := by omega
      have hcout3 : kv 3 ≤ 1 := show (inst.witness 28 i).val ≤ 1 by omega
      have hres := binary_run hA (by norm_num) run hc4 hcout3
      have hlow := low_limb_lt hres hcout3 (fun k hk => hcv8 k (by omega)) le_rfl
      rw [eC0] at hlow
      refine ⟨by rw [hk3]; simpa [hkv] using hlow, by omega, ?_⟩
      rw [val_add16 (by omega) hop']
      obtain ⟨e1, e2⟩ := binary32 hW run hc4 hcout3 rfl
        ⟨by simpa [hcv] using ec4, by simpa [hcv] using ec5, by simpa [hcv] using ec6,
          by simpa [hcv] using ec7⟩ hav8 hbv8
      rw [eC0, eC1] at e1
      refine ⟨?_, ?_, opPublic_of_ne ?_⟩
      · rw [hk3, ← e1]
      · rw [show (inst.witness 32 i) = ((inst.witness 28 i).val : ZMod p) by
          rw [← hk3]; simp, ← e2]
      · simp only [wBaseOps, List.mem_cons, List.not_mem_nil, or_false, opcodes] at hW
        simp only [opcodes]; omega
  · -- the padding: it pulls `padding_size` copies of `0 + 0 = 0`; whatever its multiplicity,
    -- that message is true
    intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, binaryAir, lookupTable,
      Binary.proveOp, Binary.padding] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs]
    intro _
    have h := opResult_of_alu (op := OP_ADD) (a := 0) (b := 0) (by simp [aluOps])
    exact (opSpec_iff (by omega) (by simp [supportedOps, aluOps])).2
      ⟨by rw [h.1]; simp [aluResult, opcodes], by rw [h.2]; simp [cmpOps, opcodes],
        opPublic_of_ne (by simp [opcodes])⟩
  · -- the spec is `True`
    intros
    trivial


/-- Binary: it needs `BinaryRanks` of the rank. -/
def binaryFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    FormalAir (ZMod p) channels commitment where
  air := binaryAir
  ranks := BinaryRanks
  soundness rank h := Air.soundness_of_cached_nil rfl <|
    binaryAir_soundness channels rank h_op h_table hp h

end Zisk
