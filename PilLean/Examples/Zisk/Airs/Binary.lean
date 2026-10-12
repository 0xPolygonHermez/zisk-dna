import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import PilLean.Security.Air
import PilLean.Examples.Zisk.OperationChannel
import PilLean.Examples.Utils.Bytes
import PilLean.Examples.Zisk.Airs.BinaryTable

/-!
# Binary (xor and and)

A cut-down `state-machines/binary/pil/binary.pil`: the binary operations proven by ZisK.

```
airtemplate Binary(const int N = 2**21) {
    col witness bits(7) b_op;
    col witness bits(8) free_in_a[8];
    col witness bits(8) free_in_b[8];
    col witness bits(8) free_in_c[8];

    for (int i = 0; i < 8; i++) {
        lookup_assumes(BINARY_TABLE_ID, [b_op, free_in_a[i], free_in_b[i], free_in_c[i]]);
    }

    expr a[2], b[2], c[2];
    for (int i = 0; i < 2; i++) { a[i] = 0; b[i] = 0; c[i] = 0; }
    for (int i = 0; i < 8; i++) {
        const int byte_weight = 256 ** (i % 4);
        a[i / 4] += byte_weight * free_in_a[i];
        b[i / 4] += byte_weight * free_in_b[i];
        c[i / 4] += byte_weight * free_in_c[i];
    }

    proves_operation(op: b_op, a: a, b: b, c: c);

    airval padding_size;
    assumes_padding_operation(op: OP_XOR, padding_size: padding_size);
}
```

Padding rows are `0 xor 0 = 0`, with `b_op = OP_XOR`.
-/

namespace PilLean.Examples.Zisk

open PilLean.Examples.Utils

open PilLean.Examples.Std

variable {p : ℕ} [Fact p.Prime]

/-- Xor of two 64-bit numbers given as two 32-bit limbs of four bytes each is the bytewise
xor. -/
theorem xor_eight_bytes {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (ha0 : a0 < 2 ^ 8) (ha1 : a1 < 2 ^ 8) (ha2 : a2 < 2 ^ 8) (ha3 : a3 < 2 ^ 8)
    (ha4 : a4 < 2 ^ 8) (ha5 : a5 < 2 ^ 8) (ha6 : a6 < 2 ^ 8) (ha7 : a7 < 2 ^ 8)
    (hb0 : b0 < 2 ^ 8) (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 8) (hb3 : b3 < 2 ^ 8)
    (hb4 : b4 < 2 ^ 8) (hb5 : b5 < 2 ^ 8) (hb6 : b6 < 2 ^ 8) (hb7 : b7 < 2 ^ 8) :
    (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
        2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7)) ^^^
      (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
        2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) =
    (a0 ^^^ b0) + 256 * (a1 ^^^ b1) + 65536 * (a2 ^^^ b2) + 16777216 * (a3 ^^^ b3) +
      2 ^ 32 * ((a4 ^^^ b4) + 256 * (a5 ^^^ b5) + 65536 * (a6 ^^^ b6) + 16777216 * (a7 ^^^ b7)) := by
  have h := xor_bytesValue [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (by simp; omega) (by simp; omega)
  simp only [bytesValue, List.zipWith, mul_zero, add_zero] at h
  have ea : a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
      2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7) =
      a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * (a3 + 2 ^ 8 * (a4 + 2 ^ 8 * (a5 + 2 ^ 8 *
        (a6 + 2 ^ 8 * a7)))))) := by ring
  have eb : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) =
      b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * (b3 + 2 ^ 8 * (b4 + 2 ^ 8 * (b5 + 2 ^ 8 *
        (b6 + 2 ^ 8 * b7)))))) := by ring
  rw [ea, eb, h]
  ring

/-- And of two 64-bit numbers given as two 32-bit limbs of four bytes each is the bytewise
and. -/
theorem and_eight_bytes {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (ha0 : a0 < 2 ^ 8) (ha1 : a1 < 2 ^ 8) (ha2 : a2 < 2 ^ 8) (ha3 : a3 < 2 ^ 8)
    (ha4 : a4 < 2 ^ 8) (ha5 : a5 < 2 ^ 8) (ha6 : a6 < 2 ^ 8) (ha7 : a7 < 2 ^ 8)
    (hb0 : b0 < 2 ^ 8) (hb1 : b1 < 2 ^ 8) (hb2 : b2 < 2 ^ 8) (hb3 : b3 < 2 ^ 8)
    (hb4 : b4 < 2 ^ 8) (hb5 : b5 < 2 ^ 8) (hb6 : b6 < 2 ^ 8) (hb7 : b7 < 2 ^ 8) :
    (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
        2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7)) &&&
      (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
        2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) =
    (a0 &&& b0) + 256 * (a1 &&& b1) + 65536 * (a2 &&& b2) + 16777216 * (a3 &&& b3) +
      2 ^ 32 * ((a4 &&& b4) + 256 * (a5 &&& b5) + 65536 * (a6 &&& b6) + 16777216 * (a7 &&& b7)) := by
  have h := and_bytesValue [a0, a1, a2, a3, a4, a5, a6, a7] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (by simp; omega) (by simp; omega)
  simp only [bytesValue, List.zipWith, mul_zero, add_zero] at h
  have ea : a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 +
      2 ^ 32 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7) =
      a0 + 2 ^ 8 * (a1 + 2 ^ 8 * (a2 + 2 ^ 8 * (a3 + 2 ^ 8 * (a4 + 2 ^ 8 * (a5 + 2 ^ 8 *
        (a6 + 2 ^ 8 * a7)))))) := by ring
  have eb : b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
      2 ^ 32 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) =
      b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * (b3 + 2 ^ 8 * (b4 + 2 ^ 8 * (b5 + 2 ^ 8 *
        (b6 + 2 ^ 8 * b7)))))) := by ring
  rw [ea, eb, h]
  ring

namespace Binary

/-! Witness columns: `b_op` (0), `free_in_a` (1–8), `free_in_b` (9–16), `free_in_c` (17–24). -/

def bOp : Expr := .witness 0 0
def freeA (i : ℕ) : Expr := .witness (1 + i) 0
def freeB (i : ℕ) : Expr := .witness (9 + i) 0
def freeC (i : ℕ) : Expr := .witness (17 + i) 0

/-- Chunk `k` of a byte array: `0 + 1·x[4k] + 2⁸·x[4k+1] + 2¹⁶·x[4k+2] + 2²⁴·x[4k+3]`. -/
def chunk (x : ℕ → Expr) (k : ℕ) : Expr :=
  .add (.add (.add (.add (.const 0) (.mul (.const 1) (x (4 * k))))
      (.mul (.const (2 ^ 8)) (x (4 * k + 1)))) (.mul (.const (2 ^ 16)) (x (4 * k + 2))))
    (.mul (.const (2 ^ 24)) (x (4 * k + 3)))

def lookupTable (i : ℕ) : BusTerm := binaryLookup bOp (freeA i) (freeB i) (freeC i)

def proveOp : BusTerm :=
  provesOperation bOp [chunk freeA 0, chunk freeA 1] [chunk freeB 0, chunk freeB 1]
    [chunk freeC 0, chunk freeC 1]

def padding : BusTerm :=
  assumesPaddingOperation (.const OP_XOR) (paddingSize := .airval 0)

end Binary

open Binary in
def binaryAir : Air where
  name := "Binary"
  N := 2 ^ 21
  witness := ["b_op"] ++ (List.range 8).map (s!"free_in_a[{·}]") ++
    (List.range 8).map (s!"free_in_b[{·}]") ++ (List.range 8).map (s!"free_in_c[{·}]")
  airvals := ["padding_size"]
  busTerms := [lookupTable 0, lookupTable 1, lookupTable 2, lookupTable 3, lookupTable 4, lookupTable 5, lookupTable 6, lookupTable 7,
    proveOp, padding]

/-- Binary is sound in every system that gives the operation bus and the binary table bus their
meanings.

Binary relies on the binary table bus and its spec is `True`, so its soundness reduces to its
interactions meeting their requirements, given that its lookups are honest table rows. On each
row it makes eight lookups and one operation push, and each instance makes one padding term:

* The lookups `[b_op, a_k, b_k, c_k]` are pulls, with no requirement.
* The operation push `[b_op, a, b, c]`, with 32-bit limbs rebuilt from four bytes each, must
  establish the operation's meaning. The lookups say that every `a_k`, `b_k` is a byte and that
  each `[b_op, a_k, b_k, c_k]` is an xor row or an and row of the table. They share the same
  `b_op`, and xor and and are different field elements, so they are all of the kind the first
  one is: say xor, then every `c_k = a_k xor b_k`, and is a byte too. Limbs built from four
  bytes are below `2³²` and their value is the sum of their bytes, the field not wrapping around
  since `p > 2³²`; and xor works byte by byte, so `c = a xor b` on 64-bit values. The same holds
  for and.
* The padding term carries `0 xor 0 = 0`, which is true whatever its multiplicity. -/
theorem binaryAir_soundness (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    binaryAir.Soundness channels [BINARY_TABLE_BUS_ID] fun _ => True := by
  open Binary in
  apply Air.soundness_of_rows
  · -- on row `i`, given the guarantees of the lookups
    intro inst _ hg i hi x hx
    have r : rowAt 2097152 i 0 = i := rowAt_zero hi
    have hp' : OP_XOR < p := by simp [OP_XOR]; omega
    -- every byte triple is in the table, under the row's operation: `a_k`, `b_k` are bytes and
    -- `[b_op, a_k, b_k, c_k]` is an xor row or an and row
    have byte (k : ℕ) (hk : k < 8) :
        (inst.witness (1 + k) i).val < 2 ^ 8 ∧ (inst.witness (9 + k) i).val < 2 ^ 8 ∧
          ((inst.witness 0 i = (OP_XOR : ZMod p) ∧ (inst.witness (17 + k) i).val =
              (inst.witness (1 + k) i).val ^^^ (inst.witness (9 + k) i).val) ∨
            (inst.witness 0 i = (OP_AND : ZMod p) ∧ (inst.witness (17 + k) i).val =
              (inst.witness (1 + k) i).val &&& (inst.witness (9 + k) i).val)) := by
      have g := binaryLookup_guarantees h_table (Air.guarantees_of_rowTerm hg (t := lookupTable k)
        (by interval_cases k <;> simp [Air.rowTerms, binaryAir, lookupTable])
        (by simp [lookupTable]) hi)
      simpa [Expr.eval, Air.env, bOp, freeA, freeB, freeC, rowAt_zero hi] using g
    -- the interaction is one of the row's nine terms
    simp [Air.rowInteractions, Air.rowTerms, binaryAir, lookupTable, proveOp, padding] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    -- the lookups are pulls, with no requirement
    any_goals (exact binaryLookup_requirements h_table _ _ _ _ _ _)
    -- the operation push: its requirement is the operation's meaning on the rebuilt limbs
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, Expr.eval, Air.env,
      bOp, chunk, freeA, freeB, freeC, r]
    -- the operands' limbs being 32-bit is not needed: the bytes give it anyway
    intro _ _ _ _
    -- the first lookup fixes the operation to xor or and, and every other lookup agrees, since
    -- they share `b_op` and the two op codes are different field elements
    have hne := opAnd_ne_opXor (p := p) hp'
    rcases (byte 0 (by omega)).2.2 with ⟨hop, _⟩ | ⟨hop, _⟩
    · -- xor: every byte is xored
      have bytes (k : ℕ) (hk : k < 8) :
          (inst.witness (1 + k) i).val < 2 ^ 8 ∧ (inst.witness (9 + k) i).val < 2 ^ 8 ∧
            (inst.witness (17 + k) i).val =
              (inst.witness (1 + k) i).val ^^^ (inst.witness (9 + k) i).val := by
        obtain ⟨ha, hb, ⟨_, hc⟩ | ⟨hop', _⟩⟩ := byte k hk
        · exact ⟨ha, hb, hc⟩
        · exact absurd (hop'.symm.trans hop) hne
      -- the eight bytes of `a`, `b` and `c`
      obtain ⟨ha0, hb0, hc0⟩ := bytes 0 (by omega)
      obtain ⟨ha1, hb1, hc1⟩ := bytes 1 (by omega)
      obtain ⟨ha2, hb2, hc2⟩ := bytes 2 (by omega)
      obtain ⟨ha3, hb3, hc3⟩ := bytes 3 (by omega)
      obtain ⟨ha4, hb4, hc4⟩ := bytes 4 (by omega)
      obtain ⟨ha5, hb5, hc5⟩ := bytes 5 (by omega)
      obtain ⟨ha6, hb6, hc6⟩ := bytes 6 (by omega)
      obtain ⟨ha7, hb7, hc7⟩ := bytes 7 (by omega)
      simp only [Nat.reduceAdd] at ha0 hb0 hc0 ha1 hb1 hc1 ha2 hb2 hc2 ha3 hb3 hc3 ha4 hb4 hc4 ha5 hb5 hc5 ha6 hb6 hc6 ha7 hb7 hc7
      -- the bytes of `c` are bytes too
      have hc0' : (inst.witness 17 i).val < 2 ^ 8 := by
        rw [hc0]; exact Nat.xor_lt_two_pow ha0 hb0
      have hc1' : (inst.witness 18 i).val < 2 ^ 8 := by
        rw [hc1]; exact Nat.xor_lt_two_pow ha1 hb1
      have hc2' : (inst.witness 19 i).val < 2 ^ 8 := by
        rw [hc2]; exact Nat.xor_lt_two_pow ha2 hb2
      have hc3' : (inst.witness 20 i).val < 2 ^ 8 := by
        rw [hc3]; exact Nat.xor_lt_two_pow ha3 hb3
      have hc4' : (inst.witness 21 i).val < 2 ^ 8 := by
        rw [hc4]; exact Nat.xor_lt_two_pow ha4 hb4
      have hc5' : (inst.witness 22 i).val < 2 ^ 8 := by
        rw [hc5]; exact Nat.xor_lt_two_pow ha5 hb5
      have hc6' : (inst.witness 23 i).val < 2 ^ 8 := by
        rw [hc6]; exact Nat.xor_lt_two_pow ha6 hb6
      have hc7' : (inst.witness 24 i).val < 2 ^ 8 := by
        rw [hc7]; exact Nat.xor_lt_two_pow ha7 hb7
      -- each limb is the sum of its four bytes, with no wrap-around in the field
      simp only [limbs]
      rw [val_bytes4 hp ha0 ha1 ha2 ha3, val_bytes4 hp ha4 ha5 ha6 ha7, val_bytes4 hp hb0 hb1 hb2 hb3,
        val_bytes4 hp hb4 hb5 hb6 hb7, val_bytes4 hp hc0' hc1' hc2' hc3', val_bytes4 hp hc4' hc5' hc6' hc7',
        hop, opSpec_xor hp']
      -- so the result limbs are 32-bit, and the operation works byte by byte
      refine ⟨by omega, by omega, ?_⟩
      rw [xor_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    · -- and: every byte is anded
      have bytes (k : ℕ) (hk : k < 8) :
          (inst.witness (1 + k) i).val < 2 ^ 8 ∧ (inst.witness (9 + k) i).val < 2 ^ 8 ∧
            (inst.witness (17 + k) i).val =
              (inst.witness (1 + k) i).val &&& (inst.witness (9 + k) i).val := by
        obtain ⟨ha, hb, ⟨hop', _⟩ | ⟨_, hc⟩⟩ := byte k hk
        · exact absurd (hop.symm.trans hop') hne
        · exact ⟨ha, hb, hc⟩
      -- the eight bytes of `a`, `b` and `c`
      obtain ⟨ha0, hb0, hc0⟩ := bytes 0 (by omega)
      obtain ⟨ha1, hb1, hc1⟩ := bytes 1 (by omega)
      obtain ⟨ha2, hb2, hc2⟩ := bytes 2 (by omega)
      obtain ⟨ha3, hb3, hc3⟩ := bytes 3 (by omega)
      obtain ⟨ha4, hb4, hc4⟩ := bytes 4 (by omega)
      obtain ⟨ha5, hb5, hc5⟩ := bytes 5 (by omega)
      obtain ⟨ha6, hb6, hc6⟩ := bytes 6 (by omega)
      obtain ⟨ha7, hb7, hc7⟩ := bytes 7 (by omega)
      simp only [Nat.reduceAdd] at ha0 hb0 hc0 ha1 hb1 hc1 ha2 hb2 hc2 ha3 hb3 hc3 ha4 hb4 hc4 ha5 hb5 hc5 ha6 hb6 hc6 ha7 hb7 hc7
      -- the bytes of `c` are bytes too
      have hc0' : (inst.witness 17 i).val < 2 ^ 8 := by
        rw [hc0]; exact Nat.and_lt_two_pow _ hb0
      have hc1' : (inst.witness 18 i).val < 2 ^ 8 := by
        rw [hc1]; exact Nat.and_lt_two_pow _ hb1
      have hc2' : (inst.witness 19 i).val < 2 ^ 8 := by
        rw [hc2]; exact Nat.and_lt_two_pow _ hb2
      have hc3' : (inst.witness 20 i).val < 2 ^ 8 := by
        rw [hc3]; exact Nat.and_lt_two_pow _ hb3
      have hc4' : (inst.witness 21 i).val < 2 ^ 8 := by
        rw [hc4]; exact Nat.and_lt_two_pow _ hb4
      have hc5' : (inst.witness 22 i).val < 2 ^ 8 := by
        rw [hc5]; exact Nat.and_lt_two_pow _ hb5
      have hc6' : (inst.witness 23 i).val < 2 ^ 8 := by
        rw [hc6]; exact Nat.and_lt_two_pow _ hb6
      have hc7' : (inst.witness 24 i).val < 2 ^ 8 := by
        rw [hc7]; exact Nat.and_lt_two_pow _ hb7
      -- each limb is the sum of its four bytes, with no wrap-around in the field
      simp only [limbs]
      rw [val_bytes4 hp ha0 ha1 ha2 ha3, val_bytes4 hp ha4 ha5 ha6 ha7, val_bytes4 hp hb0 hb1 hb2 hb3,
        val_bytes4 hp hb4 hb5 hb6 hb7, val_bytes4 hp hc0' hc1' hc2' hc3', val_bytes4 hp hc4' hc5' hc6' hc7',
        hop, opSpec_and hp']
      -- so the result limbs are 32-bit, and the operation works byte by byte
      refine ⟨by omega, by omega, ?_⟩
      rw [and_eight_bytes ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  · -- the padding: it pulls `padding_size` copies of `0 xor 0 = 0`; whatever its multiplicity,
    -- that message is true
    intro inst _ _ x hx
    simp [Air.instanceInteractions, Air.instanceTerms, binaryAir, lookupTable,
      Binary.proveOp, Binary.padding] at hx
    subst hx
    show Interaction.Requirements (channels OPERATION_BUS_ID) _ _
    rw [h_op]
    intro _ _ _
    simp [BusTerm.eval, Channel.toRaw, operation, Interaction.msgVector, limbs,
      opSpec_xor (show OP_XOR < p by simp [OP_XOR]; omega)]
  · -- the spec is `True`
    intros
    trivial

/-- Binary relies on the binary table bus only, and adds requirements to the operation bus
only. -/
def binaryFormal (channels : Channels (ZMod p))
    (h_op : channels OPERATION_BUS_ID = operation.toRaw)
    (h_table : channels BINARY_TABLE_BUS_ID = binaryTable.toRaw) (hp : 2 ^ 32 < p) :
    FormalAir (ZMod p) channels where
  air := binaryAir
  guaranteeBuses := [BINARY_TABLE_BUS_ID]
  soundness := binaryAir_soundness channels h_op h_table hp
  requirementBuses := [OPERATION_BUS_ID]
  requirementBuses_complete := by
    intro inst _ x hx hbus
    simp only [Air.interactions, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, _, hx⟩ | hx
    · simp [Air.rowInteractions, Air.rowTerms, binaryAir, Binary.lookupTable, Binary.proveOp,
        Binary.padding] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      any_goals (exact binaryLookup_requirements h_table _ _ _ _ _ _)
      simp [BusTerm.eval] at hbus
    · simp [Air.instanceInteractions, Air.instanceTerms, binaryAir, Binary.lookupTable,
        Binary.proveOp, Binary.padding] at hx
      subst hx
      simp [BusTerm.eval] at hbus

end PilLean.Examples.Zisk
