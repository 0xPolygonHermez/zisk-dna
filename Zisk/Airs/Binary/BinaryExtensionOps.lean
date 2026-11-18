import PilLean.Utils.ByteRuns
import PilLean.Utils.Windows
import Zisk.Airs.Binary.BinaryExtensionTable

/-!
# Binary Extension, on numbers

What a row of Binary Extension computes, on numbers. A row looks up each byte `a j` of its operand
at its offset `j`, and the table gives the byte's part of the result, `extOut op j (a j) b acc`,
in two halves. The result is the sum of the parts, half by half.

Each part lands in its own window of bits (`PilLean.Utils.Window`), so the halves add without
carries, below `2³²` each, and make the whole result (`LaneOk`). For each operation, the windows
and the value of the parts give what ZisK's emulator computes (`extResult`):

* the shifts: byte `j`'s part is the byte shifted to its place, `[8j + s, 8j + s + 8)` for a shift
  left, the parts of `SRA` filling the top with the sign of the last byte;
* the 32-bit shifts and the sign extensions: the parts of a 32-bit value, sign-extended one by one,
  only one of them having the sign bit (`sext_sum_of_windows`).
-/

namespace Zisk

open PilLean.Utils

open Finset

/-! ## From the table's bitwise operations to arithmetic -/

/-- `b & LS_6_BITS`, the low 6 bits. -/
theorem and_ls6 (b : ℕ) : b &&& LS_6_BITS = b % 64 := Nat.and_two_pow_sub_one_eq_mod b 6

/-- `b & LS_5_BITS`, the low 5 bits. -/
theorem and_ls5 (b : ℕ) : b &&& LS_5_BITS = b % 32 := Nat.and_two_pow_sub_one_eq_mod b 5

/-- `x & MASK_32`, the low 32 bits. -/
theorem and_mask32 (x : ℕ) : x &&& MASK_32 = x % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod x 32

/-- `x & MASK_64`, the low 64 bits. -/
theorem and_mask64 (x : ℕ) : x &&& MASK_64 = x % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod x 64

/-- `a & SIGN_BYTE`, the sign of a byte. -/
theorem and_sign_byte {a : ℕ} (ha : a < 256) : a &&& SIGN_BYTE ≠ 0 ↔ 128 ≤ a := by
  rw [show SIGN_BYTE = 2 ^ 7 by rfl, and_two_pow_ne_zero]; omega

/-- `o & SIGN_32_BIT`, the sign of a 32-bit value. -/
theorem and_sign32 {o : ℕ} (ho : o < 2 ^ 32) : o &&& SIGN_32_BIT ≠ 0 ↔ 2 ^ 31 ≤ o := by
  rw [show SIGN_32_BIT = 2 ^ 31 by rfl, and_two_pow_ne_zero]; omega

/-- The generator's sign extension of a 32-bit value is `sextW`. -/
theorem sextOut32_eq {o : ℕ} (ho : o < 2 ^ 32) : sextOut32 o = sextW o := by
  unfold sextOut32 sextW
  by_cases h : 2 ^ 31 ≤ o
  · rw [ite_eq_left ((and_sign32 ho).2 h), ite_eq_right (by omega),
      show SE_MASK_32 = 2 ^ 32 * (2 ^ 32 - 1) by norm_num [SE_MASK_32], Nat.lor_comm,
      or_eq_add_of_lt ho]
    omega
  · rw [ite_eq_right (fun e => h ((and_sign32 ho).1 e)), ite_eq_left (by omega)]

/-- `sext32` is `sextW`. -/
theorem sext32_eq_sextW (x : ℕ) : sext32 x = sextW x := rfl

/-! ## A lane -/

/-- What a row needs of the parts `outs j` of its eight bytes: the sums of their low and high
halves are below `2³²`, and together make `r`. -/
def LaneOk (outs : ℕ → ℕ) (r : ℕ) : Prop :=
  ∑ j ∈ range 8, outs j % 2 ^ 32 < 2 ^ 32 ∧ ∑ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 < 2 ^ 32 ∧
    ∑ j ∈ range 8, outs j % 2 ^ 32 + 2 ^ 32 * ∑ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = r

/-- The high half of a part, from its low 64 bits. -/
theorem div_mod_eq (x : ℕ) : x / 2 ^ 32 % 2 ^ 32 = x % 2 ^ 64 / 2 ^ 32 := by
  rw [show (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mod_mul_right_div_self]

/-- **A lane of 64-bit parts in consecutive windows.** If the low 64 bits of the parts lie in
consecutive windows and sum to `r`, the lane gives `r`. -/
theorem laneOk_of_windows {outs t : ℕ → ℕ} {r : ℕ} (hmono : ∀ j < 8, t j ≤ t (j + 1))
    (htop : t 8 ≤ 64) (hw : ∀ j < 8, Window (t j) (t (j + 1)) (outs j % 2 ^ 64))
    (hr : ∑ j ∈ range 8, outs j % 2 ^ 64 = r) : LaneOk outs r := by
  obtain ⟨h1, h2, h3⟩ := halves_of_windows hmono htop hw
  have e1 : ∀ j, outs j % 2 ^ 64 % 2 ^ 32 = outs j % 2 ^ 32 := fun j =>
    Nat.mod_mod_of_dvd _ (by norm_num)
  simp only [e1, ← div_mod_eq] at h1 h2 h3
  exact ⟨h1, h2, h3.trans hr⟩

/-- **A lane of sign-extended 32-bit parts.** If the parts are the sign extensions of parts `o j`
of a 32-bit value, in consecutive windows, the lane gives the sign extension of their sum. -/
theorem laneOk_of_sext {outs t o : ℕ → ℕ} (hmono : ∀ j < 8, t j ≤ t (j + 1)) (htop : t 8 ≤ 32)
    (hw : ∀ j < 8, Window (t j) (t (j + 1)) (o j)) (hout : ∀ j < 8, outs j % 2 ^ 64 = sextW (o j)) :
    LaneOk outs (sextW (∑ j ∈ range 8, o j)) := by
  obtain ⟨e, h1, h2⟩ := sext_sum_of_windows hmono htop hw
  have hlt : ∀ j < 8, sextW (o j) < 2 ^ 64 := fun j hj => by rw [← hout j hj]; exact Nat.mod_lt _ (by norm_num)
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = sextW (o j) % 2 ^ 32 := fun j hj => by
    rw [← hout j (mem_range.1 hj), Nat.mod_mod_of_dvd _ (by norm_num)]
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = sextW (o j) / 2 ^ 32 % 2 ^ 32 := fun j hj => by
    rw [div_mod_eq (outs j), hout j (mem_range.1 hj), div_mod_eq (sextW (o j)),
      Nat.mod_eq_of_lt (hlt j (mem_range.1 hj))]
  refine ⟨by rw [sum_congr rfl e1]; exact h1, by rw [sum_congr rfl e2]; exact h2, ?_⟩
  rw [sum_congr rfl e1, sum_congr rfl e2, ← e, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => by
    have := hlt j (mem_range.1 hj)
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))]
    exact Nat.mod_add_div _ _

/-- A lane depends only on the low 64 bits of its parts. -/
theorem laneOk_congr {outs outs' : ℕ → ℕ} {r : ℕ} (h : ∀ j < 8, outs j % 2 ^ 64 = outs' j % 2 ^ 64)
    (h' : LaneOk outs' r) : LaneOk outs r := by
  have e1 : ∀ j ∈ range 8, outs j % 2 ^ 32 = outs' j % 2 ^ 32 := fun j hj => by
    rw [← Nat.mod_mod_of_dvd (outs j) (show 2 ^ 32 ∣ 2 ^ 64 by norm_num), h j (mem_range.1 hj),
      Nat.mod_mod_of_dvd _ (by norm_num)]
  have e2 : ∀ j ∈ range 8, outs j / 2 ^ 32 % 2 ^ 32 = outs' j / 2 ^ 32 % 2 ^ 32 := fun j hj => by
    rw [div_mod_eq, h j (mem_range.1 hj), ← div_mod_eq]
  obtain ⟨h1, h2, h3⟩ := h'
  exact ⟨by rw [sum_congr rfl e1]; exact h1, by rw [sum_congr rfl e2]; exact h2,
    by rw [sum_congr rfl e1, sum_congr rfl e2]; exact h3⟩

/-! ## Bytes -/

/-- The low four bytes, the others 0. -/
def lowBytes (a : ℕ → ℕ) (j : ℕ) : ℕ := if j < 4 then a j else 0

/-- The low four bytes make the low 32 bits. -/
theorem bytesN_lowBytes (a : ℕ → ℕ) : bytesN (lowBytes a) 8 = bytesN a 4 := by
  simp [bytesN, lowBytes]

/-- The bytes of the low four bytes are bytes. -/
theorem lowBytes_lt {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : ∀ j < 8, lowBytes a j < 256 :=
  fun j hj => by unfold lowBytes; split_ifs <;> [exact ha j hj; omega]

/-- The low 32 bits of eight bytes are their low four. -/
theorem bytesN_mod32 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : bytesN a 8 % 2 ^ 32 = bytesN a 4 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
  have := ha 6 (by norm_num); have := ha 7 (by norm_num)
  simp only [bytesN]; omega

/-- The sign of eight bytes is the top bit of the last. -/
theorem bytesN_sign8 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : 2 ^ 63 ≤ bytesN a 8 ↔ 128 ≤ a 7 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num); have := ha 4 (by norm_num); have := ha 5 (by norm_num)
  have := ha 6 (by norm_num); have := ha 7 (by norm_num)
  simp only [bytesN]; omega

/-- The sign of four bytes is the top bit of the last. -/
theorem bytesN_sign4 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : 2 ^ 31 ≤ bytesN a 4 ↔ 128 ≤ a 3 := by
  have := ha 0 (by norm_num); have := ha 1 (by norm_num); have := ha 2 (by norm_num)
  have := ha 3 (by norm_num)
  simp only [bytesN]; omega

/-- Eight bytes make a 64-bit value. -/
theorem bytesN_lt64 {a : ℕ → ℕ} (ha : ∀ j < 8, a j < 256) : bytesN a 8 < 2 ^ 64 :=
  lt_of_lt_of_le (bytesN_lt ha) (by norm_num)

/-! ## The shifts left -/

/-- A byte at offset `j`, shifted left by `s`, lies in the window `[8j + s, 8j + s + 8)` of its
low `c` bits, clamped to `c`. -/
theorem window_shl {a j s c : ℕ} (ha : a < 256) :
    Window (min (8 * j + s) c) (min (8 * (j + 1) + s) c) (a * 2 ^ (8 * j) * 2 ^ s % 2 ^ c) := by
  rw [mul_assoc, ← pow_add]
  rcases le_or_gt c (8 * j + s) with h | h
  · rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h) a)]
    exact ⟨Nat.dvd_zero _, Nat.two_pow_pos _⟩
  · refine ⟨(Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (min_le_right _ _))).2
      ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Dvd.intro_left _ rfl)), ?_⟩
    rcases le_total (8 * (j + 1) + s) c with h' | h'
    · rw [min_eq_left h']
      refine lt_of_le_of_lt (Nat.mod_le _ _) ?_
      rw [show 8 * (j + 1) + s = 8 + (8 * j + s) by ring, pow_add 2 8 (8 * j + s)]
      exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)
    · rw [min_eq_right h']; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The windows of a shift left increase. -/
theorem shl_mono (s c : ℕ) : ∀ j < 8, min (8 * j + s) c ≤ min (8 * (j + 1) + s) c :=
  fun _ _ => min_le_min_right _ (by omega)

/-- The parts of a shift left by `s` of eight bytes, on `c` bits, sum to the shift of their value. -/
theorem sum_shl {a : ℕ → ℕ} {s c : ℕ} (ha : ∀ j < 8, a j < 256) (hc : c ≤ 8 * 8 + s) :
    ∑ j ∈ range 8, a j * 2 ^ (8 * j) * 2 ^ s % 2 ^ c = bytesN a 8 * 2 ^ s % 2 ^ c := by
  have hb := sum_lt_of_windows (shl_mono s c) (fun j hj => window_shl (s := s) (c := c) (ha j hj))
  rw [show min (8 * 8 + s) c = c by omega] at hb
  have := Nat.two_pow_pos (min (8 * 0 + s) c)
  rw [sum_mod_of_lt (by omega), bytesN_eq_sum, sum_mul]
  congr 1

/-- **`SLL`.** The parts of a shift left by `s < 64` make the operand shifted, on 64 bits. -/
theorem lane_sll {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SLL j (a j) s 0) (bytesN a 8 * 2 ^ s % 2 ^ 64) := by
  have e : ∀ j, extOut OP_SLL j (a j) s 0 = a j * 2 ^ (8 * j) * 2 ^ s := fun j => by
    simp only [extOut, ite_true, Nat.shiftLeft_eq, and_ls6, Nat.mod_eq_of_lt hs]
  simp only [e]
  exact laneOk_of_windows (shl_mono s 64) (by omega) (fun j hj => window_shl (ha j hj))
    (sum_shl ha (by omega))

/-- **`SLL_U_W`.** The parts of a shift left by `s < 64` of the low 32 bits make them shifted, on
64 bits: `SLL` on the low four bytes. -/
theorem lane_sll_uw {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SLL_U_W j (a j) s 0) (bytesN a 4 * 2 ^ s % 2 ^ 64) := by
  rw [← bytesN_lowBytes]
  refine laneOk_congr (fun j hj => ?_) (lane_sll (lowBytes_lt ha) hs)
  simp only [extOut, opcodes, Nat.shiftLeft_eq, and_ls6, and_mask64, Nat.mod_eq_of_lt hs,
    lowBytes]
  by_cases h : j < 4
  · simp [h, show ¬ 4 ≤ j by omega]
  · simp [h, show 4 ≤ j by omega]

/-! ## The shifts right -/

/-- A byte at offset `j`, shifted right by `s`, lies in the window `[8j - s, 8j + 8 - s)`. -/
theorem window_shr {a j s : ℕ} (ha : a < 256) :
    Window (8 * j - s) (8 * (j + 1) - s) (a * 2 ^ (8 * j) / 2 ^ s) := by
  rcases le_total s (8 * j) with h | h
  · rw [show 2 ^ (8 * j) = 2 ^ (8 * j - s) * 2 ^ s by rw [← pow_add]; congr 1; omega,
      ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    refine ⟨Dvd.intro_left _ rfl, ?_⟩
    rw [show 8 * (j + 1) - s = 8 + (8 * j - s) by omega, pow_add 2 8]
    exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)
  · rw [show 8 * j - s = 0 by omega]
    refine ⟨by simp, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_⟩
    rw [← pow_add]
    calc a * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = 2 ^ (8 * (j + 1)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (8 * (j + 1) - s + s) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The floors by `2^s` of the bytes at their places sum to the floor of their value. -/
theorem sum_shr {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    ∑ j ∈ range 8, a j * 2 ^ (8 * j) / 2 ^ s = bytesN a 8 / 2 ^ s := by
  have hb := sum_lt_of_windows (shl_mono 0 s) (fun j hj => window_shl (s := 0) (c := s) (ha j hj))
  have := Nat.two_pow_pos (min (8 * 0 + 0) s)
  have : 2 ^ min (8 * 8 + 0) s ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  simp only [pow_zero, mul_one] at hb
  rw [sum_div_of_lt (by omega), bytesN_eq_sum]
  congr 1

/-- **`SRL`.** The parts of a shift right by `s < 64` make the operand shifted. -/
theorem lane_srl {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SRL j (a j) s 0) (bytesN a 8 / 2 ^ s) := by
  have e : ∀ j < 8, extOut OP_SRL j (a j) s 0 % 2 ^ 64 = a j * 2 ^ (8 * j) / 2 ^ s := fun j hj => by
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls6,
      Nat.mod_eq_of_lt hs]
    simp only [show (0x22 : ℕ) ≠ 0x21 by decide, ite_false, ite_true]
    refine Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ?_)
    calc a j * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) :=
          Nat.mul_lt_mul_of_pos_right (by have := ha j hj; omega) (Nat.two_pow_pos _)
      _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine laneOk_of_windows (t := fun j => 8 * j - s) (fun j _ => by omega) (by omega)
    (fun j hj => by rw [e j hj]; exact window_shr (ha j hj)) ?_
  rw [sum_congr rfl fun j hj => e j (mem_range.1 hj), sum_shr ha]

/-- The sign fill of an arithmetic shift: all ones from bit `k` up, on 64 bits, over a value below
`2^k`. -/
theorem fill_eq {q k : ℕ} (hk : k ≤ 64) (hq : q < 2 ^ k) :
    (q ||| MASK_64 * 2 ^ k) % 2 ^ 64 = q + (2 ^ 64 - 2 ^ k) := by
  rw [Nat.lor_comm, mul_comm, or_eq_add_of_lt hq]
  have hP : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk
  have := Nat.two_pow_pos k
  generalize 2 ^ k = P at *
  simp only [MASK_64]
  omega

/-- A byte at offset `j < 8` makes a value below `2⁶⁴`. -/
theorem byte_lt64 {a j : ℕ} (ha : a < 256) (hj : j < 8) : a * 2 ^ (8 * j) < 2 ^ 64 :=
  calc a * 2 ^ (8 * j) < 2 ^ 8 * 2 ^ (8 * j) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **`SRA`.** The parts of an arithmetic shift right by `s < 64` make the operand shifted, its top
filled with its sign. -/
theorem lane_sra {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) (hs : s < 64) :
    LaneOk (fun j => extOut OP_SRA j (a j) s 0) (sraBits 64 (bytesN a 8) s) := by
  -- each part: the byte shifted, and the fill on the top byte of a negative value
  have e : ∀ j < 8, extOut OP_SRA j (a j) s 0 % 2 ^ 64 =
      a j * 2 ^ (8 * j) / 2 ^ s + (if j = 7 ∧ 128 ≤ a j then 2 ^ 64 - 2 ^ (64 - s) else 0) := by
    intro j hj
    have hq : a j * 2 ^ (8 * j) / 2 ^ s < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (byte_lt64 (ha j hj) hj)
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls6,
      Nat.mod_eq_of_lt hs, and_sign_byte (ha j hj)]
    simp only [show (0x23 : ℕ) ≠ 0x21 by decide, show (0x23 : ℕ) ≠ 0x22 by decide, ite_false,
      ite_true]
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      exact fill_eq (by omega) ((window_shr (s := s) (ha 7 hj)).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · rw [Nat.mod_eq_of_lt hq, add_zero]
  -- the windows: byte `j` at `[8j - s, 8j + 8 - s)`, the top byte up to 64
  refine laneOk_of_windows (t := fun j => if j = 8 then 64 else 8 * j - s)
    (fun j hj => by split_ifs <;> omega) (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    by_cases h7 : j = 7
    · subst h7
      simp only [show (7 : ℕ) + 1 = 8 from rfl, ite_true, show (7 : ℕ) ≠ 8 by decide, ite_false,
        true_and]
      have w := window_shr (j := 7) (s := s) (ha 7 hj)
      have hq : a 7 * 2 ^ (8 * 7) / 2 ^ s < 2 ^ (64 - s) :=
        w.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      split_ifs
      · refine ⟨Nat.dvd_add w.1 (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
          (Nat.pow_dvd_pow 2 (by omega))), ?_⟩
        have : 2 ^ (64 - s) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · rw [add_zero]
        exact w.mono le_rfl (by omega)
    · simp only [show ¬ (j = 7 ∧ 128 ≤ a j) from fun h => h7 h.1, ite_false, add_zero,
        show j ≠ 8 by omega, show j + 1 ≠ 8 by omega]
      exact window_shr (ha j hj)
  -- the sum: the floors, and the fill if the value is negative
  rw [sum_congr rfl fun j hj => e j (mem_range.1 hj), sum_add_distrib, sum_shr ha]
  unfold sraBits
  rw [show 64 - 1 = 63 from rfl]
  have hs8 := bytesN_sign8 ha
  by_cases h : 128 ≤ a 7
  · rw [ite_eq_left (hs8.2 h)]; simp [Finset.sum_range_succ, h]
  · rw [ite_eq_right (mt hs8.1 h)]; simp [Finset.sum_range_succ, h]

/-! ## The 32-bit shifts -/

/-- **`SLL_W`.** The parts of a 32-bit shift left by `s < 64` make the low 32 bits shifted by
`s mod 32`, sign-extended. -/
theorem lane_sll_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SLL_W j (a j) s 0) (sext32 (bytesN a 4 * 2 ^ (s % 32) % 2 ^ 32)) := by
  have hb := lowBytes_lt ha
  have e : ∀ j < 8, extOut OP_SLL_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j) * 2 ^ (s % 32) % 2 ^ 32) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, and_ls5, and_mask32]
    simp only [show (0x24 : ℕ) ≠ 0x21 by decide, show (0x24 : ℕ) ≠ 0x22 by decide,
      show (0x24 : ℕ) ≠ 0x23 by decide, ite_false, ite_true, lowBytes]
    split_ifs with h h'
    · omega
    · simp [sextW]
    · rw [sextOut32_eq (Nat.mod_lt _ (by norm_num))]
      exact Nat.mod_eq_of_lt (by unfold sextW; split_ifs <;> omega)
    · omega
  have := laneOk_of_sext (t := fun j => min (8 * j + s % 32) 32) (shl_mono _ _) (by simp)
    (fun j hj => window_shl (hb j hj)) e
  rwa [sum_shl hb (by omega), bytesN_lowBytes] at this

/-- **`SRL_W`.** The parts of a 32-bit shift right by `s < 64` make the low 32 bits shifted by
`s mod 32`, sign-extended. -/
theorem lane_srl_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SRL_W j (a j) s 0) (sext32 (bytesN a 4 / 2 ^ (s % 32))) := by
  have hb := lowBytes_lt ha
  have hlt : ∀ j < 4, a j * 2 ^ (8 * j) / 2 ^ (s % 32) < 2 ^ 32 := fun j hj =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show a j < 2 ^ 8 by have := ha j (by omega); omega)
        (Nat.two_pow_pos _))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : ∀ j < 8, extOut OP_SRL_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j) / 2 ^ (s % 32)) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls5, and_mask32]
    simp only [show (0x25 : ℕ) ≠ 0x21 by decide, show (0x25 : ℕ) ≠ 0x22 by decide,
      show (0x25 : ℕ) ≠ 0x23 by decide, show (0x25 : ℕ) ≠ 0x24 by decide, ite_false, ite_true,
      lowBytes]
    by_cases h : j < 4
    · rw [ite_eq_right (by omega), ite_eq_left h, Nat.mod_eq_of_lt (hlt j h),
        sextOut32_eq (hlt j h)]
      exact Nat.mod_eq_of_lt (by have := hlt j h; unfold sextW; split_ifs <;> omega)
    · rw [ite_eq_left (by omega), ite_eq_right h]
      simp [sextW]
  have := laneOk_of_sext (t := fun j => min (8 * j - s % 32) 32)
    (fun j _ => min_le_min_right _ (by omega)) (by simp) (fun j hj => by
      by_cases h : j < 4
      · exact Window.mono (window_shr (j := j) (s := s % 32) (hb j hj)) (min_le_left _ _) (by
          rw [min_eq_left (by omega)])
      · simp only [lowBytes, h, ite_false, zero_mul, Nat.zero_div]; exact window_zero _ _) e
  rwa [sum_shr hb, bytesN_lowBytes] at this

/-- **`SRA_W`.** The parts of a 32-bit arithmetic shift right by `s < 64` make the low 32 bits
shifted by `s mod 32`, filled with their sign, and sign-extended. -/
theorem lane_sra_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SRA_W j (a j) s 0) (sext32 (sraBits 32 (bytesN a 4) (s % 32))) := by
  have hb := lowBytes_lt ha
  set s' := s % 32 with hs'
  have hs32 : s' < 32 := Nat.mod_lt _ (by norm_num)
  -- the parts of the 32-bit value: the bytes shifted, and the fill on byte 3 if negative
  let o : ℕ → ℕ := fun j => lowBytes a j * 2 ^ (8 * j) / 2 ^ s' +
    if j = 3 ∧ 128 ≤ a 3 then 2 ^ 32 - 2 ^ (32 - s') else 0
  have w3 := window_shr (j := 3) (s := s') (ha 3 (by norm_num))
  have hq3 : a 3 * 2 ^ (8 * 3) / 2 ^ s' < 2 ^ (32 - s') := w3.2
  have e : ∀ j < 8, extOut OP_SRA_W j (a j) s 0 % 2 ^ 64 = sextW (o j) := by
    intro j hj
    simp only [o, extOut, opcodes, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, and_ls5,
      and_sign_byte (ha j hj), ← hs']
    simp only [show (0x26 : ℕ) ≠ 0x21 by decide, show (0x26 : ℕ) ≠ 0x22 by decide,
      show (0x26 : ℕ) ≠ 0x23 by decide, show (0x26 : ℕ) ≠ 0x24 by decide,
      show (0x26 : ℕ) ≠ 0x25 by decide, ite_false, ite_true, lowBytes]
    by_cases h4 : 4 ≤ j
    · simp [h4, show ¬ j < 4 by omega, show j ≠ 3 by omega, sextW]
    · rw [ite_eq_right (by omega), ite_eq_left (show j < 4 by omega)]
      by_cases h3 : j = 3 ∧ 128 ≤ a j
      · obtain ⟨rfl, hn⟩ := h3
        rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left ⟨rfl, hn⟩, fill_eq (by omega) hq3]
        have hP : 2 ^ (32 - s') ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
        -- the value is negative: its top bit comes from the byte or from the fill
        have hge : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) / 2 ^ s' + (2 ^ 32 - 2 ^ (32 - s')) := by
          rcases Nat.eq_zero_or_pos s' with h | h
          · have hx : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) / 2 ^ s' := by
              rw [h, pow_zero, Nat.div_one]
              calc 2 ^ 31 = 128 * 2 ^ 24 := by norm_num
                _ ≤ a 3 * 2 ^ (8 * 3) := Nat.mul_le_mul_right _ hn
            omega
          · have : 2 ^ (32 - s') ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact le_add_left (by omega)
        unfold sextW
        rw [ite_eq_right (by omega)]
        omega
      · rw [ite_eq_right h3, ite_eq_right (fun h : j = 3 ∧ 128 ≤ a 3 => by obtain ⟨rfl, h2⟩ := h; exact h3 ⟨rfl, h2⟩),
          add_zero]
        have hq : a j * 2 ^ (8 * j) / 2 ^ s' < 2 ^ 31 := by
          refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
          by_cases hj3 : j = 3
          · subst hj3
            have : a 3 < 128 := by have := h3; omega
            calc a 3 * 2 ^ (8 * 3) < 128 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right this (by norm_num)
              _ = 2 ^ 31 := by norm_num
          · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show a j < 2 ^ 8 by
              have := ha j hj; omega) (Nat.two_pow_pos _))
              (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold sextW
        rw [ite_eq_left hq]
        exact Nat.mod_eq_of_lt (by omega)
  -- the windows: byte `j` at `[8j - s', 8j + 8 - s')`, byte 3 up to bit 32
  have := laneOk_of_sext (t := fun j => if 4 ≤ j then 32 else 8 * j - s')
    (fun j hj => by split_ifs <;> omega) (by simp) (fun j hj => by
      simp only [o]
      by_cases h4 : 4 ≤ j
      · simp [h4, lowBytes, show ¬ j < 4 by omega, show j ≠ 3 by omega, window_zero]
      · by_cases h3 : j = 3
        · subst h3
          simp only [show ¬ 4 ≤ 3 by decide, show 4 ≤ 3 + 1 from le_rfl, ite_true, ite_false,
            lowBytes, show 3 < 4 by decide, true_and]
          split_ifs
          · refine ⟨Nat.dvd_add w3.1 (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
              (Nat.pow_dvd_pow 2 (by omega))), ?_⟩
            have : 2 ^ (32 - s') ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · rw [add_zero]; exact w3.mono le_rfl (by omega)
        · simp only [h4, show ¬ 4 ≤ j + 1 by omega, ite_false, show ¬ (j = 3 ∧ 128 ≤ a 3) from
            fun h => h3 h.1, add_zero]
          exact window_shr (hb j hj)) e
  -- the sum: the floors of the low four bytes, and the fill if they are negative
  have hsum : ∑ j ∈ range 8, o j = sraBits 32 (bytesN a 4) s' := by
    simp only [o, sum_add_distrib, sum_shr hb, bytesN_lowBytes]
    unfold sraBits
    rw [show 32 - 1 = 31 from rfl]
    have hs4 := bytesN_sign4 ha
    by_cases h : 128 ≤ a 3
    · rw [ite_eq_left (hs4.2 h)]; simp [h]
    · rw [ite_eq_right (mt hs4.1 h)]; simp [h]
  rwa [hsum] at this

/-! ## The sign extensions -/

/-- Setting bits `k` to 63 of a value below `2^k`, with a mask `M` of those bits, adds them. -/
theorem or_fill {q k M : ℕ} (hk : k ≤ 64) (hq : q < 2 ^ k) (hM : M = 2 ^ 64 - 2 ^ k) :
    q ||| M = q + (2 ^ 64 - 2 ^ k) := by
  have e : M = 2 ^ k * (2 ^ (64 - k) - 1) := by
    rw [hM, Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hk, mul_one]
  rw [e, Nat.lor_comm, or_eq_add_of_lt hq, ← e, hM, Nat.add_comm]

/-- A byte at offset `j` lies in the window `[8j, 8j + 8)`. -/
theorem window_byte {a j : ℕ} (ha : a < 256) : Window (8 * j) (8 * (j + 1)) (a * 2 ^ (8 * j)) :=
  ⟨Dvd.intro_left _ rfl, by
    rw [show 8 * (j + 1) = 8 + 8 * j by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega : a < 2 ^ 8) (Nat.two_pow_pos _)⟩

/-- The sign extension of a 32-bit value is that of its low 32 bits. -/
theorem sextBits32_eq (x : ℕ) : sextBits 32 x = sextW (x % 2 ^ 32) := rfl

/-- **`SIGNEXTEND_B`.** The parts of a sign extension of a byte make the low byte of the operand,
sign-extended. -/
theorem lane_sext_b {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_B j (a j) s 0) (sextBits 8 (bytesN a 8)) := by
  have h0 := ha 0 (by norm_num)
  have hm : bytesN a 8 % 2 ^ 8 = a 0 := by
    have := ha 1 (by norm_num); have := ha 2 (by norm_num); have := ha 3 (by norm_num)
    have := ha 4 (by norm_num); have := ha 5 (by norm_num); have := ha 6 (by norm_num)
    have := ha 7 (by norm_num)
    simp only [bytesN]; omega
  -- byte 0 makes the result, sign-extended; the others nothing
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_B j (a j) s 0 % 2 ^ 64 =
      if j = 0 then sextBits 8 (bytesN a 8) else 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true,
        sextBits, hm]
      by_cases hn : 128 ≤ a 0
      · rw [ite_eq_left ((and_sign_byte h0).2 hn), or_fill (M := SE_MASK_8) (by norm_num)
          (show a 0 < 2 ^ 8 by omega) (by norm_num [SE_MASK_8]), ite_eq_right (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [ite_eq_right (mt (and_sign_byte h0).1 hn), ite_eq_left (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right hj0]
      simp [extOut, opcodes, hj0]
  refine laneOk_of_windows (t := fun j => if j = 0 then 0 else 64)
    (fun j _ => by by_cases h : j = 0 <;> simp [h]) (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    by_cases hj0 : j = 0
    · subst hj0
      have h := e 0 (by norm_num)
      rw [ite_eq_left rfl] at h
      show Window 0 64 (sextBits 8 (bytesN a 8))
      exact ⟨by simp, by rw [← h]; exact Nat.mod_lt _ (by norm_num)⟩
    · rw [ite_eq_right hj0, ite_eq_right hj0, ite_eq_right (by omega)]
      exact window_zero _ _
  · rw [sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp

/-- **`SIGNEXTEND_H`.** The parts of a sign extension of a half-word make the low 16 bits of the
operand, sign-extended. -/
theorem lane_sext_h {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_H j (a j) s 0) (sextBits 16 (bytesN a 8)) := by
  have h0 := ha 0 (by norm_num)
  have h1 := ha 1 (by norm_num)
  have hm : bytesN a 8 % 2 ^ 16 = a 0 + a 1 * 2 ^ 8 := by
    have := ha 2 (by norm_num); have := ha 3 (by norm_num)
    have := ha 4 (by norm_num); have := ha 5 (by norm_num); have := ha 6 (by norm_num)
    have := ha 7 (by norm_num)
    simp only [bytesN]; omega
  -- byte 0 makes the low byte, byte 1 the rest, sign-extended; the others nothing
  let o : ℕ → ℕ := fun j => if j = 0 then a 0 else if j = 1 then
    a 1 * 2 ^ 8 + (if 128 ≤ a 1 then 2 ^ 64 - 2 ^ 16 else 0) else 0
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_H j (a j) s 0 % 2 ^ 64 = o j := by
    intro j hj
    simp only [o, extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true]
    by_cases hj0 : j = 0
    · subst hj0; simp; omega
    by_cases hj1 : j = 1
    · subst hj1
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, mul_one]
      by_cases hn : 128 ≤ a 1
      · rw [ite_eq_left ((and_sign_byte h1).2 hn), ite_eq_left hn,
          or_fill (M := SE_MASK_16) (k := 16) (by norm_num) (by omega)
          (by norm_num [SE_MASK_16])]
        rw [Nat.mod_eq_of_lt (by omega)]
      · have hlt : a 1 * 2 ^ 8 < 2 ^ 64 := by omega
        rw [ite_eq_right (mt (and_sign_byte h1).1 hn), ite_eq_right hn, add_zero,
          Nat.mod_eq_of_lt hlt]
    · simp [hj0, hj1]
  refine laneOk_of_windows (t := fun j => if j = 0 then 0 else if j = 1 then 8 else 64)
    (fun j hj => by
      rcases Nat.lt_or_ge j 2 with h | h
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
      · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j + 1 ≠ 0 by omega,
          show j + 1 ≠ 1 by omega, ite_false, le_refl])
    (by simp) (fun j hj => ?_) ?_
  · rw [e j hj]
    simp only [o]
    by_cases hj0 : j = 0
    · subst hj0
      show Window 0 8 (a 0)
      exact ⟨by simp, by omega⟩
    by_cases hj1 : j = 1
    · subst hj1
      show Window 8 64 (a 1 * 2 ^ 8 + if 128 ≤ a 1 then 2 ^ 64 - 2 ^ 16 else 0)
      refine ⟨Nat.dvd_add (Dvd.intro_left _ rfl) ?_, ?_⟩
      · split_ifs
        · exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (by norm_num)) (Nat.pow_dvd_pow 2 (by norm_num))
        · exact Nat.dvd_zero _
      · split_ifs <;> omega
    · simp only [hj0, hj1, ite_false]; exact window_zero _ _
  · rw [sum_congr rfl fun j hj => e j (mem_range.1 hj)]
    simp only [o, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceEqDiff, ite_true,
      ite_false, add_zero, zero_add]
    rw [sextBits, hm, show 16 - 1 = 15 from rfl]
    by_cases hn : 128 ≤ a 1
    · rw [ite_eq_left hn, ite_eq_right (by omega)]; omega
    · rw [ite_eq_right hn, ite_eq_left (by omega), add_zero]

/-- **`SIGNEXTEND_W`.** The parts of a sign extension of a word make the low 32 bits of the
operand, sign-extended. -/
theorem lane_sext_w {a : ℕ → ℕ} {s : ℕ} (ha : ∀ j < 8, a j < 256) :
    LaneOk (fun j => extOut OP_SIGNEXTEND_W j (a j) s 0) (sextBits 32 (bytesN a 8)) := by
  have hb := lowBytes_lt ha
  -- the parts: the low four bytes, byte 3 sign-extended
  have e : ∀ j < 8, extOut OP_SIGNEXTEND_W j (a j) s 0 % 2 ^ 64 =
      sextW (lowBytes a j * 2 ^ (8 * j)) := by
    intro j hj
    simp only [extOut, opcodes, Nat.shiftLeft_eq, Nat.reduceEqDiff, ite_false, ite_true, lowBytes]
    by_cases h4 : j < 4
    · rw [ite_eq_left (by omega), ite_eq_left h4]
      have hlt : a j * 2 ^ (8 * j) < 2 ^ 32 := (window_byte (j := j) (ha j hj)).2.trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      by_cases h3 : j = 3 ∧ 128 ≤ a j
      · obtain ⟨rfl, hn⟩ := h3
        rw [ite_eq_left ⟨rfl, (and_sign_byte (ha 3 hj)).2 hn⟩,
          or_fill (M := SE_MASK_32) (by norm_num) hlt
          (by norm_num [SE_MASK_32])]
        have : 2 ^ 31 ≤ a 3 * 2 ^ (8 * 3) := by
          calc 2 ^ 31 = 128 * 2 ^ 24 := by norm_num
            _ ≤ a 3 * 2 ^ (8 * 3) := Nat.mul_le_mul_right _ hn
        have hlt' : a 3 * 2 ^ (8 * 3) + (2 ^ 64 - 2 ^ 32) < 2 ^ 64 := by
          generalize a 3 * 2 ^ (8 * 3) = x at hlt ⊢
          omega
        unfold sextW
        rw [ite_eq_right (by omega), Nat.mod_eq_of_lt hlt']
      · rw [ite_eq_right (fun h => h3 ⟨h.1, (and_sign_byte (ha j hj)).1 h.2⟩)]
        have : a j * 2 ^ (8 * j) < 2 ^ 31 := by
          by_cases hj3 : j = 3
          · subst hj3
            have : a 3 < 128 := by omega
            calc a 3 * 2 ^ (8 * 3) < 128 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right this (by norm_num)
              _ = 2 ^ 31 := by norm_num
          · exact (window_byte (j := j) (ha j hj)).2.trans_le
              (Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold sextW
        rw [ite_eq_left this]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right h4]
      simp [sextW]
  have := laneOk_of_sext (t := fun j => min (8 * j) 32)
    (fun j _ => min_le_min_right _ (by omega)) (by simp) (fun j hj => by
      by_cases h : j < 4
      · rw [min_eq_left (by omega), min_eq_left (by omega)]
        exact window_byte (hb j hj)
      · simp only [lowBytes, h, ite_false, zero_mul]; exact window_zero _ _) e
  have hsum : ∑ j ∈ range 8, lowBytes a j * 2 ^ (8 * j) = bytesN a 8 % 2 ^ 32 := by
    rw [bytesN_mod32 ha, ← bytesN_lowBytes, bytesN_eq_sum]
    exact sum_congr rfl fun j _ => by rw [pow_mul]; rfl
  rwa [hsum, ← sextBits32_eq] at this

/-! ## Every modelled operation -/

/-- An operation of the table that is modelled is one of Binary Extension's modelled operations:
no other machine's operation is in the table. -/
theorem extModelled_of_mem {op : ℕ} (h : op ∈ extOps) (hm : op ∈ modelledOps) :
    op ∈ extModelledOps := by
  revert op
  decide

/-- The modelled operations are the shifts, of family 1, and the sign extensions, of family 0. -/
theorem extFlags_of_modelled {op : ℕ} (h : op ∈ extModelledOps) :
    extFlags op = 0 ∨ extFlags op = 1 := by
  revert op
  decide

/-- **A lane of a modelled operation.** The parts of a modelled operation make what it computes.
A shift (family 1) shifts its operand `A`, the bytes `a`, by the low 6 bits `s` of `B`; a sign
extension (family 0) extends its operand `B`, the bytes. -/
theorem lane_ext {op : ℕ} (hop : op ∈ extModelledOps) {a : ℕ → ℕ} {s A B : ℕ}
    (ha : ∀ j < 8, a j < 256) (hs : s < 64)
    (hAB : if extFlags op = 1 then A = bytesN a 8 ∧ B % 64 = s else B = bytesN a 8) :
    LaneOk (fun j => extOut op j (a j) s 0) (extResult op A B) := by
  -- the 32-bit shifts read the low 5 bits of `B`
  have h32 {B s : ℕ} (h : B % 64 = s) : B % 32 = s % 32 := by
    rw [← h, Nat.mod_mod_of_dvd _ (by norm_num)]
  simp only [extModelledOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [extFlags, opcodes, extResult] at hAB ⊢ <;>
    simp only [Nat.reduceEqDiff, or_self, or_false, or_true, ite_true, ite_false] at hAB ⊢
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_sll ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_srl ha hs
  · obtain ⟨rfl, rfl⟩ := hAB; exact lane_sra ha hs
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_sll_w ha
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_srl_w ha
  · obtain ⟨rfl, hB⟩ := hAB; rw [bytesN_mod32 ha, h32 hB]; exact lane_sra_w ha
  · subst hAB; exact lane_sext_b ha
  · subst hAB; exact lane_sext_h ha
  · subst hAB; exact lane_sext_w ha
  · obtain ⟨rfl, rfl⟩ := hAB; rw [bytesN_mod32 ha]; exact lane_sll_uw ha hs

/-- A lane, with its halves spelled out: `c0 j`, `c1 j` are the halves of part `j`. -/
theorem laneOk_sums {outs : ℕ → ℕ} {r : ℕ} (h : LaneOk outs r) {c0 c1 : ℕ → ℕ}
    (h0 : ∀ j < 8, c0 j = outs j % 2 ^ 32) (h1 : ∀ j < 8, c1 j = outs j / 2 ^ 32 % 2 ^ 32) :
    c0 0 + c0 1 + c0 2 + c0 3 + c0 4 + c0 5 + c0 6 + c0 7 < 2 ^ 32 ∧
      c1 0 + c1 1 + c1 2 + c1 3 + c1 4 + c1 5 + c1 6 + c1 7 < 2 ^ 32 ∧
      c0 0 + c0 1 + c0 2 + c0 3 + c0 4 + c0 5 + c0 6 + c0 7 +
        2 ^ 32 * (c1 0 + c1 1 + c1 2 + c1 3 + c1 4 + c1 5 + c1 6 + c1 7) = r := by
  obtain ⟨e0, e1, e⟩ := h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e0 e1 e
  simp only [h0 0 (by norm_num), h0 1 (by norm_num), h0 2 (by norm_num), h0 3 (by norm_num),
    h0 4 (by norm_num), h0 5 (by norm_num), h0 6 (by norm_num), h0 7 (by norm_num),
    h1 0 (by norm_num), h1 1 (by norm_num), h1 2 (by norm_num), h1 3 (by norm_num),
    h1 4 (by norm_num), h1 5 (by norm_num), h1 6 (by norm_num), h1 7 (by norm_num)]
  exact ⟨e0, e1, e⟩

end Zisk
