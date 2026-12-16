import Zisk.RiscV.Sail.Jumps
import Zisk.RiscV.Transpiler.Translate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Model on Loads and Stores

What Sail's RISC-V model does on a load or a store of 1, 2, 4 or 8 bytes, in machine mode, inside
one of ZisK's regions: how its decoder reads them (`sail_decode_load`, `sail_decode_store`), and
how it executes them (`interpret_execute_load`, `interpret_execute_store`).

A load writes `rd` with what it reads, extended to 64 bits: the free input for the 8-byte read of
`FREE_INPUT_ADDR`, memory otherwise (`loadValue`). A store writes the low bytes of `rs2` to memory
(`writeBytes`). Whatever the alignment: the model splits a misaligned access into aligned pieces
(`interpret_split_misaligned`), and its loops over them read, or write, the bytes in order
(`interpret_checked_mem_read_load`, `interpret_checked_mem_write_store`).

The lemmas are for the accesses that retire. They assume what the model checks: the access is in a
region (`matching_pma_region`), writable for a store, and does not wrap around. In machine mode,
with `mstatus.MPRV` clear and pointer masking off, there is no translation.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## Running Loops -/

/-- A program with early returns `m` returns `a` from `s`, in `s'`, without returning early: what
follows it runs on `a`, from `s'`. -/
def RunsE (fi : BitVec 64) (pick : (n : ℕ) → 0 < n → Fin n) {ε α : Type} (m : SailME ε α)
    (s : RvState) (a : α) (s' : RvState) : Prop :=
  ∀ f : α → SailME ε ε, interpret fi pick (SailME.run (m >>= f)) s =
    interpret fi pick (SailME.run (f a)) s'

/-- A loop that stops when `c` holds, from turn `i` to `N - 1`: each turn keeps `Q` and may change
the machine; the last one establishes `R`. -/
lemma RunsE.of_go_gen {ε σ : Type} (cond : σ → SailME ε Bool) (c : σ → Bool)
    (hc : ∀ x, cond x = pure (c x)) (f : σ → SailME ε σ) (Q : ℕ → σ → RvState → Prop)
    (R : σ → RvState → Prop) (N : ℕ)
    (hf : ∀ i x s, i < N → Q i x s → ∃ x' s', RunsE fi pick (f x) s x' s' ∧
      (i + 1 = N → c x' = true ∧ R x' s') ∧ (i + 1 < N → c x' = false ∧ Q (i + 1) x' s')) :
    ∀ k i x s, i + k = N → 0 < k → Q i x s →
      ∃ x' s', R x' s' ∧ RunsE fi pick (untilFuelM.go cond f x k) s x' s' := by
  intro k
  induction k with
  | zero => intro i x s _ h; omega
  | succ k ih =>
    intro i x s hik _ hQ
    obtain ⟨x', s', hrun, hlast, hmore⟩ := hf i x s (by omega) hQ
    by_cases hl : i + 1 = N
    · obtain ⟨hcx, hR⟩ := hlast hl
      refine ⟨x', s', hR, fun g => ?_⟩
      show interpret fi pick (SailME.run ((f x >>= fun x =>
        cond x >>= fun b => if b = true then pure x else untilFuelM.go cond f x k) >>= g)) s = _
      rw [freeM_bind_assoc, hrun, hc, hcx]
      rfl
    · obtain ⟨hcx, hQ'⟩ := hmore (by omega)
      obtain ⟨x'', s'', hR, hrun'⟩ := ih (i + 1) x' s' (by omega) (by omega) hQ'
      refine ⟨x'', s'', hR, fun g => ?_⟩
      show interpret fi pick (SailME.run ((f x >>= fun x =>
        cond x >>= fun b => if b = true then pure x else untilFuelM.go cond f x k) >>= g)) s = _
      rw [freeM_bind_assoc, hrun, hc, hcx]
      exact hrun' g

/-- A program that starts with a loop of `RunsE.of_go_gen`, from its first turn: what follows runs
on what the loop ends with. -/
lemma interpret_loop_gen {ε σ : Type} (cond : σ → SailME ε Bool) (c : σ → Bool)
    (hc : ∀ x, cond x = pure (c x)) (f : σ → SailME ε σ) (Q : ℕ → σ → RvState → Prop)
    (R : σ → RvState → Prop) (N : ℕ) (x₀ : σ) (s : RvState) (rest : σ → SailME ε ε)
    (r : EStateM.Result (Sail.Error exception) RvState ε) (hN : 0 < N) (h₀ : Q 0 x₀ s)
    (hf : ∀ i x s, i < N → Q i x s → ∃ x' s', RunsE fi pick (f x) s x' s' ∧
      (i + 1 = N → c x' = true ∧ R x' s') ∧ (i + 1 < N → c x' = false ∧ Q (i + 1) x' s'))
    (hrest : ∀ x s', R x s' → interpret fi pick (SailME.run (rest x)) s' = r) :
    interpret fi pick (SailME.run (untilFuelM.go cond f x₀ N >>= rest)) s = r := by
  obtain ⟨x', s', hR, hrun⟩ :=
    RunsE.of_go_gen (fi := fi) (pick := pick) cond c hc f Q R N hf N 0 x₀ s (by omega) hN h₀
  rw [hrun]
  exact hrest x' s' hR

/-- A loop whose state carries its flag and its turn, `(d, flag, i)`, and that changes the machine
on no turn: a special case of `interpret_loop_gen`, each turn keeping `P` of the data. -/
lemma interpret_loop {ε D : Type} (f : D × Bool × ℕ → SailME ε (D × Bool × ℕ))
    (P : ℕ → D → Prop) (N : ℕ) (s : RvState) (d₀ : D) (rest : D × Bool × ℕ → SailME ε ε)
    (r : EStateM.Result (Sail.Error exception) RvState ε) (hN : 0 < N) (h₀ : P 0 d₀)
    (hf : ∀ i d, i < N → P i d →
      ∃ d', P (i + 1) d' ∧
        RunsE fi pick (f (d, false, i)) s (d', i + 1 = N, if i + 1 = N then i else i + 1) s)
    (hrest : ∀ d, P N d → interpret fi pick (SailME.run (rest (d, true, N - 1))) s = r) :
    interpret fi pick (SailME.run (untilFuelM.go (fun x => (pure x.2.1 : SailME ε Bool)) f
      (d₀, false, 0) N >>= rest)) s = r := by
  refine interpret_loop_gen _ (fun x => x.2.1) (fun _ => rfl) f
    (fun i x s' => x.2 = (false, i) ∧ P i x.1 ∧ s' = s)
    (fun x s' => x.2 = (true, N - 1) ∧ P N x.1 ∧ s' = s) N (d₀, false, 0) s rest r hN
    ⟨rfl, h₀, rfl⟩ ?_ ?_
  · rintro i x s' hi ⟨hx, hP, rfl⟩
    obtain ⟨d', hP', hrun⟩ := hf i x.1 hi hP
    rw [show x = (x.1, false, i) by rw [← hx]]
    refine ⟨_, s', hrun, fun h => ⟨by simp [h], ?_, h ▸ hP', rfl⟩,
      fun h => ⟨by simp; omega, ?_, hP', rfl⟩⟩
    · simp only [h, decide_true, ↓reduceIte, Prod.mk.injEq, true_and]; omega
    · have h' : i + 1 ≠ N := by omega
      simp only [h', decide_false, ↓reduceIte]
  · rintro x s' ⟨hx, hP, rfl⟩
    rw [show x = (x.1, true, N - 1) by rw [← hx]]
    exact hrest x.1 hP

/-! ## Bytes -/

/-- Writing `y` above a value `x` that fits below `lo`: the sum. -/
lemma updateSubrange'_toNat {w : ℕ} (x : BitVec w) (lo len : ℕ) (y : BitVec len)
    (hx : x.toNat < 2 ^ lo) (h : lo + len ≤ w) :
    (Sail.BitVec.updateSubrange' x lo len y).toNat = x.toNat + y.toNat * 2 ^ lo := by
  have hmask : ~~~(((BitVec.allOnes len).zeroExtend w) <<< lo) &&& x = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and,
      BitVec.truncate_eq_setWidth]
    by_cases hlo : i < lo
    · simp [hlo]
    · have : x.getLsbD i = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have : x.toNat / 2 ^ i = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this]
      simp [this]
  simp only [Sail.BitVec.updateSubrange', hmask]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
    ring
  · calc y.toNat * 2 ^ lo < 2 ^ len * 2 ^ lo :=
          Nat.mul_lt_mul_of_pos_right y.isLt (Nat.two_pow_pos lo)
      _ = 2 ^ (lo + len) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h

/-- The `k`-th byte of a value, as the model splits it. -/
lemma bitvec_to_vecbytes_getElem! {n : ℕ} (x : BitVec (8 * n)) (k : ℕ) (hk : k < n) :
    (bitvec_to_vecbytes x)[k]! = x.extractLsb' (8 * k) 8 := by
  rw [getElem!_pos (bitvec_to_vecbytes x) k hk]
  simp [bitvec_to_vecbytes, Sail.BitVec.slice]

/-- The same, at an integer index, as the model's loops index. -/
lemma bitvec_to_vecbytes_getElem!_int {n : ℕ} (x : BitVec (8 * n)) (k : ℤ) (hk : k.toNat < n) :
    (bitvec_to_vecbytes x)[k]! = x.extractLsb' (8 * k.toNat) 8 :=
  bitvec_to_vecbytes_getElem! x k.toNat hk

/-- The width of `n` bytes, as the model computes it. -/
lemma toNat_eight_mul (k : ℕ) : (8 * (k : ℤ)).toNat = 8 * k := rfl

/-- A pure value of the identity monad is the value. -/
lemma id_pure_eq {α : Type} (a : α) : (pure a : Id α) = a := rfl

/-- Unrolls `from_bytes_le`'s loop by one byte. -/
macro "bytes_step" : tactic => `(tactic| (
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (by decide)]
  simp only [pure_bind]))

/-- The model's bytes of a value of `n` bytes, put back together, are the value: for the widths of
a memory access. -/
lemma from_bytes_le_bitvec_to_vecbytes (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (x : BitVec (8 * n)) : from_bytes_le (bitvec_to_vecbytes (n := n) x) = x := by
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp only [from_bytes_le, Id.run]
    show IntRange.forIn' _ _ _ >>= _ = _
    unfold IntRange.forIn'
    simp only
    repeat bytes_step
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (by decide)]
    simp only [bind_pure]
    simp (disch := decide) only [bitvec_to_vecbytes_getElem!_int]
    simp only [BitVec.updateSubrange, BitVec.updateSubrange', Int.reduceToNat, Int.reduceAdd,
      Int.reduceMul, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
      Int.mul_one, id_pure_eq]
    dsimp only [toNat_eight_mul, Nat.reduceMul] at x ⊢
    change @Eq (BitVec _) _ _
    bv_decide

/-! ## Reading Memory -/

/-- What a data load reads at `a`, `width` bytes: the free input, for the 8-byte read of it, and
memory otherwise. -/
def loadValue (fi : BitVec 64) (mem : ℕ → BitVec 8) (a width : ℕ) : BitVec (8 * width) :=
  if a = FREE_INPUT_ADDR ∧ width = 8 then BitVec.ofNat _ fi.toNat else readBytes mem a width

/-- A data load's read of memory: of `n` bytes at `a`. -/
lemma interpret_read_ram_load (s : RvState) (a : BitVec 64) (n : ℕ)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    interpret fi pick (read_ram .Read_plain (.Load .Data) (.Physaddr a) n false) s =
      .ok (loadValue fi s.mem a.toNat n, ()) s := by
  unfold read_ram
  simp only [freeM_bind_assoc]
  repeat sail_rfl
  show interpret fi pick (pure (from_bytes_le (bitvec_to_vecbytes (n := n)
    (loadValue fi s.mem a.toNat n)), default_meta)) s = _
  rw [from_bytes_le_bitvec_to_vecbytes n hn]
  rfl

/-- How the model splits an access of `width` bytes at `a`: into `N` pieces of `sw` bytes, one
piece unless `a` is not a multiple of `width`. -/
lemma interpret_split_misaligned (s : RvState) (a : BitVec 64) (width g : ℕ) (sp : Splittability)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) :
    ∃ N sw : ℕ, interpret fi pick (split_misaligned (.Physaddr a) width g sp) s =
        .ok ((N : ℤ), (sw : ℤ)) s ∧ N * sw = width ∧ (sw = 1 ∨ sw = 2 ∨ sw = 4 ∨ sw = 8) ∧
        (N = 1 ∨ a.toNat % width ≠ 0) := by
  unfold split_misaligned
  simp only
  split
  · exact ⟨1, width, rfl, by omega, hw, Or.inl rfl⟩
  · rename_i hsplit
    have hmod : a.toNat % width ≠ 0 := by
      intro h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or, BitVec.toNatInt,
        Int.ofNat_eq_natCast] at hsplit
      refine hsplit.2.1 ?_
      rw [Int.tmod_eq_emod_of_nonneg (by omega)]
      omega
    simp only [show sys_misaligned_byte_by_byte = false from rfl, Bool.false_eq_true, ↓reduceIte]
    unfold split_access
    -- the pieces are of `2 ^ m` bytes, for `m` at most the `k` of `width = 2 ^ k`
    obtain ⟨k, hk, rfl, hctz⟩ : ∃ k, k ≤ 3 ∧ width = 2 ^ k ∧
        BitVec.countTrailingZeros (to_bits (l := 12 + 1) width) = k := by
      rcases hw with rfl | rfl | rfl | rfl
      exacts [⟨0, by decide, rfl, by decide⟩, ⟨1, by decide, rfl, by decide⟩,
        ⟨2, by decide, rfl, by decide⟩, ⟨3, by decide, rfl, by decide⟩]
    generalize BitVec.countTrailingZeros a = c
    simp only [hctz]
    have hP : (2 : ℤ) ^ (min (c : ℤ) (k : ℤ)) = ((2 ^ min c k : ℕ) : ℤ) := by
      show (2 : ℤ) ^ (min (c : ℤ) (k : ℤ)).toNat = _
      rw [show (min (c : ℤ) (k : ℤ)).toNat = min c k by omega]
      push_cast; rfl
    have hdvd : 2 ^ min c k ∣ 2 ^ k := Nat.pow_dvd_pow 2 (min_le_right _ _)
    have hdiv : ((2 ^ k : ℕ) : ℤ).tdiv ((2 ^ min c k : ℕ) : ℤ) = ((2 ^ k / 2 ^ min c k : ℕ) : ℤ) :=
      (Int.ofNat_tdiv _ _).symm
    refine ⟨2 ^ k / 2 ^ min c k, 2 ^ min c k, ?_, Nat.div_mul_cancel hdvd, ?_, Or.inr hmod⟩
    · have hassert : (2 ^ k == (((2 ^ k / 2 ^ min c k : ℕ) : ℤ) * ((2 ^ min c k : ℕ) : ℤ)).toNat)
          = true := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd, Int.toNat_natCast, beq_self_eq_true]
      simp only [hP, hdiv, hassert]
      rfl
    · have : min c k ≤ 3 := by omega
      generalize min c k = m at *
      interval_cases m <;> simp

/-- `n` bytes of memory, as a number: the bytes do not overflow. -/
lemma readBytes_toNat (mem : ℕ → BitVec 8) (a n : ℕ) :
    (readBytes mem a n).toNat = ∑ i ∈ Finset.range n, (mem (a + i)).toNat * 256 ^ i := by
  unfold readBytes
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hx : (mem (a + n)).toNat ≤ 255 := by have := (mem (a + n)).isLt; omega
    have := Nat.mul_le_mul_right (256 ^ n) hx
    rw [show (2 : ℕ) ^ 8 = 256 from rfl] at ih ⊢
    omega

/-- `m + n` bytes of memory are the `m` from `a`, then the `n` above them. -/
lemma readBytes_add (mem : ℕ → BitVec 8) (a m n : ℕ) :
    (readBytes mem a (m + n)).toNat =
      (readBytes mem a m).toNat + (readBytes mem (a + m) n).toNat * 256 ^ m := by
  simp only [readBytes_toNat, Finset.sum_range_add, Finset.sum_mul, pow_add, add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Regions and the PMA Check -/

/-- A small width, as the model's 64 bits. -/
lemma to_bits_small (w : ℕ) (hw : w ≤ 8) : to_bits (l := 64) w = BitVec.ofNat 64 w := by
  interval_cases w <;> decide

/-- Whether the `width` bytes from `a` are in the region from `base`, `size` bytes long. -/
lemma range_subset_iff (a : BitVec 64) (w base size : ℕ) (hw : w ≤ 8) (hb : base < 2 ^ 63)
    (hs : size < 2 ^ 63) (h : base ≤ a.toNat ∧ a.toNat + w ≤ base + size) :
    range_subset (zero_extend (m := 64) a) (to_bits (l := 64) w) (BitVec.ofNat 64 base)
      (BitVec.ofNat 64 size) = true := by
  rw [to_bits_small w hw]
  simp only [range_subset, zopz0zIzJ_u, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNatInt,
    Bool.and_eq_true]
  simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  simp only [decide_eq_true_eq, Int.ofNat_eq_natCast, Int.ofNat_le]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The `width` bytes from `a` are not in the region from `base`, `size` bytes long, if they are
not all inside it. -/
lemma range_subset_of_not (a : BitVec 64) (w base size : ℕ) (hw : 1 ≤ w ∧ w ≤ 8)
    (hb : base < 2 ^ 63) (hs : size < 2 ^ 63) (ha : a.toNat < 2 ^ 63)
    (h : ¬ (base ≤ a.toNat ∧ a.toNat + w ≤ base + size)) :
    range_subset (zero_extend (m := 64) a) (to_bits (l := 64) w) (BitVec.ofNat 64 base)
      (BitVec.ofNat 64 size) = false := by
  rw [to_bits_small w hw.2]
  simp only [range_subset, zopz0zIzJ_u, zero_extend, Sail.BitVec.zeroExtend, BitVec.toNatInt,
    Bool.and_eq_false_iff]
  simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [decide_eq_false_iff_not, Int.ofNat_eq_natCast, Int.ofNat_le]
  omega

/-- An access inside the input's region is in it. -/
lemma matching_pma_region_input (a : BitVec 64) (w : ℕ) (hw : 1 ≤ w ∧ w ≤ 8)
    (h : INPUT_ADDR ≤ a.toNat ∧ a.toNat + w ≤ INPUT_ADDR + INPUT_WINDOW_SIZE) :
    matching_pma_region ziskRegions (.Physaddr a) w = some inputRegion := by
  have h1 := range_subset_iff a w INPUT_ADDR INPUT_WINDOW_SIZE hw.2 (by decide) (by decide) h
  simp only [matching_pma_region, ziskRegions, matching_pma_region_bits_range, inputRegion,
    pmaRegion, bits_of_physaddr, h1, ↓reduceIte]

/-- An access inside the ROM's region is in it. -/
lemma matching_pma_region_rom_data (a : BitVec 64) (w : ℕ) (hw : 1 ≤ w ∧ w ≤ 8)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + w ≤ ROM_ADDR + ROM_SIZE) :
    matching_pma_region ziskRegions (.Physaddr a) w = some romRegion := by
  have h0 := range_subset_of_not a w INPUT_ADDR INPUT_WINDOW_SIZE hw (by decide) (by decide)
    (by unfold ROM_ADDR ROM_SIZE at h; omega)
    (by unfold ROM_ADDR ROM_SIZE at h; unfold INPUT_ADDR INPUT_WINDOW_SIZE; omega)
  have h1 := range_subset_iff a w ROM_ADDR ROM_SIZE hw.2 (by decide) (by decide) h
  simp only [matching_pma_region, ziskRegions, matching_pma_region_bits_range, inputRegion,
    romRegion, pmaRegion, bits_of_physaddr, h0, h1, ↓reduceIte, Bool.false_eq_true]

/-- An access inside the RAM's region is in it. -/
lemma matching_pma_region_ram (a : BitVec 64) (w : ℕ) (hw : 1 ≤ w ∧ w ≤ 8)
    (h : RAM_ADDR ≤ a.toNat ∧ a.toNat + w ≤ RAM_ADDR + RAM_WINDOW_SIZE) :
    matching_pma_region ziskRegions (.Physaddr a) w = some ramRegion := by
  have hlt : a.toNat < 2 ^ 63 := by unfold RAM_ADDR RAM_WINDOW_SIZE at h; omega
  have h0 := range_subset_of_not a w INPUT_ADDR INPUT_WINDOW_SIZE hw (by decide) (by decide) hlt
    (by unfold RAM_ADDR at h; unfold INPUT_ADDR INPUT_WINDOW_SIZE; omega)
  have h1 := range_subset_of_not a w ROM_ADDR ROM_SIZE hw (by decide) (by decide) hlt
    (by unfold RAM_ADDR at h; unfold ROM_ADDR ROM_SIZE; omega)
  have h2 := range_subset_iff a w RAM_ADDR RAM_WINDOW_SIZE hw.2 (by decide) (by decide) h
  simp only [matching_pma_region, ziskRegions, matching_pma_region_bits_range, inputRegion,
    romRegion, ramRegion, pmaRegion, bits_of_physaddr, h0, h1, h2, ↓reduceIte, Bool.false_eq_true]

/-- A data access the region allows: a load, or a store to a writable region. -/
def DataAccess (acc : MemoryAccessType mem_payload) (wr : Bool) : Prop :=
  acc = .Load .Data ∨ (acc = .Store .Data ∧ wr = true)

/-- The PMA check of a data access inside a region, its splitting as the granule check says. -/
lemma interpret_pmaCheck_data (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (acc : MemoryAccessType mem_payload) (hacc : DataAccess acc wr)
    (s : RvState) (a : BitVec 64) (width : ℕ)
    (hreg : s.regs .pma_regions = ziskRegions)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (sp : Splittability) (g : ℕ)
    (hmag : interpret fi pick (mag_pma_check (pmaRegion base size mt wr ex).attributes acc
        (.Physaddr a) width) s = .ok (.Ok (sp, g)) s) :
    interpret fi pick (pmaCheck (.Physaddr a) width acc .PBMT_PMA false) s =
      .ok (.Ok ⟨sp, g⟩) s := by
  unfold pmaCheck
  sailE_rfl'
  rw [hreg, hm]
  simp only [sailE_pure_bind]
  -- every region is readable, and the store's is writable
  rcases hacc with rfl | ⟨rfl, rfl⟩
  · dsimp only
    sailE_step (show interpret fi pick (mag_pma_check (override_PMA
      (pmaRegion base size mt wr ex).attributes .PBMT_PMA) (.Load .Data) (.Physaddr a) width) s =
        .ok (.Ok (sp, g)) s from hmag)
    rfl
  · dsimp only
    sailE_step (show interpret fi pick (mag_pma_check (override_PMA
      (pmaRegion base size mt true ex).attributes .PBMT_PMA) (.Store .Data) (.Physaddr a) width) s =
        .ok (.Ok (sp, g)) s from hmag)
    rfl

/-- The same, with PMP, which allows every access, asked only on a failure. -/
lemma interpret_check_pma_with_pmp_priority_data (base size : ℕ) (mt : MemoryRegionType)
    (wr ex : Bool) (acc : MemoryAccessType mem_payload) (hacc : DataAccess acc wr)
    (s : RvState) (a : BitVec 64) (width : ℕ)
    (hreg : s.regs .pma_regions = ziskRegions)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (sp : Splittability) (g : ℕ)
    (hmag : interpret fi pick (mag_pma_check (pmaRegion base size mt wr ex).attributes acc
        (.Physaddr a) width) s = .ok (.Ok (sp, g)) s) :
    interpret fi pick (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (.Physaddr a)
        width false) s = .ok (.Ok ⟨sp, g⟩) s := by
  unfold check_pma_with_pmp_priority
  sail_step interpret_pmaCheck_data base size mt wr ex acc hacc s a width hreg hm sp g hmag
  rfl

/-- The granule check of a data access in a region never fails: an access it does not allow
unsplit, it splits. -/
lemma interpret_mag_pma_check_ok (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (acc : MemoryAccessType mem_payload) (hacc : acc = .Load .Data ∨ acc = .Store .Data)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width ≤ 8) :
    ∃ sp g, interpret fi pick (mag_pma_check (pmaRegion base size mt wr ex).attributes
        acc (.Physaddr a) width) s = .ok (.Ok (sp, g)) s := by
  have hb : decide (width ≤ Functions.xlen_bytes) = true := by
    rw [show Functions.xlen_bytes = 8 from rfl]; simpa using hw
  unfold mag_pma_check
  by_cases hc : (is_aligned_paddr (.Physaddr a) width || (decide (width ≤ Functions.xlen_bytes) &&
      within_pma_mag (pmaRegion base size mt wr ex).attributes (.Physaddr a) width false)) = true
  · refine ⟨.CannotSplit, 0, ?_⟩
    rcases hacc with rfl | rfl <;>
    · sail_rfl
      beta_reduce
      simp only [show is_vector_access (.Load .Data) = false from rfl,
        show is_vector_access (.Store .Data) = false from rfl, hc, ↓reduceIte]
      rfl
  · refine ⟨.CanSplit, 4, ?_⟩
    simp only [Bool.not_eq_true] at hc
    rcases hacc with rfl | rfl <;>
    · sail_rfl
      beta_reduce
      simp only [show is_vector_access (.Load .Data) = false from rfl,
        show is_vector_access (.Store .Data) = false from rfl, hc, Bool.false_eq_true, ↓reduceIte]
      sail_rfl
      simp only [hb]
      rfl

/-! ## The Read Loop -/

/-- The first `i` pieces of `sw` bytes from `a` that a load reads, as one number. -/
def loadPieces (fi : BitVec 64) (mem : ℕ → BitVec 8) (a sw i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (loadValue fi mem (a + j * sw) sw).toNat * 2 ^ (8 * sw * j)

/-- The pieces a load reads fit in their bytes. -/
lemma loadPieces_lt (fi : BitVec 64) (mem : ℕ → BitVec 8) (a sw i : ℕ) :
    loadPieces fi mem a sw i < 2 ^ (8 * sw * i) := by
  induction i with
  | zero => simp [loadPieces]
  | succ i ih =>
    unfold loadPieces at ih ⊢
    rw [Finset.sum_range_succ, Nat.mul_succ, pow_add]
    have hv := (loadValue fi mem (a + i * sw) sw).isLt
    have hv' : (loadValue fi mem (a + i * sw) sw).toNat ≤ 2 ^ (8 * sw) - 1 := by omega
    have := Nat.mul_le_mul_right (2 ^ (8 * sw * i)) hv'
    have hp : 0 < 2 ^ (8 * sw) := Nat.two_pow_pos _
    rw [Nat.sub_mul, one_mul] at this
    rw [mul_comm (2 ^ (8 * sw * i))]
    have : 2 ^ (8 * sw) * 2 ^ (8 * sw * i) ≥ 2 ^ (8 * sw * i) := Nat.le_mul_of_pos_left _ hp
    omega

/-- Adding a natural number to an address that does not wrap. -/
lemma addInt_natCast_toNat (a : BitVec 64) (j : ℕ) (h : a.toNat + j < 2 ^ 64) :
    (BitVec.addInt a (j : ℤ)).toNat = a.toNat + j := by
  simp only [BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt]
  have : ((j : ℤ) % ((2 ^ 64 : ℕ) : ℤ)).toNat = j := by
    rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]; simp
  rw [this, Nat.mod_eq_of_lt h]

/-- `readBytes_add`, for a count that is the sum. -/
lemma readBytes_add' (mem : ℕ → BitVec 8) (a m n t : ℕ) (h : m + n = t) :
    (readBytes mem a t).toNat =
      (readBytes mem a m).toNat + (readBytes mem (a + m) n).toNat * 256 ^ m := by
  subst h; exact readBytes_add mem a m n

/-- Pieces of fewer than 8 bytes are never the free input: they are the memory they cover. -/
lemma loadPieces_readBytes (fi : BitVec 64) (mem : ℕ → BitVec 8) (a sw n : ℕ) (hsw : sw ≠ 8) :
    loadPieces fi mem a sw n = (readBytes mem a (n * sw)).toNat := by
  induction n with
  | zero => simp [loadPieces, readBytes]
  | succ n ih =>
    unfold loadPieces at ih ⊢
    rw [Finset.sum_range_succ, ih, readBytes_add' mem a (n * sw) sw _ (Nat.succ_mul n sw).symm]
    simp only [loadValue, hsw, and_false, ↓reduceIte]
    rw [show (256 : ℕ) ^ (n * sw) = 2 ^ (8 * sw * n) by
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]; ring_nf]

/-- A data load of `width` bytes inside one of ZisK's regions reads them, split or not: the free
input for the 8-byte read of it, memory otherwise. -/
lemma interpret_checked_mem_read_load (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) :
    interpret fi pick (checked_mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) width
        false false false false) s =
      .ok (.Ok (loadValue fi s.mem a.toNat width, ())) s := by
  obtain ⟨sp, g, hmag⟩ := interpret_mag_pma_check_ok (fi := fi) (pick := pick) base size mt
    wr ex _ (Or.inl rfl) s a width (by omega)
  obtain ⟨N, sw, hsplit, hNsw, hsw, hN⟩ := interpret_split_misaligned (fi := fi) (pick := pick)
    s a width g sp hw
  unfold checked_mem_read
  sailE_step' interpret_check_pma_with_pmp_priority_data base size mt wr ex _ (Or.inl rfl) s a width
    hreg hm sp g hmag
  simp only [sailE_pure_bind]
  sailE_step hsplit
  sailE_rfl
  have hN0 : 0 < N := by rcases hw with h | h | h | h <;> subst h <;> rcases hsw with h' | h' | h' | h' <;> subst h' <;> omega
  simp only [freeM_bind_assoc, Int.toNat_natCast, misaligned_order,
    show sys_misaligned_order_decreasing = false from rfl, Bool.false_eq_true, ↓reduceIte,
    untilFuelM]
  rw [show Int.toNat 0 = 0 from rfl]
  refine interpret_loop _ (D := BitVec (8 * (N : ℤ) * (sw : ℤ)).toNat)
    (fun i d => d.toNat = loadPieces fi s.mem a.toNat sw i) N s _ _ _ hN0 ?_ ?_ ?_
  · simp [loadPieces, zeros]
  · intro i d hi hP
    refine ⟨?d', ?hP, ?hR⟩
    case hR =>
      intro k
      simp only [freeM_bind_assoc]
      sailE_rfl
      sailE_step interpret_pmpCheck _ _ _ _ _
      simp only [sailE_pure_bind]
      sailE_step interpret_within_mmio_readable _ _ _ hhtif
      simp only [Bool.false_eq_true, ↓reduceIte]
      sailE_step' interpret_read_ram_load _ _ sw hsw
      simp only [sailE_pure_bind]
      -- the flags: the last piece ends the loop
      have hflag : (if (i == ((N : ℤ) - 1).toNat) = true then (true, i)
          else (false, ((i : ℤ) + 1).toNat)) = (decide (i + 1 = N), if i + 1 = N then i else i + 1) := by
        by_cases h : i + 1 = N
        · have : (i == ((N : ℤ) - 1).toNat) = true := by simp only [beq_iff_eq]; omega
          simp only [this, h, ↓reduceIte, decide_true]
        · have : (i == ((N : ℤ) - 1).toNat) = false := by simp only [beq_eq_false_iff_ne]; omega
          simp only [this, h, ↓reduceIte, decide_false, Bool.false_eq_true]
          congr 1
      rw [hflag]
    case hP =>
      have hlt := loadPieces_lt fi s.mem a.toNat sw i
      have hmul : (i + 1) * sw ≤ N * sw := Nat.mul_le_mul_right _ hi
      have haddr : (BitVec.addInt (bits_of_physaddr (.Physaddr a)) ((i : ℤ) * (sw : ℤ))).toNat =
          a.toNat + i * sw := by
        rw [← Nat.cast_mul]
        exact addInt_natCast_toNat a (i * sw) (by rw [Nat.succ_mul] at hmul; omega)
      rw [haddr]
      simp only [BitVec.toNat_setWidth, BitVec.updateSubrange]
      -- the widths, as numbers
      have hsw1 : 1 ≤ sw := by omega
      have hlo : (8 * (i : ℤ) * (sw : ℤ)).toNat = 8 * sw * i := by
        rw [show 8 * (i : ℤ) * (sw : ℤ) = ((8 * sw * i : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
      have hlen : (8 * ((i : ℤ) + 1) * (sw : ℤ) - 1).toNat - (8 * (i : ℤ) * (sw : ℤ)).toNat + 1 =
          8 * sw := by
        rw [hlo, show 8 * ((i : ℤ) + 1) * (sw : ℤ) - 1 = ((8 * sw * i + 8 * sw - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Int.toNat_natCast]
        omega
      have hW : (8 * (N : ℤ) * (sw : ℤ)).toNat = 8 * N * sw := by
        rw [show 8 * (N : ℤ) * (sw : ℤ) = ((8 * N * sw : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
      have hd : d.toNat < 2 ^ (8 * N * sw) := hW ▸ d.isLt
      have hiN : 8 * sw * i + 8 * sw ≤ 8 * N * sw := by
        have := Nat.mul_le_mul_left 8 hmul
        rw [show 8 * sw * i + 8 * sw = 8 * ((i + 1) * sw) by ring,
          show 8 * N * sw = 8 * (N * sw) by ring]
        exact this
      rw [updateSubrange'_toNat _ _ _ _ ?hx ?hl]
      case hx =>
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hd, hP, hlo]
        exact hlt
      case hl => rw [hlen, hlo]; exact hiN
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hd, hP, hlen,
        Nat.mod_eq_of_lt (loadValue fi s.mem (a.toNat + i * sw) sw).isLt, hlo, hW]
      -- one more piece
      have hsucc : loadPieces fi s.mem a.toNat sw i +
          (loadValue fi s.mem (a.toNat + i * sw) sw).toNat * 2 ^ (8 * sw * i) =
          loadPieces fi s.mem a.toNat sw (i + 1) := by
        simp only [loadPieces, Finset.sum_range_succ]
      rw [hsucc, Nat.mod_eq_of_lt (lt_of_lt_of_le (loadPieces_lt _ _ _ _ _)
        (Nat.pow_le_pow_right (by norm_num) (by rw [Nat.mul_succ]; exact hiN)))]
  -- the pieces put together: the value
  · intro d hd
    have hW : (8 * (N : ℤ) * (sw : ℤ)).toNat = 8 * N * sw := by
      rw [show 8 * (N : ℤ) * (sw : ℤ) = ((8 * N * sw : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    have hdlt : d.toNat < 2 ^ (8 * N * sw) := hW ▸ d.isLt
    have hval : loadPieces fi s.mem a.toNat sw N = (loadValue fi s.mem a.toNat width).toNat := by
      by_cases hN1 : N = 1
      · subst hN1
        rw [one_mul] at hNsw
        subst hNsw
        simp [loadPieces]
      · have hmod := hN.resolve_left hN1
        have hsw8 : sw ≠ 8 := by
          rintro rfl
          rcases hw with h | h | h | h <;> subst h <;> omega
        rw [loadPieces_readBytes _ _ _ _ _ hsw8, hNsw]
        have hfree : ¬ (a.toNat = FREE_INPUT_ADDR ∧ width = 8) := by
          rintro ⟨ha, rfl⟩
          rw [ha] at hmod
          exact hmod (by decide)
        simp only [loadValue, hfree, ↓reduceIte]
    have hX : BitVec.setWidth (8 * width) (BitVec.setWidth (8 * N * sw) d) =
        loadValue fi s.mem a.toNat width := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hdlt, hd, hval]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
    simp only [sailE_pure_bind]
    rw [hX]
    rfl

/-! ## Loads -/

/-- A data access in machine mode, with `mstatus.MPRV` clear and pointer masking off: in machine
mode, with no pointer masking. -/
lemma interpret_default_access_info_data (acc : MemoryAccessType mem_payload)
    (hacc : acc = .Load .Data ∨ acc = .Store .Data) (s : RvState)
    (hp : s.regs .cur_privilege = .Machine) (hmprv : _get_Mstatus_MPRV (s.regs .mstatus) = 0#1)
    (hpmm : _get_Seccfg_PMM (s.regs .mseccfg) = 0#2) :
    interpret fi pick (default_access_info acc) s =
      .ok { eff_privilege := .Machine, pmlen := 0, as_guest := false } s := by
  rcases hacc with rfl | rfl <;>
  · unfold default_access_info
    sail_rfl
    sail_rfl
    rw [hp]
    unfold effectivePrivilege
    simp only [hmprv]
    sail_rfl
    unfold get_pmlen is_pmm_applicable
    simp only [freeM_bind_assoc]
    sail_rfl
    sail_rfl
    -- a data access, with pointer masking applicable
    rw [ite_eq_left (by rfl)]
    unfold get_pmm
    simp only [freeM_bind_assoc]
    sail_rfl
    simp only [hpmm]
    rfl

/-- An access of at most 8 bytes that crosses a page crosses an 8-byte boundary: it starts in the
last `8 - a % 8` bytes before it, fewer than its width. -/
lemma page_cross (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (M : BitVec 64) (hM : M = 0xFFFFFFFFFFFFF000#64)
    (h : ¬ a &&& M = Sail.BitVec.subInt (Sail.BitVec.addInt a (width : ℤ)) 1 &&& M) :
    (8 : ℤ) - ((a.toNat % 8 : ℕ) : ℤ) < (width : ℤ) := by
  subst hM
  by_contra hc
  apply h
  have h7 : (a &&& 7#64).toNat = a.toNat % 8 := by
    rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hle : (a &&& 7#64) + BitVec.ofNat 64 width ≤ 8#64 := by
    rw [BitVec.le_def, BitVec.toNat_add, h7, BitVec.toNat_ofNat]
    have : width ≤ 8 := by omega
    rw [Nat.mod_eq_of_lt (by omega : width < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [Sail.BitVec.subInt, Sail.BitVec.addInt]
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [Nat.cast_ofNat, Nat.cast_one, BitVec.ofInt_ofNat] at hle ⊢ <;>
    bv_decide

/-- Splitting an access on a page boundary does not fail. -/
lemma interpret_split_on_page_boundary (s : RvState) (a : BitVec 64) (width : ℕ)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) :
    ∃ p, interpret fi pick (split_on_page_boundary a width) s = .ok p s := by
  unfold split_on_page_boundary
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    refine ⟨?p, ?hp⟩
    case hp =>
    have hx : (BitVec.extractLsb 2 0 a).toNat = a.toNat % 8 := by
      simp [BitVec.extractLsb_toNat]
    have hassert : (8 : ℤ) - ((BitVec.extractLsb 2 0 a).toNat : ℤ) < (width : ℤ) := by
      rw [hx]
      simp only [Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq] at h
      exact page_cross a width hw _ (by dsimp only [Sail.BitVec.length]; decide) h
    simp only [Sail.BitVec.extractLsb, BitVec.toNatInt, Int.reduceSub,
      Int.reduceToNat, Nat.sub_zero, Nat.reduceAdd, Int.ofNat_eq_natCast,
      show (2 : ℤ) ^ (3 : ℤ) = 8 from rfl]
    rw [decide_eq_true hassert]
    rfl

/-- `interpret_checked_mem_read_load`, with the model's callbacks around it. -/
lemma interpret_mem_read_load (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) :
    interpret fi pick (mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) width
        false false false) s =
      .ok (.Ok (loadValue fi s.mem a.toNat width)) s := by
  unfold mem_read mem_read_priv_meta
  simp only [freeM_bind_assoc]
  sail_step interpret_checked_mem_read_load base size mt wr ex s a width hw hreg hhtif hm hfit
  rfl

/-- A data load's read at `a`, in machine mode: no translation, then memory. -/
lemma interpret_translate_and_read_value_load (base size : ℕ) (mt : MemoryRegionType)
    (wr ex : Bool) (s : RvState) (a : BitVec 64) (width : ℕ)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (hp : s.regs .cur_privilege = .Machine)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) :
    interpret fi pick (translate_and_read_value (.Virtaddr a) width (.Load .Data)
        { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) s =
      .ok (.Ok (.Physaddr a, loadValue fi s.mem a.toNat width)) s := by
  unfold translate_and_read_value
  have hz : (zero_extend (m := 64) a) = a := by simp [zero_extend, Sail.BitVec.zeroExtend]
  sail_step interpret_translateAddr _ _ _ hp rfl
  rw [hz]
  sail_step interpret_mem_read_load base size mt wr ex s a width hw hreg hhtif hm hfit
  rfl

/-- No trigger matches after a memory access. -/
lemma interpret_match_memory_trigger_after (priv : Privilege) (payload : MemoryTriggerPayload)
    (gva : Bool) (s : RvState) :
    interpret fi pick (match_memory_trigger_after priv payload gva) s = .ok () s := by
  unfold match_memory_trigger_after
  simp only [currentlyEnabled_sdtrig]
  rfl

/-- A value written over all of a value that is 0 is the value. -/
lemma updateSubrange_all {n : ℕ} (hn : 0 < n) (z : BitVec (8 * n)) (hz : z.toNat = 0) (k : ℤ)
    (hk : k = n) (v : BitVec (8 * n)) :
    Sail.BitVec.updateSubrange z ((8 * k) - 1).toNat 0
      (BitVec.setWidth (((8 * k) - 1).toNat - 0 + 1) v) = v := by
  subst hk
  apply BitVec.eq_of_toNat_eq
  have hlen : ((8 * (n : ℤ)) - 1).toNat - 0 + 1 = 8 * n := by omega
  simp only [Sail.BitVec.updateSubrange]
  rw [updateSubrange'_toNat _ _ _ _ (by simp [hz]) (by rw [hlen]; omega)]
  simp only [hz, BitVec.toNat_setWidth, hlen, pow_zero, mul_one, zero_add]
  exact Nat.mod_eq_of_lt v.isLt

/-- The read of a data load in machine mode, inside one of ZisK's regions. -/
lemma interpret_vmem_read_addr_load (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hp : s.regs .cur_privilege = .Machine)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width = some (pmaRegion base size mt wr ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) :
    interpret fi pick (vmem_read_addr (.Virtaddr a) width (.Load .Data)
        { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) s =
      .ok (.Ok (loadValue fi s.mem a.toNat width)) s := by
  unfold vmem_read_addr
  simp only [freeM_bind_assoc]
  -- no trigger, and a misaligned load is allowed
  sailE_rfl
  sailE_step interpret_match_memory_trigger_before _ _ _ _
  simp only [sailE_pure_bind, show plat_misaligned_exception (.Load .Data) false = none from rfl,
    ite_self]
  -- one access: no translation, so no page to split on
  obtain ⟨p, hpb⟩ := interpret_split_on_page_boundary (fi := fi) (pick := pick) s a width hw
  sailE_step hpb
  sailE_rfl
  simp only [show sys_misaligned_order_decreasing = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, sailE_pure_bind]
  simp only [show (SATPMode.Bare != SATPMode.Bare) = false from rfl, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  sailE_step interpret_translate_and_read_value_load base size mt wr ex s a width hw hp hreg hhtif
    hm hfit
  simp only [sailE_pure_bind]
  sailE_rfl
  sailE_step interpret_match_memory_trigger_after _ _ _ _
  -- one access of all the bytes: the value read
  show interpret fi pick (SailME.run (pure (Ok (Sail.BitVec.updateSubrange (zeros (n := 8 * width))
    ((8 * (width : ℤ)) - 1).toNat 0 (BitVec.setWidth (((8 * (width : ℤ)) - 1).toNat - 0 + 1)
      (loadValue fi s.mem a.toNat width)))))) s = _
  rw [updateSubrange_all (by omega) _ (by simp [zeros]) _ rfl]
  rfl

/-- The address of a data access in machine mode, with no pointer masking: `x rs + offset`. -/
lemma interpret_get_transformed_data_addr (s : RvState) (rs : BitVec 5) (offset : BitVec 64)
    (acc : MemoryAccessType mem_payload) (width : ℕ) :
    interpret fi pick (get_transformed_data_addr (.Regidx rs) offset acc
        { eff_privilege := .Machine, pmlen := 0, as_guest := false } width) s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.x rs.toNat + offset))) s := by
  unfold get_transformed_data_addr ext_data_get_addr
  simp only [freeM_bind_assoc]
  sail_step interpret_rX_bits _ _
  unfold transform_effective_address
  repeat sail_rfl
  have h : pm_transform_PA (.Virtaddr (s.x rs.toNat + offset)) 0 =
      .Virtaddr (s.x rs.toNat + offset) := by
    simp only [pm_transform_PA, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [show Functions.xlen - 1 + 1 = 64 from rfl]
  exact congrArg (fun v => EStateM.Result.ok (Ext_DataAddr_Check.Ext_DataAddr_OK v) s) h

/-- A data load in machine mode at `x rs + offset`, inside one of ZisK's regions. -/
lemma interpret_vmem_read_load (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (s : RvState) (rs : BitVec 5) (offset : BitVec 64) (width : ℕ)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (hp : s.regs .cur_privilege = .Machine)
    (hmprv : _get_Mstatus_MPRV (s.regs .mstatus) = 0#1)
    (hpmm : _get_Seccfg_PMM (s.regs .mseccfg) = 0#2)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr (s.x rs.toNat + offset)) width =
      some (pmaRegion base size mt wr ex))
    (hfit : (s.x rs.toNat + offset).toNat + width ≤ 2 ^ 64) :
    interpret fi pick (vmem_read (.Regidx rs) offset width (.Load .Data) false false false) s =
      .ok (.Ok (loadValue fi s.mem (s.x rs.toNat + offset).toNat width)) s := by
  unfold vmem_read vmem_read_explicit
  sail_step interpret_default_access_info_data _ (Or.inl rfl) s hp hmprv hpmm
  sailE_step' interpret_get_transformed_data_addr _ _ _ _ _
  simp only [sailE_pure_bind]
  sailE_step interpret_vmem_read_addr_load base size mt wr ex s _ width hw hp hreg hhtif hm hfit
  rfl

/-- A load from `x rs1 + imm`, inside one of ZisK's regions, in machine mode: `x rd` is what it
reads, extended to 64 bits. -/
lemma interpret_execute_load (base size : ℕ) (mt : MemoryRegionType) (wr ex : Bool)
    (imm : BitVec 12) (rs1 rd : BitVec 5) (u : Bool) (width : ℕ) (s : RvState)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (hp : s.regs .cur_privilege = .Machine)
    (hmprv : _get_Mstatus_MPRV (s.regs .mstatus) = 0#1)
    (hpmm : _get_Seccfg_PMM (s.regs .mseccfg) = 0#2)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions
      (.Physaddr (s.x rs1.toNat + sign_extend (m := 64) imm)) width =
        some (pmaRegion base size mt wr ex))
    (hfit : (s.x rs1.toNat + sign_extend (m := 64) imm).toNat + width ≤ 2 ^ 64) :
    interpret fi pick
        (execute (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, u, width)))) s =
      .ok (.Retire_Success ()) (s.setX rd.toNat (extend_value u
        (loadValue fi s.mem (s.x rs1.toNat + sign_extend (m := 64) imm).toNat width))) := by
  show interpret fi pick
    (execute_Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, u, width))) s = _
  unfold execute_Make_instruction_L
  have ha : decide ((width : ℤ) ≤ (Functions.xlen_bytes : ℤ)) = true := by
    rw [show Functions.xlen_bytes = 8 from rfl, decide_eq_true_eq]; omega
  simp only [ha, Int.toNat_natCast]
  sail_rfl
  sail_step interpret_vmem_read_load base size mt wr ex s rs1 _ width hw hp hmprv hpmm hreg hhtif
    hm hfit
  sail_step interpret_wX_bits rd _ _
  rfl

/-! ## Writing Memory -/

/-- A pure value of the identity monad, run, is the value. -/
lemma id_run_eq {α : Type} (a : Id α) : Id.run a = a := rfl

/-- A bind in the identity monad is the application. -/
lemma id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

/-- The model's bytes of a value of `n` bytes, as it writes them, put back together, are the value:
for the widths of a memory access. -/
lemma vecbytes_to_bitvec_to_bytes_le (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (x : BitVec (8 * n)) : vecbytes_to_bitvec (to_bytes_le (n := n) x) = x := by
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp only [to_bytes_le, Id.run, bind_pure]
    show vecbytes_to_bitvec (IntRange.forIn' (m := Id) _ _ _) = _
    unfold IntRange.forIn'
    simp only
    repeat bytes_step
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (by decide)]
    simp [vecbytes_to_bitvec, vectorUpdate, vectorInit, Vector.foldl, Vector.set!, id_pure_eq,
      Array.replicate, List.replicate, Array.setIfInBounds, Array.foldl, Sail.BitVec.extractLsb,
      id_run_eq, id_bind_eq]
    dsimp only [Nat.reduceMul] at x ⊢
    bv_decide

/-- A plain store's write of memory: of `n` bytes at `a`. -/
lemma interpret_write_ram (s : RvState) (a : BitVec 64) (n : ℕ)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (v : BitVec (8 * n)) :
    interpret fi pick (write_ram .Write_plain (.Store .Data) (.Physaddr a) n v ()) s =
      .ok true { s with mem := writeBytes s.mem a.toNat n v } := by
  unfold write_ram
  simp only [freeM_bind_assoc]
  repeat sail_rfl
  show EStateM.Result.ok true
    { s with mem := writeBytes s.mem a.toNat n (vecbytes_to_bitvec (to_bytes_le v)) } = _
  rw [vecbytes_to_bitvec_to_bytes_le n hn]

/-- A plain store's announcement of its address does nothing. -/
lemma interpret_write_ram_ea (s : RvState) (a : BitVec 64) (n : ℕ) :
    interpret fi pick (write_ram_ea .Write_plain (.Store .Data) (.Physaddr a) n) s = .ok () s := by
  unfold write_ram_ea
  simp only [freeM_bind_assoc]
  repeat sail_rfl
  rfl

/-- With no HTIF device, no address is a device's, for a write either. -/
lemma interpret_within_mmio_writable (a : physaddr) (width : ℕ) (s : RvState)
    (h : s.regs .htif_tohost_base = none) :
    interpret fi pick (within_mmio_writable a width) s = .ok false s := by
  unfold within_mmio_writable within_clint within_sig within_htif_writable
  simp only [show plat_have_clint = false from rfl, show plat_have_sig = false from rfl]
  show interpret fi pick (do
      let b ← (do
        let t ← readReg Register.htif_tohost_base
        match t with
        | none => pure false
        | some base => pure (zopz0zI_u a.1 (BitVec.addInt base ↑htif_tohost_size) &&
            zopz0zK_u (BitVec.addInt a.1 ↑width) base))
      pure (b && width≤b8)) s = _
  simp only [freeM_bind_assoc]
  sail_step interpret_readReg _ _
  rw [h]; rfl

/-! ## The Write Loops -/

/-- A store's announcement of its address, inside a writable region: it changes nothing. -/
lemma interpret_mem_write_ea_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width =
      some (pmaRegion base size mt true ex)) :
    interpret fi pick (mem_write_ea (.Physaddr a) width .Machine (.Store .Data) .PBMT_PMA
        false false false) s = .ok (.Ok ()) s := by
  obtain ⟨sp, g, hmag⟩ := interpret_mag_pma_check_ok (fi := fi) (pick := pick) base size mt
    true ex _ (Or.inr rfl) s a width (by omega)
  obtain ⟨N, sw, hsplit, hNsw, hsw, -⟩ := interpret_split_misaligned (fi := fi) (pick := pick)
    s a width g sp hw
  have hN0 : 0 < N := by
    rcases hw with h | h | h | h <;> subst h <;> rcases hsw with h' | h' | h' | h' <;> subst h' <;>
      omega
  unfold mem_write_ea
  sailE_step' interpret_check_pma_with_pmp_priority_data base size mt true ex _ (Or.inr ⟨rfl, rfl⟩)
    s a width hreg hm sp g hmag
  simp only [sailE_pure_bind]
  sailE_step hsplit
  sailE_rfl
  simp only [freeM_bind_assoc, Int.toNat_natCast, misaligned_order,
    show sys_misaligned_order_decreasing = false from rfl, Bool.false_eq_true, ↓reduceIte,
    untilFuelM]
  rw [show Int.toNat 0 = 0 from rfl]
  refine interpret_loop_gen _ Prod.fst (fun _ => rfl) _
    (fun i x s' => x = (false, i) ∧ s' = s) (fun _ s' => s' = s) N _ s _ _ hN0 ⟨rfl, rfl⟩ ?_ ?_
  · rintro i x s' hi ⟨rfl, rfl⟩
    refine ⟨?x', s', ?hR, ?hfl⟩
    case hR =>
      intro k
      simp only [freeM_bind_assoc]
      sailE_rfl
      sailE_step interpret_pmpCheck _ _ _ _ _
      simp only [sailE_pure_bind]
      sailE_step' interpret_within_mmio_writable _ _ _ hhtif
      simp only [show LeanRV64D.not false = true from rfl, ↓reduceIte]
      sailE_step interpret_write_ram_ea _ _ _
      rfl
    case hfl =>
      by_cases h : i + 1 = N
      · have : (i == ((N : ℤ) - 1).toNat) = true := by simp only [beq_iff_eq]; omega
        simp only [this, ↓reduceIte]
        exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => by omega⟩
      · have : (i == ((N : ℤ) - 1).toNat) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun _ => by omega, fun _ => ?_⟩
        simp only [true_and, and_true, Prod.mk.injEq]
        omega
  · rintro x s' rfl
    rfl

/-- `mem` with the `k` bytes from `a` taken from the number `d`, little-endian. -/
def writePrefix (mem : ℕ → BitVec 8) (a k d : ℕ) : ℕ → BitVec 8 :=
  fun b => if a ≤ b ∧ b < a + k then BitVec.ofNat 8 (d / 256 ^ (b - a)) else mem b

/-- Writing no bytes writes nothing. -/
lemma writePrefix_zero (mem : ℕ → BitVec 8) (a d : ℕ) : writePrefix mem a 0 d = mem := by
  funext b
  simp only [writePrefix, Nat.add_zero]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- Writing the next `sw` bytes of `d` above the first `k` writes the first `k + sw`. -/
lemma writePrefix_step (mem : ℕ → BitVec 8) (a k sw d : ℕ) (p : BitVec (8 * sw))
    (hp : p.toNat = d / 256 ^ k % 256 ^ sw) :
    writeBytes (writePrefix mem a k d) (a + k) sw p = writePrefix mem a (k + sw) d := by
  funext b
  simp only [writeBytes, writePrefix]
  by_cases h1 : a + k ≤ b ∧ b < a + k + sw
  · have h2 : a ≤ b ∧ b < a + (k + sw) := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, hp]
    obtain ⟨j, rfl⟩ : ∃ j, b = a + k + j := ⟨b - (a + k), by omega⟩
    have hj : j < sw := by omega
    rw [show a + k + j - (a + k) = j by omega, show a + k + j - a = k + j by omega,
      show sw = j + (sw - j) by omega, pow_add, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul, ← pow_add,
      Nat.mod_mod_of_dvd _ (by
        rw [show (2 : ℕ) ^ 8 = 256 ^ 1 by norm_num]
        exact Nat.pow_dvd_pow 256 (by omega))]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : a ≤ b ∧ b < a + k
    · have h2 : a ≤ b ∧ b < a + (k + sw) := by omega
      simp only [h3, h2, and_self, ↓reduceIte]
    · have h2 : ¬ (a ≤ b ∧ b < a + (k + sw)) := by omega
      simp only [h3, h2, ↓reduceIte]

/-- A store of `width` bytes inside a writable region writes them, split or not. -/
lemma interpret_checked_mem_write_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width =
      some (pmaRegion base size mt true ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) (v : BitVec (8 * width)) :
    interpret fi pick (checked_mem_write (.Physaddr a) width v (.Store .Data) .PBMT_PMA .Machine ()
        false false false) s =
      .ok (.Ok true) { s with mem := writeBytes s.mem a.toNat width v } := by
  obtain ⟨sp, g, hmag⟩ := interpret_mag_pma_check_ok (fi := fi) (pick := pick) base size mt
    true ex _ (Or.inr rfl) s a width (by omega)
  obtain ⟨N, sw, hsplit, hNsw, hsw, -⟩ := interpret_split_misaligned (fi := fi) (pick := pick)
    s a width g sp hw
  have hN0 : 0 < N := by
    rcases hw with h | h | h | h <;> subst h <;> rcases hsw with h' | h' | h' | h' <;> subst h' <;>
      omega
  unfold checked_mem_write
  sailE_step' interpret_check_pma_with_pmp_priority_data base size mt true ex _ (Or.inr ⟨rfl, rfl⟩)
    s a width hreg hm sp g hmag
  simp only [sailE_pure_bind]
  sailE_step hsplit
  sailE_rfl
  simp only [freeM_bind_assoc, Int.toNat_natCast, misaligned_order,
    show sys_misaligned_order_decreasing = false from rfl, Bool.false_eq_true, ↓reduceIte,
    untilFuelM]
  refine interpret_loop_gen _ Prod.fst (fun _ => rfl) _
    (fun i x s' => x = (false, i, true) ∧
      s' = { s with mem := writePrefix s.mem a.toNat (i * sw) v.toNat })
    (fun x s' => x.2.2 = true ∧ s' = { s with mem := writePrefix s.mem a.toNat width v.toNat })
    N _ s _ _ hN0 ⟨rfl, by rw [Nat.zero_mul, writePrefix_zero]⟩ ?_ ?_
  · rintro i x s' hi ⟨rfl, rfl⟩
    have hmul : (i + 1) * sw ≤ N * sw := Nat.mul_le_mul_right _ hi
    have haddr : (BitVec.addInt (bits_of_physaddr (.Physaddr a)) ((i : ℤ) * (sw : ℤ))).toNat =
        a.toNat + i * sw := by
      rw [← Nat.cast_mul]
      exact addInt_natCast_toNat a (i * sw) (by rw [Nat.succ_mul] at hmul; omega)
    refine ⟨?x', ?s', ?hR, ?hfl⟩
    case hR =>
      intro k
      simp only [freeM_bind_assoc]
      sailE_rfl
      sailE_step interpret_pmpCheck _ _ _ _ _
      simp only [sailE_pure_bind]
      sailE_step interpret_within_mmio_writable _ _
        { s with mem := writePrefix s.mem a.toNat (i * sw) v.toNat } hhtif
      simp only [Bool.false_eq_true, ↓reduceIte]
      sailE_step' interpret_write_ram _ _ sw hsw _
      -- the piece: the next `sw` bytes of the value
      have hsw1 : 1 ≤ sw := by omega
      have hlo : (8 * (i : ℤ) * (sw : ℤ)).toNat = 8 * (i * sw) := by
        rw [show 8 * (i : ℤ) * (sw : ℤ) = ((8 * (i * sw) : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
      have hhi : (8 * ((i : ℤ) + 1) * (sw : ℤ) - 1).toNat = 8 * (i * sw) + 8 * sw - 1 := by
        rw [show 8 * ((i : ℤ) + 1) * (sw : ℤ) - 1 = ((8 * (i * sw) + 8 * sw - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Int.toNat_natCast]
      have hpiece : (BitVec.setWidth (8 * sw) (Sail.BitVec.extractLsb v
          (8 * ((i : ℤ) + 1) * (sw : ℤ) - 1).toNat (8 * (i : ℤ) * (sw : ℤ)).toNat)).toNat =
          v.toNat / 256 ^ (i * sw) % 256 ^ sw := by
        simp only [BitVec.toNat_setWidth, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat, hlo, hhi,
          Nat.shiftRight_eq_div_pow]
        rw [show 8 * (i * sw) + 8 * sw - 1 - 8 * (i * sw) + 1 = 8 * sw by omega,
          Nat.mod_mod, show (2 : ℕ) ^ (8 * sw) = 256 ^ sw by rw [pow_mul]; norm_num,
          show (2 : ℕ) ^ (8 * (i * sw)) = 256 ^ (i * sw) by rw [pow_mul]; norm_num]
      have hmem : writeBytes (writePrefix s.mem a.toNat (i * sw) v.toNat)
          (BitVec.addInt (bits_of_physaddr (.Physaddr a)) ((i : ℤ) * (sw : ℤ))).toNat sw
          (BitVec.setWidth (8 * sw) (Sail.BitVec.extractLsb v
            (8 * ((i : ℤ) + 1) * (sw : ℤ) - 1).toNat (8 * (i : ℤ) * (sw : ℤ)).toNat)) =
          writePrefix s.mem a.toNat ((i + 1) * sw) v.toNat := by
        rw [haddr, writePrefix_step _ _ _ _ _ _ hpiece]
        congr 1
        ring
      dsimp only
      rw [hmem]
      -- the flags: the last piece ends the loop
      have hflag : (if (i == ((N : ℤ) - 1).toNat) = true then (true, i)
          else (false, ((i : ℤ) + 1).toNat)) = (decide (i + 1 = N), if i + 1 = N then i else i + 1) := by
        by_cases h : i + 1 = N
        · have : (i == ((N : ℤ) - 1).toNat) = true := by simp only [beq_iff_eq]; omega
          simp only [this, h, ↓reduceIte, decide_true]
        · have : (i == ((N : ℤ) - 1).toNat) = false := by simp only [beq_eq_false_iff_ne]; omega
          simp only [this, h, ↓reduceIte, decide_false, Bool.false_eq_true]
          congr 1
      rw [hflag]
      rfl
    case hfl =>
      by_cases h : i + 1 = N
      · simp only [h, decide_true, ↓reduceIte]
        exact ⟨fun _ => ⟨trivial, rfl, by rw [hNsw]⟩, fun h' => by omega⟩
      · simp only [h, decide_false, ↓reduceIte]
        exact ⟨fun h' => h'.elim, fun _ => ⟨trivial, rfl, trivial⟩⟩
  · rintro x s' ⟨hx, rfl⟩
    show EStateM.Result.ok (Ok x.2.2) _ = _
    rw [hx]
    rfl

/-! ## Stores -/

/-- Writing all the bytes of `v`, as the model extracts them, writes `v`. -/
lemma writeBytes_extract_all (mem : ℕ → BitVec 8) (a : ℕ) (k : ℤ) (width : ℕ) (hk : k = width)
    (v : BitVec (8 * width)) :
    writeBytes mem a k.toNat (BitVec.setWidth (8 * k.toNat)
      (Sail.BitVec.extractLsb v ((8 * k) - 1).toNat 0)) = writeBytes mem a width v := by
  subst hk
  funext b
  simp only [writeBytes, Int.toNat_natCast]
  split
  · congr 1
    simp only [BitVec.toNat_setWidth, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat,
      Nat.shiftRight_zero]
    rcases Nat.eq_zero_or_pos width with h | h
    · subst h; omega
    · rw [show ((8 * (width : ℤ)) - 1).toNat - 0 + 1 = 8 * width by omega,
        Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt v.isLt]
  · rfl

/-- `interpret_checked_mem_write_store`, with the model's callbacks around it. -/
lemma interpret_mem_write_value_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width =
      some (pmaRegion base size mt true ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) (v : BitVec (8 * width)) :
    interpret fi pick (mem_write_value (.Physaddr a) width v .Machine (.Store .Data) .PBMT_PMA
        false false false) s =
      .ok (.Ok true) { s with mem := writeBytes s.mem a.toNat width v } := by
  unfold mem_write_value mem_write_value_priv_meta
  sail_step interpret_checked_mem_write_store base size mt ex s a width hw hreg hhtif hm hfit v
  rfl

/-- The write of a data store in machine mode, inside a writable region of ZisK's. -/
lemma interpret_vmem_write_addr_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (s : RvState) (a : BitVec 64) (width : ℕ) (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hp : s.regs .cur_privilege = .Machine)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr a) width =
      some (pmaRegion base size mt true ex))
    (hfit : a.toNat + width ≤ 2 ^ 64) (v : BitVec (8 * width)) :
    interpret fi pick (vmem_write_addr (.Virtaddr a) width v (.Store .Data)
        { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) s =
      .ok (.Ok true) { s with mem := writeBytes s.mem a.toNat width v } := by
  unfold vmem_write_addr
  simp only [freeM_bind_assoc]
  -- no trigger, and a misaligned store is allowed
  sailE_rfl
  sailE_step interpret_match_memory_trigger_before _ _ _ _
  simp only [sailE_pure_bind, show plat_misaligned_exception (.Store .Data) false = none from rfl,
    ite_self]
  -- one access: no translation, so no page to split on
  obtain ⟨p, hpb⟩ := interpret_split_on_page_boundary (fi := fi) (pick := pick) s a width hw
  sailE_step hpb
  sailE_rfl
  simp only [show sys_misaligned_order_decreasing = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, sailE_pure_bind]
  rw [show (SATPMode.Bare != SATPMode.Bare && ((p.2 >b 0) && LeanRV64D.not false)) = false
    from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]
  have hz : (zero_extend (m := 64) a) = a := by simp [zero_extend, Sail.BitVec.zeroExtend]
  sailE_step interpret_translateAddr _ _ _ hp rfl
  rw [hz]
  sailE_step' interpret_mem_write_ea_store base size mt ex s a width hw hreg hhtif hm
  sailE_step' interpret_mem_write_value_store base size mt ex s a _ (by exact hw) hreg hhtif
    (by exact hm) (by exact hfit) _
  -- one access of all the bytes: the value written
  rw [writeBytes_extract_all _ _ _ width ?hk v]
  · rfl
  · rfl

/-- A data store in machine mode at `x rs + offset`, inside a writable region of ZisK's. -/
lemma interpret_vmem_write_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (s : RvState) (rs : BitVec 5) (offset : BitVec 64) (width : ℕ)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (hp : s.regs .cur_privilege = .Machine)
    (hmprv : _get_Mstatus_MPRV (s.regs .mstatus) = 0#1)
    (hpmm : _get_Seccfg_PMM (s.regs .mseccfg) = 0#2)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions (.Physaddr (s.x rs.toNat + offset)) width =
      some (pmaRegion base size mt true ex))
    (hfit : (s.x rs.toNat + offset).toNat + width ≤ 2 ^ 64) (v : BitVec (8 * width)) :
    interpret fi pick (vmem_write (.Regidx rs) offset width v (.Store .Data) false false false) s =
      .ok (.Ok true) { s with mem := writeBytes s.mem (s.x rs.toNat + offset).toNat width v } := by
  unfold vmem_write vmem_write_explicit
  sail_step interpret_default_access_info_data _ (Or.inr rfl) s hp hmprv hpmm
  sailE_step' interpret_get_transformed_data_addr _ _ _ _ _
  simp only [sailE_pure_bind]
  sailE_step interpret_vmem_write_addr_store base size mt ex s _ width hw hp hreg hhtif hm hfit v
  rfl

/-- A store to `x rs1 + imm`, inside a writable region of ZisK's, in machine mode: memory gets the
low `width` bytes of `x rs2`. -/
lemma interpret_execute_store (base size : ℕ) (mt : MemoryRegionType) (ex : Bool)
    (imm : BitVec 12) (rs1 rs2 : BitVec 5) (width : ℕ) (s : RvState)
    (hw : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (hp : s.regs .cur_privilege = .Machine)
    (hmprv : _get_Mstatus_MPRV (s.regs .mstatus) = 0#1)
    (hpmm : _get_Seccfg_PMM (s.regs .mseccfg) = 0#2)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (hm : matching_pma_region ziskRegions
      (.Physaddr (s.x rs1.toNat + sign_extend (m := 64) imm)) width =
        some (pmaRegion base size mt true ex))
    (hfit : (s.x rs1.toNat + sign_extend (m := 64) imm).toNat + width ≤ 2 ^ 64) :
    interpret fi pick (execute (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, width))))
        s =
      .ok (.Retire_Success ()) { s with mem := (writeBytes s.mem
        (s.x rs1.toNat + sign_extend (m := 64) imm).toNat width
        ((s.x rs2.toNat).setWidth (8 * width))) } := by
  show interpret fi pick
    (execute_Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, width))) s = _
  unfold execute_Make_instruction_S
  have ha : decide ((width : ℤ) ≤ (Functions.xlen_bytes : ℤ)) = true := by
    rw [show Functions.xlen_bytes = 8 from rfl, decide_eq_true_eq]; omega
  simp only [ha, Int.toNat_natCast]
  sailE_rfl
  sailE_step interpret_rX_bits _ _
  simp only [sailE_pure_bind]
  sailE_step interpret_vmem_write_store base size mt ex s rs1 _ width hw hp hmprv hpmm hreg hhtif
    hm hfit _
  -- the low bytes of `x rs2`
  have hv : BitVec.setWidth (8 * width) (Sail.BitVec.extractLsb (s.x rs2.toNat)
      ((width : ℤ) * 8 - 1).toNat 0) = (s.x rs2.toNat).setWidth (8 * width) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Sail.BitVec.extractLsb, BitVec.extractLsb_toNat,
      Nat.shiftRight_zero]
    rw [show ((width : ℤ) * 8 - 1).toNat - 0 + 1 = 8 * width by omega, Nat.mod_mod_of_dvd _ dvd_rfl]
  rw [hv]
  rfl


/-! ## Decoding Loads and Stores -/

/-- The model's form of each load: whether it is unsigned, and its width in bytes. -/
def LOp.sail : LOp → Bool × ℕ
  | .lb => (false, 1) | .lh => (false, 2) | .lw => (false, 4) | .ld => (false, 8)
  | .lbu => (true, 1) | .lhu => (true, 2) | .lwu => (true, 4)

/-- `funct3` of each load. -/
def LOp.funct3 : LOp → BitVec 3
  | .lb => 0 | .lh => 1 | .lw => 2 | .ld => 3 | .lbu => 4 | .lhu => 5 | .lwu => 6

/-- Every 2-bit field is a width. -/
lemma width_enc_backwards_matches_eq (x : BitVec 2) : width_enc_backwards_matches x = true := by
  revert x; decide

/-- Every bit is a boolean. -/
lemma bool_bit_backwards_matches_eq (x : BitVec 1) : bool_bit_backwards_matches x = true := by
  revert x; decide

set_option maxRecDepth 1000000 in
/-- The model's decoder on a load: `LOAD`, with the word's offset and registers, and the load's
sign and width. -/
lemma sail_decode_ltype (s : RvState) (w : BitVec 32) (op : LOp)
    (hop : w.extractLsb 6 0 = 0x03#7) (hf3 : w.extractLsb 14 12 = op.funct3) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_L (.LOAD (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7), op.sail.1, op.sail.2))) s := by
  -- the width and the sign, from `funct3`
  have h1 : w.extractLsb 13 12 = (w.extractLsb 14 12).extractLsb 1 0 := by bv_decide
  have h2 : w.extractLsb 14 14 = (w.extractLsb 14 12).extractLsb 2 2 := by bv_decide
  rw [hf3] at h1 h2
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ (.Make_instruction_L (.LOAD (w.extractLsb 31 20,
    .Regidx (w.extractLsb 19 15), .Regidx (w.extractLsb 11 7), op.sail.1, op.sail.2))) _ ?_ ?_ ?_
  · simp only [Sail.BitVec.extractLsb, encdec_reg_backwards_matches_eq,
      bool_bit_backwards_matches_eq, width_enc_backwards_matches_eq, hop]
    rfl
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    cases op <;> rfl
  · rfl

/-- `funct3` of each store. -/
def SOp.funct3 : SOp → BitVec 3
  | .sb => 0 | .sh => 1 | .sw => 2 | .sd => 3

set_option maxRecDepth 1000000 in
/-- The model's decoder on a store: `STORE`, with the word's offset, its registers and the store's
width. -/
lemma sail_decode_stype (s : RvState) (w : BitVec 32) (op : SOp)
    (hop : w.extractLsb 6 0 = 0x23#7) (hf3 : w.extractLsb 14 12 = op.funct3) :
    interpret fi pick (encdec_backwards w) s =
      .ok (.Make_instruction_S (.STORE (w.extractLsb 31 25 ++ w.extractLsb 11 7,
        .Regidx (w.extractLsb 24 20), .Regidx (w.extractLsb 19 15), op.width))) s := by
  -- the width, from `funct3`, whose bit 14 is 0
  have h1 : w.extractLsb 13 12 = (w.extractLsb 14 12).extractLsb 1 0 := by bv_decide
  have h2 : w.extractLsb 14 14 = (w.extractLsb 14 12).extractLsb 2 2 := by bv_decide
  rw [hf3] at h1 h2
  delta encdec_backwards
  sail_walk
  refine take_ite _ _ _ _ (.Make_instruction_S (.STORE (w.extractLsb 31 25 ++ w.extractLsb 11 7,
    .Regidx (w.extractLsb 24 20), .Regidx (w.extractLsb 19 15), op.width))) _ ?_ ?_ ?_
  · simp only [Sail.BitVec.extractLsb, encdec_reg_backwards_matches_eq,
      width_enc_backwards_matches_eq, hop, h2]
    cases op <;> rfl
  · body_prep
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    refine (interpret_bind_of_ok _ _ _ _ (interpret_encdec_reg _ _)).trans ?_
    cases op <;> rfl
  · rfl

/-- A word our decoder reads as a load has the opcode `LOAD` and the load's `funct3`. -/
lemma decode_eq_load {w : ℕ} {op : LOp} (h : decode w = some (.load op)) :
    opcode w = 3 ∧ funct3 w = op.funct3.toNat := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [LOp.funct3]

/-- A word our decoder reads as a store has the opcode `STORE` and the store's `funct3`. -/
lemma decode_eq_store {w : ℕ} {op : SOp} (h : decode w = some (.store op)) :
    opcode w = 35 ∧ funct3 w = op.funct3.toNat := by
  unfold decode at h
  split at h <;> repeat' (first | split at h | simp_all)
  all_goals subst_vars; simp_all [SOp.funct3]

/-- **The model's decoder on the loads.** A word our decoder reads as a load is one the model
decodes to it, on the word's offset and registers, and the load's sign and width. -/
theorem sail_decode_load (op : LOp) (w : BitVec 32) (h : decode w.toNat = some (.load op))
    (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_L (.LOAD (w.extractLsb 31 20, .Regidx (w.extractLsb 19 15),
        .Regidx (w.extractLsb 11 7), op.sail.1, op.sail.2))) s := by
  obtain ⟨h1, h2⟩ := decode_eq_load h
  exact sail_decode_ltype s w op (field_eq h1)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)

/-- **The model's decoder on the stores.** A word our decoder reads as a store is one the model
decodes to it, on the word's offset and registers, and the store's width. -/
theorem sail_decode_store (op : SOp) (w : BitVec 32) (h : decode w.toNat = some (.store op))
    (s : RvState) :
    interpret fi pick (ext_decode w) s =
      .ok (.Make_instruction_S (.STORE (w.extractLsb 31 25 ++ w.extractLsb 11 7,
        .Regidx (w.extractLsb 24 20), .Regidx (w.extractLsb 19 15), op.width))) s := by
  obtain ⟨h1, h2⟩ := decode_eq_store h
  exact sail_decode_stype s w op (field_eq h1)
    (by rw [field_eq (hi := 14) (lo := 12) h2]; simp)

/-- The model's offset of a load, as a signed integer, is our decoder's. -/
lemma sailImmI_toInt (w : BitVec 32) : (w.extractLsb 31 20).toInt = immI w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, extractLsb_toNat]
  simp only [Nat.reduceSub, Nat.reduceAdd]
  unfold immI sext
  have := bits_lt w.toNat 20 12
  split_ifs <;> push_cast <;> omega

/-- The model's offset of a store, as a signed integer, is our decoder's. -/
lemma sailImmS_toInt (w : BitVec 32) :
    (w.extractLsb 31 25 ++ w.extractLsb 11 7).toInt = immS w.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, append_toNat, extractLsb_toNat, extractLsb_toNat]
  simp only [Nat.reduceSub, Nat.reduceAdd]
  unfold immS sext
  have := bits_lt w.toNat 25 7
  have := bits_lt w.toNat 7 5
  split_ifs <;> push_cast <;> omega

end Zisk.RiscV
