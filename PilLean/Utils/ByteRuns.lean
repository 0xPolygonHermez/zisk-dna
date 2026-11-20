import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PilLean.Utils.Bytes

/-!
# Runs of bytes

An operation checked byte by byte, from the low byte up, each byte passing a carry to the next:
what the run computes on the numbers the bytes stand for, whatever their number. Each lemma is an
induction on the number of bytes; the highest byte, which a table may treat differently, has its
own lemmas (`…_top`), on the lower bytes' number `x < 256ᵐ`.
-/

namespace PilLean.Utils

/-- The number the `n` low bytes `x 0, …, x (n-1)` stand for, little-endian. -/
def bytesN (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bytesN x n + 256 ^ n * x n

/-- The number of `n` bytes is below `256ⁿ`. -/
theorem bytesN_lt {x : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, x k < 256) → bytesN x n < 256 ^ n
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    have ih := bytesN_lt (n := n) fun k hk => h k (by omega)
    have := Nat.mul_le_mul_left (256 ^ n) (show x n ≤ 255 by have := h n (by omega); omega)
    rw [bytesN, pow_succ]
    omega

/-- The carry into byte `k` of a run started at `c0`: `c0` into the lowest byte, the carry out of
byte `k - 1` into the others. -/
def cinAt (carry : ℕ → ℕ) (c0 k : ℕ) : ℕ := if k = 0 then c0 else carry (k - 1)

/-- The carry into the lowest byte is `c0`. -/
@[simp] theorem cinAt_zero (carry : ℕ → ℕ) (c0 : ℕ) : cinAt carry c0 0 = c0 := rfl

/-- The carry into byte `k + 1` is the carry out of byte `k`. -/
@[simp] theorem cinAt_succ (carry : ℕ → ℕ) (c0 k : ℕ) : cinAt carry c0 (k + 1) = carry k := rfl

/-! ## Comparisons -/

/-- The less-than chain, from carry `c0 ≤ 1`, compares the numbers: it is `1` when the first is
less than the second, or equal to it and `c0 = 1`. -/
theorem lt_run {a b carry : ℕ → ℕ} {c0 : ℕ} (hc0 : c0 ≤ 1) : ∀ {n : ℕ},
    (∀ k < n, a k < 256 ∧ b k < 256 ∧ carry k = ltStep (a k) (b k) (cinAt carry c0 k)) →
    cinAt carry c0 n = if 2 * bytesN a n < 2 * bytesN b n + c0 then 1 else 0
  | 0, _ => by
    simp only [bytesN, cinAt_zero, Nat.mul_zero, Nat.zero_add]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc0 with rfl | rfl <;> simp
  | n + 1, h => by
    have ih := lt_run hc0 (n := n) fun k hk => h k (by omega)
    obtain ⟨ha, hb, hk⟩ := h n (by omega)
    have hA := bytesN_lt (x := a) (n := n) fun k hk => (h k (by omega)).1
    have hB := bytesN_lt (x := b) (n := n) fun k hk => (h k (by omega)).2.1
    rw [cinAt_succ, hk, ih, ltStep_lex (M := 2 * 256 ^ n) (by omega) (by omega)]
    simp only [bytesN]
    congr 1
    exact propext (by constructor <;> intro <;> linarith)

/-- The not-equal chain, from carry 0, says whether the numbers differ. -/
theorem ne_run {a b carry : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ k < n, a k < 256 ∧ b k < 256 ∧ carry k = neStep (a k) (b k) (cinAt carry 0 k)) →
    cinAt carry 0 n = if bytesN a n = bytesN b n then 0 else 1
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    have ih := ne_run (n := n) fun k hk => h k (by omega)
    obtain ⟨ha, hb, hk⟩ := h n (by omega)
    have hA := bytesN_lt (x := a) (n := n) fun k hk => (h k (by omega)).1
    have hB := bytesN_lt (x := b) (n := n) fun k hk => (h k (by omega)).2.1
    rw [cinAt_succ, hk, ih, neStep_lex (M := 256 ^ n) hA hB]
    simp only [bytesN]
    congr 1
    exact propext (by constructor <;> intro <;> linarith)

/-- The chain of `|a| < b` for a negative `a`, from carry 2, compares `-a`, modulo `256ⁿ`, with
`b`, and says whether `a` is zero (`npState`). -/
theorem np_run {a b carry : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ k < n, a k < 256 ∧ b k < 256 ∧ carry k = npStep (a k) (b k) (cinAt carry 2 k)) →
    cinAt carry 2 n = npState (256 ^ n) (bytesN a n) (bytesN b n)
  | 0, _ => by simp [bytesN, npState]
  | n + 1, h => by
    have ih := np_run (n := n) fun k hk => h k (by omega)
    obtain ⟨ha, hb, hk⟩ := h n (by omega)
    have hA := bytesN_lt (x := a) (n := n) fun k hk => (h k (by omega)).1
    have hB := bytesN_lt (x := b) (n := n) fun k hk => (h k (by omega)).2.1
    rw [cinAt_succ, hk, ih, npStep_lex (M := 256 ^ n) (by omega) (by omega) hA hB]
    simp only [bytesN, pow_succ]
    congr 1 <;> ring

/-! ## Additions and subtractions -/

/-- The byte of `a << s` that stays in place, plus `256` times the bits that go up to the next
byte, is `a << s`. -/
theorem shift_split {a s : ℕ} (hs : s ≤ 8) : a * 2 ^ s % 256 + 256 * (a / 2 ^ (8 - s)) = a * 2 ^ s := by
  have e : a * 2 ^ s / 256 = a / 2 ^ (8 - s) := by
    rw [show (256 : ℕ) = 2 ^ s * 2 ^ (8 - s) by rw [← pow_add, Nat.add_sub_cancel' hs]; rfl,
      Nat.mul_comm a, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s)]
  rw [← e, Nat.mod_add_div]

/-- The chain of `b + (a << s)`, from carry 0: each byte adds the byte of `a << s` that stays in
place, `b` and the carry in, and carries out the overflow and the bits of `a` shifted up. The
result bytes and the last carry make up `a · 2ˢ + b`. -/
theorem shadd_run {a b c carry : ℕ → ℕ} {s : ℕ} (hs : s ≤ 8) : ∀ {n : ℕ},
    (∀ k < n, a k < 256 ∧
      c k = (a k * 2 ^ s % 256 + b k + cinAt carry 0 k) % 256 ∧
      carry k = (a k * 2 ^ s % 256 + b k + cinAt carry 0 k) / 256 + a k / 2 ^ (8 - s)) →
    bytesN c n + 256 ^ n * cinAt carry 0 n = bytesN a n * 2 ^ s + bytesN b n
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    have ih := shadd_run hs (n := n) fun k hk => h k (by omega)
    obtain ⟨-, hc, hk⟩ := h n (by omega)
    -- the byte: its result plus `256` times its carry out is `(a << s) + b + cin`
    have key : c n + 256 * carry n = a n * 2 ^ s + b n + cinAt carry 0 n := by
      have := shift_split (a := a n) hs
      rw [hc, hk]
      omega
    rw [cinAt_succ]
    simp only [bytesN, pow_succ]
    zify at ih key ⊢
    linear_combination ih + (256 : ℤ) ^ n * key

/-- The highest byte of `b + (a << s)` drops its carry: the result bytes are `a · 2ˢ + b`, modulo
`256ᵐ⁺¹`. -/
theorem shadd_top {a b c : ℕ → ℕ} {s m cin : ℕ} (hs : s ≤ 8)
    (hlow : bytesN c m + 256 ^ m * cin = bytesN a m * 2 ^ s + bytesN b m)
    (hcl : bytesN c m < 256 ^ m) (hc : c m = (a m * 2 ^ s % 256 + b m + cin) % 256) :
    bytesN c (m + 1) = (bytesN a (m + 1) * 2 ^ s + bytesN b (m + 1)) % 256 ^ (m + 1) := by
  -- the byte: its result plus `256` times what it would carry out is `(a << s) + b + cin`
  obtain ⟨q, hq⟩ : ∃ q, q = (a m * 2 ^ s % 256 + b m + cin) / 256 + a m / 2 ^ (8 - s) := ⟨_, rfl⟩
  have key : c m + 256 * q = a m * 2 ^ s + b m + cin := by
    have := shift_split (a := a m) hs
    rw [hc, hq]
    omega
  -- the full sum is the result bytes plus a multiple of `256ᵐ⁺¹`
  have e : bytesN a (m + 1) * 2 ^ s + bytesN b (m + 1) = bytesN c (m + 1) + 256 ^ (m + 1) * q := by
    simp only [bytesN, pow_succ]
    zify at hlow key ⊢
    linear_combination -hlow - (256 : ℤ) ^ m * key
  have hcm : c m < 256 := by rw [hc]; exact Nat.mod_lt _ (by norm_num)
  have hlt : bytesN c (m + 1) < 256 ^ (m + 1) := by
    have := Nat.mul_le_mul_left (256 ^ m) (show c m ≤ 255 by omega)
    simp only [bytesN, pow_succ]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- The borrow of one byte of a subtraction: whether `a - cin - b` goes below zero. -/
def borrow (a b cin : ℕ) : ℕ := if a < b + cin then 1 else 0

/-- The subtraction chain, from borrow 0: each byte is `a - cin - b`, plus `256` if it borrows.
The result bytes, less the last borrow, make up `a - b`. -/
theorem sub_run {a b c carry : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ k < n, a k < 256 ∧ b k < 256 ∧
      c k = 256 * borrow (a k) (b k) (cinAt carry 0 k) + a k - (cinAt carry 0 k + b k) ∧
      carry k = borrow (a k) (b k) (cinAt carry 0 k)) →
    cinAt carry 0 n ≤ 1 ∧
      (bytesN c n : ℤ) - 256 ^ n * cinAt carry 0 n = bytesN a n - bytesN b n
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    obtain ⟨hcin, ih⟩ := sub_run (n := n) fun k hk => h k (by omega)
    obtain ⟨ha, hb, hc, hk⟩ := h n (by omega)
    -- the byte: its result less `256` times its borrow is `a - cin - b`
    have key : (c n : ℤ) - 256 * carry n = a n - cinAt carry 0 n - b n := by
      rw [hc, hk]
      unfold borrow
      split_ifs with hlt
      · rw [Nat.cast_sub (by omega : cinAt carry 0 n + b n ≤ 256 * 1 + a n)]; push_cast; ring
      · rw [Nat.cast_sub (by omega : cinAt carry 0 n + b n ≤ 256 * 0 + a n)]; push_cast; ring
    refine ⟨by rw [cinAt_succ, hk]; unfold borrow; split_ifs <;> omega, ?_⟩
    rw [cinAt_succ]
    simp only [bytesN, pow_succ]
    push_cast
    linear_combination ih + (256 : ℤ) ^ n * key

/-- The highest byte of a subtraction drops its borrow: the result bytes are `a - b`, modulo
`256ᵐ⁺¹`. -/
theorem sub_top {a b c : ℕ → ℕ} {m cin : ℕ} (hcin : cin ≤ 1)
    (hlow : (bytesN c m : ℤ) - 256 ^ m * cin = bytesN a m - bytesN b m)
    (hcl : bytesN c m < 256 ^ m) (ha : a m < 256) (hb : b m < 256)
    (hbl : bytesN b (m + 1) < 256 ^ (m + 1))
    (hc : c m = 256 * borrow (a m) (b m) cin + a m - (cin + b m)) :
    bytesN c (m + 1) = (bytesN a (m + 1) + 256 ^ (m + 1) - bytesN b (m + 1)) % 256 ^ (m + 1) := by
  have hcm : c m < 256 := by rw [hc]; unfold borrow; split_ifs <;> omega
  have hlt : bytesN c (m + 1) < 256 ^ (m + 1) := by
    have := Nat.mul_le_mul_left (256 ^ m) (show c m ≤ 255 by omega)
    simp only [bytesN, pow_succ]; omega
  -- the byte: its result less `256` times its borrow is `a - cin - b`
  have hbw : borrow (a m) (b m) cin ≤ 1 := by unfold borrow; split_ifs <;> omega
  have key : c m + (cin + b m) = a m + 256 * borrow (a m) (b m) cin := by
    rw [hc]; unfold borrow; split_ifs <;> omega
  -- the full difference, plus `256ᵐ⁺¹`, is the result bytes plus `256ᵐ⁺¹` if nothing borrows
  have hA : bytesN b (m + 1) ≤ bytesN a (m + 1) + 256 ^ (m + 1) := by omega
  have e : ((bytesN a (m + 1) + 256 ^ (m + 1) - bytesN b (m + 1) : ℕ) : ℤ) =
      bytesN c (m + 1) + 256 ^ (m + 1) * (1 - (borrow (a m) (b m) cin : ℤ)) := by
    rw [Nat.cast_sub hA]
    simp only [bytesN, pow_succ]
    push_cast
    zify at key
    linear_combination -hlow - (256 : ℤ) ^ m * key
  have e' : bytesN a (m + 1) + 256 ^ (m + 1) - bytesN b (m + 1) =
      bytesN c (m + 1) + 256 ^ (m + 1) * (1 - borrow (a m) (b m) cin) := by
    have : ((1 - borrow (a m) (b m) cin : ℕ) : ℤ) = 1 - (borrow (a m) (b m) cin : ℤ) := by
      rw [Nat.cast_sub hbw]; rfl
    exact_mod_cast (show ((bytesN a (m + 1) + 256 ^ (m + 1) - bytesN b (m + 1) : ℕ) : ℤ) =
      ((bytesN c (m + 1) + 256 ^ (m + 1) * (1 - borrow (a m) (b m) cin) : ℕ) : ℤ) by
        push_cast [this]; exact e)
  rw [e', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Bytewise operations -/

/-- An operation that splits at every byte, when the low parts are below `256ⁿ`, acts byte by
byte. -/
theorem bitwise_run (F : ℕ → ℕ → ℕ) (hF0 : F 0 0 = 0)
    (hsplit : ∀ n x x' y y', x < 256 ^ n → x' < 256 ^ n →
      F (x + 256 ^ n * y) (x' + 256 ^ n * y') = F x x' + 256 ^ n * F y y')
    {a b c : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, a k < 256 ∧ b k < 256 ∧ c k = F (a k) (b k)) →
    bytesN c n = F (bytesN a n) (bytesN b n)
  | 0, _ => by simp [bytesN, hF0]
  | n + 1, h => by
    have ih := bitwise_run F hF0 hsplit (n := n) fun k hk => h k (by omega)
    obtain ⟨-, -, hc⟩ := h n (by omega)
    have hA := bytesN_lt (x := a) (n := n) fun k hk => (h k (by omega)).1
    have hB := bytesN_lt (x := b) (n := n) fun k hk => (h k (by omega)).2.1
    simp only [bytesN]
    rw [hsplit n _ _ _ _ hA hB, ih, hc]

/-- `256ⁿ` is a power of two. -/
theorem pow256 (n : ℕ) : (256 : ℕ) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Xor splits at every byte. -/
theorem xor_split256 (n x x' y y' : ℕ) (hx : x < 256 ^ n) (hx' : x' < 256 ^ n) :
    (x + 256 ^ n * y) ^^^ (x' + 256 ^ n * y') = (x ^^^ x') + 256 ^ n * (y ^^^ y') := by
  rw [pow256] at *; exact xor_split hx hx'

/-- And splits at every byte. -/
theorem and_split256 (n x x' y y' : ℕ) (hx : x < 256 ^ n) (hx' : x' < 256 ^ n) :
    (x + 256 ^ n * y) &&& (x' + 256 ^ n * y') = (x &&& x') + 256 ^ n * (y &&& y') := by
  rw [pow256] at *; exact and_split hx hx'

/-- Or of two numbers split at bit `k`: the low and high parts are ored separately. -/
theorem or_split {k a b a' b' : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k * a') ||| (b + 2 ^ k * b') = (a ||| b) + 2 ^ k * (a' ||| b') := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have mod (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) % 2 ^ k = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have div (x y : ℕ) (hx : x < 2 ^ k) : (x + 2 ^ k * y) / 2 ^ k = y := by
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hx, zero_add]
  conv_lhs => rw [← Nat.mod_add_div ((a + 2 ^ k * a') ||| (b + 2 ^ k * b')) (2 ^ k)]
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, mod a a' ha, mod b b' hb, div a a' ha, div b b' hb]

/-- Or splits at every byte. -/
theorem or_split256 (n x x' y y' : ℕ) (hx : x < 256 ^ n) (hx' : x' < 256 ^ n) :
    (x + 256 ^ n * y) ||| (x' + 256 ^ n * y') = (x ||| x') + 256 ^ n * (y ||| y') := by
  rw [pow256] at *; exact or_split hx hx'

/-- Bytes that are all `255` stand for `256ⁿ - 1`. -/
theorem bytesN_ones : ∀ n : ℕ, bytesN (fun _ => 255) n = 256 ^ n - 1
  | 0 => by simp [bytesN]
  | n + 1 => by
    rw [bytesN, bytesN_ones n, pow_succ]
    have : 0 < 256 ^ n := by positivity
    omega

/-- Every byte complemented, `b ^^^ 255`, stands for the number complemented on `n` bytes. -/
theorem bytesN_not {b : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, b k < 256) :
    bytesN (fun k => b k ^^^ 255) n = bytesN b n ^^^ (256 ^ n - 1) := by
  rw [← bytesN_ones n]
  exact bitwise_run (· ^^^ ·) (by simp) xor_split256 fun k hk => ⟨h k hk, by norm_num, rfl⟩

/-- The bytes pick one of two numbers, both of them the same one. -/
theorem select_run {a b c : ℕ → ℕ} {r : ℕ} : ∀ {n : ℕ},
    (∀ k < n, c k = if r = 1 then a k else b k) →
    bytesN c n = if r = 1 then bytesN a n else bytesN b n
  | 0, _ => by simp [bytesN]
  | n + 1, h => by
    have ih := select_run (n := n) fun k hk => h k (by omega)
    simp only [bytesN, ih, h n (by omega)]
    split_ifs <;> rfl

/-- Byte `k < n` of the number of `n` bytes is `x k`. -/
theorem bytesN_digit {x : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, x k < 256) → ∀ k < n,
    bytesN x n / 256 ^ k % 256 = x k
  | 0, _, _, hk => absurd hk (by omega)
  | n + 1, h, k, hk => by
    have hlow := bytesN_lt (x := x) (n := n) fun j hj => h j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · -- a lower byte: the highest one is a multiple of `256ᵏ⁺¹`
      have e : 256 ^ n * x n = 256 ^ k * (256 * (256 ^ (n - k - 1) * x n)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
        congr 2; omega
      rw [bytesN, e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
        bytesN_digit (fun j hj => h j (by omega)) k hk]
    · rw [bytesN, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
        Nat.mod_eq_of_lt (h k (by omega))]

/-! ## The highest byte -/

/-- The highest less-than step compares the numbers, on lower parts below `256ᵐ`. -/
theorem lt_top {a b x y m : ℕ} (hx : x < 256 ^ m) (hy : y < 256 ^ m) :
    ltStep a b (if x < y then 1 else 0) =
      if x + 256 ^ m * a < y + 256 ^ m * b then 1 else 0 := by
  rw [ltStep_lex hx hy, mul_comm a, mul_comm b, add_comm (256 ^ m * a), add_comm (256 ^ m * b)]

/-- The highest equality step: the not-equal chain turned around. -/
theorem eq_top {a b x y m : ℕ} (hx : x < 256 ^ m) (hy : y < 256 ^ m) :
    1 - neStep a b (if x = y then 0 else 1) =
      if x + 256 ^ m * a = y + 256 ^ m * b then 1 else 0 := by
  rw [neStep_lex hx hy, mul_comm a, mul_comm b, add_comm (256 ^ m * a), add_comm (256 ^ m * b)]
  split_ifs <;> rfl

/-- The highest signed less-than step compares the numbers as signed integers: if the signs
differ, the negative one is the smaller. -/
theorem ltSigned_top {a b x y m : ℕ} (ha : a < 256) (hb : b < 256) (hx : x < 256 ^ m)
    (hy : y < 256 ^ m) :
    ltSignedStep a b (if x < y then 1 else 0) =
      if toSignedW (8 * (m + 1)) (x + 256 ^ m * a) < toSignedW (8 * (m + 1)) (y + 256 ^ m * b)
      then 1 else 0 := by
  have hxa := Nat.mul_le_mul_left (256 ^ m) (show a ≤ 255 by omega)
  have hyb := Nat.mul_le_mul_left (256 ^ m) (show b ≤ 255 by omega)
  -- the sign of the number is that of its highest byte
  have sa1 : 128 ≤ a → 128 * 256 ^ m ≤ x + 256 ^ m * a := fun h => by
    have := Nat.mul_le_mul_left (256 ^ m) h; omega
  have sa2 : a < 128 → x + 256 ^ m * a < 128 * 256 ^ m := fun h => by
    have := Nat.mul_le_mul_left (256 ^ m) (show a ≤ 127 by omega); omega
  have sb1 : 128 ≤ b → 128 * 256 ^ m ≤ y + 256 ^ m * b := fun h => by
    have := Nat.mul_le_mul_left (256 ^ m) h; omega
  have sb2 : b < 128 → y + 256 ^ m * b < 128 * 256 ^ m := fun h => by
    have := Nat.mul_le_mul_left (256 ^ m) (show b ≤ 127 by omega); omega
  -- a number of `m + 1` bytes, as a signed integer
  have tw (v : ℕ) : toSignedW (8 * (m + 1)) v =
      if v < 128 * 256 ^ m then (v : ℤ) else v - ((256 * 256 ^ m : ℕ) : ℤ) := by
    unfold toSignedW
    rw [show 8 * (m + 1) - 1 = 7 + 8 * m by omega, pow_add, pow_mul,
      show (2 : ℤ) ^ (8 * (m + 1)) = ((256 * 256 ^ m : ℕ) : ℤ) by
        push_cast; rw [pow_mul]; norm_num [pow_succ]; ring]
    norm_num
  rw [tw, tw]
  unfold ltSignedStep signBit
  rw [lt_top hx hy]
  have hX : x + 256 ^ m * a < 256 * 256 ^ m := by omega
  have hY : y + 256 ^ m * b < 256 * 256 ^ m := by omega
  generalize x + 256 ^ m * a = X at *
  generalize y + 256 ^ m * b = Y at *
  split_ifs <;> omega

/-- The highest unsigned less-or-equal step: the greater-than chain turned around. -/
theorem le_top {a b x y m : ℕ} (hx : x < 256 ^ m) (hy : y < 256 ^ m) :
    1 - ltStep b a (if y < x then 1 else 0) =
      if x + 256 ^ m * a ≤ y + 256 ^ m * b then 1 else 0 := by
  rw [lt_top hy hx]
  split_ifs <;> omega

/-- The highest signed less-or-equal step: if the signs differ, the sign of the first; otherwise
the greater-than chain turned around. -/
theorem leSigned_top {a b x y m : ℕ} (ha : a < 256) (hb : b < 256) (hx : x < 256 ^ m)
    (hy : y < 256 ^ m) :
    (if signBit a ≠ signBit b then signBit a else 1 - ltStep b a (if y < x then 1 else 0)) =
      if toSignedW (8 * (m + 1)) (x + 256 ^ m * a) ≤ toSignedW (8 * (m + 1)) (y + 256 ^ m * b)
      then 1 else 0 := by
  have h := ltSigned_top hb ha hy hx
  unfold ltSignedStep at h
  have e : (if signBit a ≠ signBit b then signBit a else 1 - ltStep b a (if y < x then 1 else 0)) =
      1 - (if signBit b ≠ signBit a then signBit b else ltStep b a (if y < x then 1 else 0)) := by
    unfold signBit; split_ifs <;> omega
  rw [e, h]
  split_ifs <;> omega

/-- The sign bit of the highest byte is that of the number. -/
theorem signBit_top {a x m : ℕ} (hx : x < 256 ^ m) (ha : a < 256) :
    signBit a = if x + 256 ^ m * a < 128 * 256 ^ m then 0 else 1 := by
  unfold signBit
  by_cases h : a < 2 ^ 7
  · have := Nat.mul_le_mul_left (256 ^ m) (show a ≤ 127 by omega)
    have h' : x + 256 ^ m * a < 128 * 256 ^ m := by omega
    simp only [h, h', ite_true]
  · have := Nat.mul_le_mul_left (256 ^ m) (show 128 ≤ a by omega)
    have h' : ¬ x + 256 ^ m * a < 128 * 256 ^ m := by omega
    simp only [h, h', ite_false]

/-- The number of `n` bytes, as a sum. -/
theorem bytesN_eq_sum (x : ℕ → ℕ) : ∀ n : ℕ, bytesN x n = ∑ k ∈ Finset.range n, x k * 256 ^ k
  | 0 => by simp [bytesN]
  | n + 1 => by rw [bytesN, bytesN_eq_sum x n, Finset.sum_range_succ, mul_comm (256 ^ n)]

/-- The bytes of the number of `n` bytes, below `256ⁿ`, are its bytes. -/
theorem bytesN_bytes (x : ℕ) : ∀ n : ℕ, bytesN (fun k => x / 256 ^ k % 256) n = x % 256 ^ n
  | 0 => by simp [bytesN, Nat.mod_one]
  | n + 1 => by
    rw [bytesN, bytesN_bytes x n, pow_succ, Nat.mod_mul, mul_comm (256 ^ n)]

/-! ## Windows of bytes -/

/-- A number of bytes reads its bytes only. -/
theorem bytesN_congr {x y : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, x k = y k) → bytesN x n = bytesN y n
  | 0, _ => rfl
  | n + 1, h => by
    rw [bytesN, bytesN, bytesN_congr fun k hk => h k (by omega), h n (by omega)]

/-- A number of zero bytes is 0. -/
theorem bytesN_zeros {x : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, x k = 0) → bytesN x n = 0
  | 0, _ => rfl
  | n + 1, h => by rw [bytesN, bytesN_zeros fun k hk => h k (by omega), h n (by omega)]; rfl

/-- `m + n` bytes: the first `m`, then the next `n` above them. -/
theorem bytesN_split (x : ℕ → ℕ) (m : ℕ) : ∀ n : ℕ,
    bytesN x (m + n) = bytesN x m + 256 ^ m * bytesN (fun k => x (m + k)) n
  | 0 => by simp [bytesN]
  | n + 1 => by
    rw [← Nat.add_assoc, bytesN, bytesN_split x m n, bytesN, pow_add]
    ring

/-- **A window of bytes.** The bytes `o .. o + w - 1` of a number of `n ≥ o + w` bytes, read with
a division and a remainder. -/
theorem bytesN_window {x : ℕ → ℕ} {n o w : ℕ} (hx : ∀ k < n, x k < 256) (h : o + w ≤ n) :
    bytesN x n / 256 ^ o % 256 ^ w = bytesN (fun k => x (o + k)) w := by
  have hlow := bytesN_lt (x := x) (n := o) fun k hk => hx k (by omega)
  have hmid := bytesN_lt (x := fun k => x (o + k)) (n := w) fun k hk => hx _ (by omega)
  rw [show n = o + (w + (n - o - w)) by omega, bytesN_split x o, bytesN_split _ w,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]

/-- **A window of bytes, replaced.** Changing the bytes `o .. o + w - 1` of a number of `n ≥ o + w`
bytes to those of `v` takes its window out and puts `v` in. -/
theorem bytesN_replace {x y : ℕ → ℕ} {n o w : ℕ} (hx : ∀ k < n, x k < 256) (h : o + w ≤ n)
    (hout : ∀ k < n, (k < o ∨ o + w ≤ k) → y k = x k) :
    bytesN y n + bytesN x n / 256 ^ o % 256 ^ w * 256 ^ o =
      bytesN x n + bytesN (fun k => y (o + k)) w * 256 ^ o := by
  rw [bytesN_window hx h]
  rw [show n = o + (w + (n - o - w)) by omega, bytesN_split y o, bytesN_split x o,
    bytesN_split (fun k => y (o + k)) w, bytesN_split (fun k => x (o + k)) w,
    bytesN_congr (n := o) (fun k hk => hout k (by omega) (.inl hk)),
    bytesN_congr (n := n - o - w) (x := fun k => y (o + (w + k))) (y := fun k => x (o + (w + k)))
      (fun k hk => hout _ (by omega) (.inr (by omega)))]
  ring

end PilLean.Utils
