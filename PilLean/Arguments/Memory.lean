import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Pairwise

/-!
# Offline memory checking

The offline memory check, on its own. A machine makes reads and writes; a memory AIR holds them
as a log sorted by address, then by step, and checks each read against the access just before it
in the log. If the log holds exactly the machine's accesses (`A.Perm R`, which counting on a
balanced bus gives), every read the machine makes returns the value of the last access before it
at its address, or the initial value if there is none (`reads_of_log`).

A memory AIR checks its log one access at a time, each against the one before it, possibly in an
earlier segment: `LogFrom v0 x l` says the log `l` follows on from the access `x`, or from the
start if `x = none`. Logs that follow on from each other join into one (`logFrom_append`), and a
log from the start is what `reads_of_log` asks for (`reads_of_logFrom`).

By steps: every read returns the value of the last write before it at its address
(`reads_lastWrite`), since a log holds at most one access per address and step (`LogFrom.unique`).

A machine that runs row by row, each row's reads before its writes, then reads what its memory
holds: by induction on the steps, each read returns the last write before it, which the machine
put in its memory (`loads_of_log`).
-/

namespace PilLean

/-! ## Accesses and logs -/

/-- A memory access: a write, or a read, of `value` at `addr`, at time `step`. -/
structure MemAccess (V : Type) where
  /-- Whether the access is a write (`true`) or a read (`false`). -/
  write : Bool
  /-- The address accessed. -/
  addr : ℕ
  /-- The time of the access. -/
  step : ℕ
  /-- The value written, or the value the read returns. -/
  value : V

namespace MemAccess

variable {V : Type}

/-- `x` comes before `y` in the log: at a lower address, or at the same address and an earlier
step. -/
def Before (x y : MemAccess V) : Prop :=
  x.addr < y.addr ∨ (x.addr = y.addr ∧ x.step < y.step)

/-- No access comes before itself. -/
lemma Before.irrefl (x : MemAccess V) : ¬ x.Before x := by
  unfold Before; omega

/-- If `x` comes before `y`, then `y` does not come before `x`. -/
lemma Before.asymm {x y : MemAccess V} (h : x.Before y) : ¬ y.Before x := by
  unfold Before at *; omega

/-- The order of the log is transitive. -/
lemma Before.trans {x y z : MemAccess V} (h : x.Before y) (h' : y.Before z) : x.Before z := by
  unfold Before at *; omega

/-- `y` may come right after `x` in a log from initial value `v0`, or first if `x = none`: it
comes after `x` in the order of the log, and if it is a read, it returns the value of `x` at the
same address, and `v0` at a new one. -/
def Follows (v0 : V) : Option (MemAccess V) → MemAccess V → Prop
  | none, y => y.write = false → y.value = v0
  | some x, y => x.Before y ∧
      (y.write = false → (y.addr = x.addr → y.value = x.value) ∧ (y.addr ≠ x.addr → y.value = v0))

end MemAccess

variable {V : Type}

open MemAccess in
/-- The log `l` follows on from the access `x`, or from the start if `x = none`: each access may
come right after the one before it, the first right after `x`. -/
def LogFrom (v0 : V) : Option (MemAccess V) → List (MemAccess V) → Prop
  | _, [] => True
  | x, y :: l => Follows v0 x y ∧ LogFrom v0 (some y) l

/-- Two logs, the second following on from the end of the first, are one log. -/
theorem logFrom_append (v0 : V) (x : Option (MemAccess V)) (l₁ l₂ : List (MemAccess V)) :
    LogFrom v0 x (l₁ ++ l₂) ↔ LogFrom v0 x l₁ ∧ LogFrom v0 (l₁.getLast?.or x) l₂ := by
  induction l₁ generalizing x with
  | nil => simp [LogFrom]
  | cons y l ih =>
    simp only [List.cons_append, LogFrom, ih, and_assoc]
    cases l with
    | nil => simp
    | cons z l => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil z l)]

/-- In a log that follows on from `x`, every access comes after `x`. -/
lemma LogFrom.before {v0 : V} {x : MemAccess V} {l : List (MemAccess V)}
    (h : LogFrom v0 (some x) l) : ∀ z ∈ l, x.Before z := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h.1.1
    · exact h.1.1.trans (ih h.2 z hz)

/-- A log is sorted. -/
lemma LogFrom.pairwise {v0 : V} {x : Option (MemAccess V)} {l : List (MemAccess V)}
    (h : LogFrom v0 x l) : l.Pairwise MemAccess.Before := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih => exact List.pairwise_cons.2 ⟨h.2.before, ih h.2⟩

/-- In a log, every access but the first may come right after the one before it. -/
lemma LogFrom.next {v0 : V} {x : Option (MemAccess V)} {l : List (MemAccess V)}
    (h : LogFrom v0 x l) : ∀ i (hi : i + 1 < l.length), MemAccess.Follows v0 (some l[i]) l[i + 1] := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    intro i hi
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons z l => exact h.2.1
    | succ i => exact ih h.2 i (by simpa using hi)

/-! ## What a read returns -/

/-- In a sorted log, an access before another sits at a lower position. -/
lemma index_lt_of_before {R : List (MemAccess V)} (hsorted : R.Pairwise MemAccess.Before)
    {i j : ℕ} (hi : i < R.length) (hj : j < R.length) (h : R[j].Before R[i]) : j < i := by
  by_contra hji
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hji) with hlt | heq
  · exact MemAccess.Before.asymm (List.pairwise_iff_getElem.1 hsorted i j hi hj hlt) h
  · subst heq; exact MemAccess.Before.irrefl _ h

/-- **The offline memory check.** Let `R` be a log sorted by address, then by step, whose first
access, and every access at a new address, reads `v0` if it is a read, and where every other read
returns the value of the access just before it. If `R` holds exactly the accesses `A` of a machine,
then every read `y` of the machine returns the value of the access `x` just before it at its
address, with no access to that address in between; or, if there is no access to that address
before it, the initial value `v0`. -/
theorem reads_of_log
    -- `v0` is the initial value for reads
    (v0 : V)
    -- `A` is the list of accesses of the machine, `R` is the sorted log
    {A R : List (MemAccess V)}
    -- `A` is a permutation of `R`
    (hperm : A.Perm R)
    -- `R` is sorted by the `Before` relation
    (hsorted : R.Pairwise MemAccess.Before)
    -- the first access at a new address reads `v0` if it is a read
    (hhead : ∀ h : 0 < R.length, R[0].write = false → R[0].value = v0)
    -- every subsequent read at the same address returns the value of
    -- the previous access, or `v0` if the address is new
    (hnext : ∀ i (h : i + 1 < R.length), R[i + 1].write = false →
      (R[i + 1].addr = R[i].addr → R[i + 1].value = R[i].value) ∧
        (R[i + 1].addr ≠ R[i].addr → R[i + 1].value = v0))
    -- For any read `y` in `A`
    {y : MemAccess V} (hy : y ∈ A) (hr : y.write = false) :
    -- Then either there is a previous access to the same address
    (∃ x ∈ A, x.addr = y.addr ∧ x.step < y.step ∧ x.value = y.value ∧
        ∀ z ∈ A, z.addr = y.addr → x.step < z.step → y.step ≤ z.step) ∨
    -- Or it is the first read at that address
      (y.value = v0 ∧ ∀ z ∈ A, z.addr = y.addr → y.step ≤ z.step) := by
  have memR : ∀ z, z ∈ A ↔ z ∈ R := fun z => hperm.mem_iff
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((memR _).1 hy)
  -- an access to the same address, before `R[i]`, is at a lower position
  have before (z : MemAccess V) (hz : z ∈ A) (ha : z.addr = R[i].addr) (hs : z.step < R[i].step) :
      ∃ j, ∃ hj : j < R.length, j < i ∧ R[j] = z := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((memR _).1 hz)
    exact ⟨j, hj, index_lt_of_before hsorted hi hj (.inr ⟨ha, hs⟩), rfl⟩
  cases i with
  | zero =>
    -- the first access: a read of `v0`, with nothing before it
    refine .inr ⟨hhead hi hr, fun z hz ha => ?_⟩
    by_contra hs
    obtain ⟨j, -, hj, -⟩ := before z hz ha (by omega)
    omega
  | succ k =>
    have hk : k < R.length := by omega
    have hxy : R[k].Before R[k + 1] := List.pairwise_iff_getElem.1 hsorted k (k + 1) hk hi (by omega)
    obtain ⟨hsame, hnew⟩ := hnext k hi hr
    by_cases ha : R[k + 1].addr = R[k].addr
    · -- the access before it is at the same address: it returns its value
      have hs : R[k].step < R[k + 1].step := by unfold MemAccess.Before at hxy; omega
      refine .inl ⟨R[k], (memR _).2 (List.getElem_mem hk), ha.symm, hs, (hsame ha).symm,
        fun z hz hza hzs => ?_⟩
      by_contra hzy
      obtain ⟨j, hj, hji, rfl⟩ := before z hz hza (by omega)
      have : R[k].Before R[j] := .inr ⟨(hza.trans ha).symm, hzs⟩
      have := index_lt_of_before hsorted hj hk this
      omega
    · -- a new address: a read of `v0`, and every earlier access is at a lower address
      have hlt : R[k].addr < R[k + 1].addr := by unfold MemAccess.Before at hxy; omega
      refine .inr ⟨hnew ha, fun z hz hza => ?_⟩
      by_contra hs
      obtain ⟨j, hj, hji, rfl⟩ := before z hz hza (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji) with hjk | rfl
      · have hzk : R[j].Before R[k] := List.pairwise_iff_getElem.1 hsorted j k hj hk hjk
        unfold MemAccess.Before at hzk
        omega
      · exact ha hza.symm

/-- **The offline memory check**, for a log from the start. -/
theorem reads_of_logFrom (v0 : V) {A R : List (MemAccess V)} (hperm : A.Perm R)
    (hlog : LogFrom v0 none R) {y : MemAccess V} (hy : y ∈ A) (hr : y.write = false) :
    (∃ x ∈ A, x.addr = y.addr ∧ x.step < y.step ∧ x.value = y.value ∧
        ∀ z ∈ A, z.addr = y.addr → x.step < z.step → y.step ≤ z.step) ∨
      (y.value = v0 ∧ ∀ z ∈ A, z.addr = y.addr → y.step ≤ z.step) := by
  refine reads_of_log v0 hperm hlog.pairwise (fun h => ?_) (fun i h => (hlog.next i h).2) hy hr
  cases R with
  | nil => simp at h
  | cons y l => exact hlog.1

/-- In a log, two accesses at the same address and step are the same. -/
theorem LogFrom.unique {v0 : V} {A R : List (MemAccess V)} (hperm : A.Perm R)
    (hlog : LogFrom v0 none R) {z1 z2 : MemAccess V} (h1 : z1 ∈ A) (h2 : z2 ∈ A)
    (ha : z1.addr = z2.addr) (hs : z1.step = z2.step) : z1 = z2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hperm.subset h1)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm.subset h2)
  have hsorted := hlog.pairwise
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have := List.pairwise_iff_getElem.1 hsorted i j hi hj h
    unfold MemAccess.Before at this; omega
  · rfl
  · have := List.pairwise_iff_getElem.1 hsorted j i hj hi h
    unfold MemAccess.Before at this; omega

/-- **The offline memory check, by steps.** If the accesses `A` are, up to order, a log from the
start, every read returns the value of the last write before it at its address; or, if no write
to its address comes before it, the initial value. -/
theorem reads_lastWrite (v0 : V) {A R : List (MemAccess V)} (hperm : A.Perm R)
    (hlog : LogFrom v0 none R) :
    ∀ y ∈ A, y.write = false →
      (∃ x ∈ A, x.write = true ∧ x.addr = y.addr ∧ x.step < y.step ∧ x.value = y.value ∧
        ∀ z ∈ A, z.write = true → z.addr = y.addr → z.step < y.step → z.step ≤ x.step) ∨
      (y.value = v0 ∧ ∀ z ∈ A, z.write = true → z.addr = y.addr → y.step ≤ z.step) := by
  suffices h : ∀ s, ∀ y ∈ A, y.step = s → y.write = false →
      (∃ x ∈ A, x.write = true ∧ x.addr = y.addr ∧ x.step < y.step ∧ x.value = y.value ∧
        ∀ z ∈ A, z.write = true → z.addr = y.addr → z.step < y.step → z.step ≤ x.step) ∨
      (y.value = v0 ∧ ∀ z ∈ A, z.write = true → z.addr = y.addr → y.step ≤ z.step) from
    fun y hy hr => h _ y hy rfl hr
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro y hy hs hr
  -- a write at the step of a read, at its address, would be the read itself
  have other (x z : MemAccess V) (hx : x ∈ A) (hz : z ∈ A) (hxr : x.write = false)
      (hzw : z.write = true) (ha : z.addr = x.addr) (hst : z.step = x.step) : False := by
    have := LogFrom.unique hperm hlog hz hx ha hst
    rw [this, hxr] at hzw; exact absurd hzw (by simp)
  rcases reads_of_logFrom v0 hperm hlog hy hr with ⟨x, hx, hxa, hxs, hxv, hnone⟩ | ⟨hv, hfirst⟩
  · cases hxw : x.write
    · -- the access before is a read: it returns what the last write before it left
      rcases ih x.step (by omega) x hx rfl hxw with ⟨x', hx', hw', ha', hs', hv', hmax⟩ |
        ⟨hv', hfirst⟩
      · refine .inl ⟨x', hx', hw', ha'.trans hxa, by omega, hv'.trans hxv, fun z hz hzw hza hzs => ?_⟩
        rcases Nat.lt_trichotomy z.step x.step with h | h | h
        · exact hmax z hz hzw (hza.trans hxa.symm) h
        · exact (other x z hx hz hxw hzw (hza.trans hxa.symm) h).elim
        · have := hnone z hz hza h; omega
      · refine .inr ⟨hxv.symm.trans hv', fun z hz hzw hza => ?_⟩
        have := hfirst z hz hzw (hza.trans hxa.symm)
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact hnone z hz hza h
        · exact (other x z hx hz hxw hzw (hza.trans hxa.symm) h.symm).elim
    · -- the access before is a write
      refine .inl ⟨x, hx, hxw, hxa, hxs, hxv, fun z hz hzw hza hzs => ?_⟩
      by_contra h
      have := hnone z hz hza (by omega)
      omega
  · exact .inr ⟨hv, fun z hz _ hza => hfirst z hz hza⟩

/-! ## Row by row -/

/-- **What a machine reads.** A machine runs `T` rows; row `t` makes the accesses `acc t`, at steps
in `[B·t + c, B·t + B + c)`, its reads before its writes, and `A` holds the accesses of all rows. Its
memory before row `t` is `mem t`, whose words `f` turns into values, `v0` at the start. Suppose
that, once its reads up to row `t` return its memory, row `t` writes to its memory what it says,
and leaves every other address alone. If the log `R` of `A` is from the start, then every read
returns the memory. -/
theorem loads_of_log
    -- `f` turns memory addresses into values
    (f : ℕ → V)
    -- `v0` is the initial value of every word in memory
    (v0 : V)
    -- `B` is the block size, `c` the first step, `T` is the number of rows
    (B c T : ℕ)
    -- `mem t a` is the memory at the start of row `t` for address `a`
    (mem : ℕ → ℕ → ℕ)
    -- `acc` gives the accesses of each row of the machine
    (acc : ℕ → List (MemAccess V))
    -- `A` is the list of all accesses, `R` is its log
    {A R : List (MemAccess V)}
    -- `A` is exactly the accesses of all rows
    (hA : ∀ x, x ∈ A ↔ ∃ t < T, x ∈ acc t)
    -- `A` is a permutation of a log from the start
    (hperm : A.Perm R) (hlog : LogFrom v0 none R)
    -- row `t`'s steps are in the range `[B·t + c, B·t + B + c)`
    (hrange : ∀ t < T, ∀ x ∈ acc t, B * t + c ≤ x.step ∧ x.step < B * t + B + c)
    -- row `t`'s writes come after its reads
    (horder : ∀ t < T, ∀ x ∈ acc t, ∀ y ∈ acc t, y.write = false → x.write = true → y.step < x.step)
    -- at the start every word is `v0`
    (hinit : ∀ a, f (mem 0 a) = v0)
    -- if the reads up to row `t` returns the machine's memory at its row,
    -- then row `t` changes memory exactly as its writes claim:
    --  1) an address row `t` that doesn't write keeps its word
    --  2) for each write x of row `t`, the memory after the row holds its value
    (hstep : ∀ t < T, (∀ t' ≤ t, ∀ y ∈ acc t', y.write = false → y.value = f (mem t' y.addr)) →
      (∀ a, (∀ x ∈ acc t, x.write = true → x.addr ≠ a) → mem (t + 1) a = mem t a) ∧
      (∀ x ∈ acc t, x.write = true → f (mem (t + 1) x.addr) = x.value)) :
    -- Then, every read returns the memory at the start of its row
    ∀ t < T, ∀ y ∈ acc t, y.write = false → y.value = f (mem t y.addr) := by
  -- rows in order: an earlier row's steps are below a later row's
  have hlt (t₁ t₂ : ℕ) (h : t₁ < t₂) : B * t₁ + B ≤ B * t₂ := by
    have := Nat.mul_le_mul_left B (show t₁ + 1 ≤ t₂ by omega)
    rwa [Nat.mul_succ] at this
  have hle (t₁ t₂ : ℕ) (h : B * t₁ < B * t₂ + B) : t₁ ≤ t₂ := by
    by_contra h'
    have := hlt t₂ t₁ (by omega)
    omega
  -- by strong induction on the step of the read
  suffices h : ∀ s, ∀ t < T, ∀ y ∈ acc t, y.step = s → y.write = false →
      y.value = f (mem t y.addr) from
    fun t ht y hy hr => h _ t ht y hy rfl hr
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
  intro t ht y hy hs hr
  obtain ⟨hy1, hy2⟩ := hrange t ht y hy
  -- every row before `t` reads its memory, so it writes what it says
  have before (t' : ℕ) (ht' : t' < t) :
      (∀ a, (∀ x ∈ acc t', x.write = true → x.addr ≠ a) → mem (t' + 1) a = mem t' a) ∧
        (∀ x ∈ acc t', x.write = true → f (mem (t' + 1) x.addr) = x.value) := by
    apply hstep t' (by omega)
    intro t'' ht'' z hz hzr
    have := (hrange t'' (by omega) z hz).2
    have := hlt t'' t (by omega)
    exact ih z.step (by omega) t'' (by omega) z hz rfl hzr
  -- an address no row writes to between `t₁` and `t` keeps its word
  have unchanged (a t₁ : ℕ) (h₁ : t₁ ≤ t)
      (hno : ∀ t', t₁ ≤ t' → t' < t → ∀ x ∈ acc t', x.write = true → x.addr ≠ a) :
      mem t a = mem t₁ a := by
    suffices ∀ d, t₁ + d ≤ t → mem (t₁ + d) a = mem t₁ a by
      simpa [Nat.add_sub_cancel' h₁] using this (t - t₁) (by omega)
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, (before (t₁ + d) (by omega)).1 a (hno _ (by omega) (by omega)),
        ih (by omega)]
  -- a write to `a` at a row between, at a step between `x` and `y`, would come between them
  have hyA : y ∈ A := (hA y).2 ⟨t, ht, hy⟩
  rcases reads_of_logFrom v0 hperm hlog hyA hr with ⟨x, hxA, hxa, hxs, hxv, hnone⟩ | ⟨hv, hfirst⟩
  · obtain ⟨tx, htx, hx⟩ := (hA x).1 hxA
    obtain ⟨hx1, hx2⟩ := hrange tx htx x hx
    have htxt : tx ≤ t := hle tx t (by omega)
    -- no write to the address between `x` and `y`
    have hno (t₁ : ℕ) (h₁ : tx < t₁ ∨ (tx = t₁ ∧ x.write = false)) :
        ∀ t', t₁ ≤ t' → t' < t → ∀ z ∈ acc t', z.write = true → z.addr ≠ y.addr := by
      intro t' h1 h2 z hz hzw hza
      have hzA : z ∈ A := (hA z).2 ⟨t', by omega, hz⟩
      obtain ⟨hz1, hz2⟩ := hrange t' (by omega) z hz
      have hzy : z.step < y.step := by have := hlt t' t h2; omega
      have hxz : x.step < z.step := by
        rcases h₁ with h | ⟨rfl, hxr⟩
        · have := hlt tx t' (by omega); omega
        · rcases Nat.lt_or_eq_of_le h1 with h | rfl
          · have := hlt tx t' h; omega
          · exact horder tx htx z hz x hx hxr hzw
      have := hnone z hzA hza hxz
      omega
    cases hw : x.write
    · -- a read: it returns the memory at its row, which no write changes until `y`
      have hxv' := ih x.step (by omega) tx htx x hx rfl hw
      rw [← hxv, hxv', hxa, unchanged y.addr tx htxt (hno tx (.inr ⟨rfl, hw⟩))]
    · -- a write: at an earlier row, which puts its value in the memory after it
      have htx' : tx < t := by
        rcases Nat.lt_or_eq_of_le htxt with h | rfl
        · exact h
        · exact absurd (horder tx htx x hx y hy hr hw) (by omega)
      rw [← hxv, unchanged y.addr (tx + 1) (by omega) (hno (tx + 1) (.inl (by omega))), ← hxa]
      exact ((before tx htx').2 x hx hw).symm
  · -- the first access to its address: no row wrote to it before
    rw [hv, unchanged y.addr 0 (Nat.zero_le _) fun t' _ h2 z hz hzw hza => by
      have := hfirst z ((hA z).2 ⟨t', by omega, hz⟩) hza
      have := (hrange t' (by omega) z hz).2
      have := hlt t' t h2
      omega, hinit]

/-- **What a machine reads, by steps.** A machine runs `T` rows; row `t`'s memory is `W t`, from
`W 0 = v0` everywhere. The reads `rd t` of row `t` are at steps `4t + 1` to `4t + 4`, after every
write of row `t` to their address; every write is some row `r`'s, at a step from `4r + 3` to
`4r + 5`. Suppose that, once the reads of the rows up to `r` return their memory, the writes of row
`r` hold its memory after it, `W (r + 1)`, and an address it does not write keeps its value. If the
accesses `A` are a log from the start, every read of a row returns its memory. Row `r`'s last
writes and row `r + 1`'s first reads share step `4r + 5`, but never an address: a log holds one
access per address and step. -/
theorem reads_of_rows (v0 : V) {A R : List (MemAccess V)} (hperm : A.Perm R)
    (hlog : LogFrom v0 none R) (T : ℕ) (W : ℕ → ℕ → V) (rd : ℕ → MemAccess V → Prop)
    (hrd : ∀ t < T, ∀ y, rd t y → y ∈ A ∧ y.write = false ∧ 4 * t + 1 ≤ y.step ∧
      y.step ≤ 4 * t + 4 ∧
      ∀ x ∈ A, x.write = true → x.addr = y.addr → x.step < y.step → x.step < 4 * t + 2)
    (hwin : ∀ x ∈ A, x.write = true → ∃ r < T, 4 * r + 3 ≤ x.step ∧ x.step ≤ 4 * r + 5)
    (hinit : ∀ a, W 0 a = v0)
    (hstep : ∀ r < T, (∀ t ≤ r, ∀ y, rd t y → y.value = W t y.addr) →
      (∀ x ∈ A, x.write = true → 4 * r + 3 ≤ x.step → x.step ≤ 4 * r + 5 →
        x.value = W (r + 1) x.addr) ∧
      (∀ a, (∀ x ∈ A, x.write = true → x.addr = a → ¬ (4 * r + 3 ≤ x.step ∧ x.step ≤ 4 * r + 5)) →
        W (r + 1) a = W r a)) :
    ∀ t < T, ∀ y, rd t y → y.value = W t y.addr := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro ht y hy
  obtain ⟨hyA, hyr, hy1, hy2, hyw⟩ := hrd t ht y hy
  -- every row before `t` writes its memory
  have before (r : ℕ) (hr : r < t) := hstep r (by omega) fun t' ht' z hz =>
    ih t' (by omega) (by omega) z hz
  -- an address no row writes between `r0` and `t` keeps its value
  have unchanged (a r0 : ℕ) (h0 : r0 ≤ t)
      (hno : ∀ r, r0 ≤ r → r < t → ∀ x ∈ A, x.write = true → x.addr = a →
        ¬ (4 * r + 3 ≤ x.step ∧ x.step ≤ 4 * r + 5)) : W t a = W r0 a := by
    suffices ∀ d, r0 + d ≤ t → W (r0 + d) a = W r0 a by
      simpa [Nat.add_sub_cancel' h0] using this (t - r0) (by omega)
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro hd
      rw [← Nat.add_assoc, (before (r0 + d) (by omega)).2 a (hno _ (by omega) (by omega)),
        ihd (by omega)]
  -- a write at the read's address and step would be the read
  have other (z : MemAccess V) (hz : z ∈ A) (hzw : z.write = true) (ha : z.addr = y.addr)
      (hs : z.step = y.step) : False := by
    have := LogFrom.unique hperm hlog hz hyA ha hs
    rw [this, hyr] at hzw; exact absurd hzw (by simp)
  rcases reads_lastWrite v0 hperm hlog y hyA hyr with ⟨x, hx, hxw, hxa, hxs, hxv, hmax⟩ |
    ⟨hv, hfirst⟩
  · -- the last write before it: a row before `t`
    obtain ⟨r, hr, hr1, hr2⟩ := hwin x hx hxw
    have hxt := hyw x hx hxw hxa hxs
    have hrt : r < t := by omega
    rw [← hxv, (before r hrt).1 x hx hxw hr1 hr2, hxa]
    refine (unchanged y.addr (r + 1) (by omega) fun r' h1 h2 z hz hzw hza hzr => ?_).symm
    have hzx : x.step < z.step := by omega
    rcases Nat.lt_or_ge z.step y.step with h | h
    · have := hmax z hz hzw hza h; omega
    · exact other z hz hzw hza (by omega)
  · -- no write before it: the initial value
    rw [hv, unchanged y.addr 0 (by omega) fun r' _ h2 z hz hzw hza hzr => ?_, hinit]
    have := hfirst z hz hzw hza
    exact other z hz hzw hza (by omega)

end PilLean
