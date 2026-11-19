import Zisk.MemoryBus

/-!
# What an accepted proof shows

Putting it together. The Main segments of an accepted proof, in order, are the rows of the run:
row `t` is row `t % N` of segment `t / N` (`Rows`). Their memory accesses are those of the Mem log
(`ziskSystem_memPerm`, `ziskSystem_memLog`), so by `loads_of_log` every load returns the run's
memory, and by induction every row is one step of the run from `BOOT_ADDR` (`run_of_rows`). So the
run reaches `END_PC_ADDR` with `c = 0`, and writes every public output on the way
(`ziskSystem_run`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

open Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## Words and limbs -/

/-- A word as its two 32-bit limbs in the field. -/
def split (v : ℕ) : ZMod p × ZMod p := (((v % 2 ^ 32 : ℕ) : ZMod p), ((v / 2 ^ 32 : ℕ) : ZMod p))

omit [Fact (2 ^ 36 < p)] in
/-- 32-bit limbs are the limbs of the word they make. -/
theorem split_limbs {c0 c1 : ZMod p} (h0 : c0.val < 2 ^ 32) :
    split (limbs c0 c1) = (c0, c1) := by
  have e0 : (c0.val + 2 ^ 32 * c1.val) % 2 ^ 32 = c0.val := by omega
  have e1 : (c0.val + 2 ^ 32 * c1.val) / 2 ^ 32 = c1.val := by omega
  simp only [split, limbs]
  rw [e0, e1]
  simp

/-- The limbs of a 64-bit word are 32-bit, and make the word. -/
theorem limbs_of_split {x0 x1 : ZMod p} {v : ℕ} (hv : v < 2 ^ 64) (h : (x0, x1) = split v) :
    x0.val < 2 ^ 32 ∧ x1.val < 2 ^ 32 ∧ limbs x0 x1 = v := by
  have hp := (Fact.out : 2 ^ 36 < p)
  simp only [split, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := limbs_split (p := p) (by omega) hv
  exact ⟨h2, h3, h1⟩

/-! ## Rows of the run -/

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- The row after `t`: the next row of the same segment, or the first of the next. -/
theorem succ_div_mod {N : ℕ} (hN : 0 < N) (t : ℕ) :
    (t % N + 1 < N ∧ (t + 1) / N = t / N ∧ (t + 1) % N = t % N + 1) ∨
      (t % N + 1 = N ∧ (t + 1) / N = t / N + 1 ∧ (t + 1) % N = 0) := by
  have e := Nat.div_add_mod t N
  have hr := Nat.mod_lt t hN
  rcases Nat.lt_or_eq_of_le (show t % N + 1 ≤ N by omega) with h | h
  · left
    have : t + 1 = N * (t / N) + (t % N + 1) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [this, Nat.mul_add_div hN, Nat.div_eq_of_lt h, add_zero]
    · rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · right
    have : t + 1 = N * (t / N + 1) := by rw [Nat.mul_add, mul_one]; omega
    refine ⟨h, ?_, ?_⟩
    · rw [this, Nat.mul_div_cancel_left _ hN]
    · rw [this, Nat.mul_mod_right]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Row `j` of segment `s` is row `s · N + j` of the run. -/
theorem div_mod_of_lt {N s j : ℕ} (hj : j < N) : (s * N + j) / N = s ∧ (s * N + j) % N = j := by
  have hN : 0 < N := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hj, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row: the load of `a`, the load of `b` and the store of `c`, those it
makes. -/
theorem mem_rowAccesses {N : ℕ} {inst : Instance (ZMod p)} {j : ℕ}
    {x : MemAccess (ZMod p × ZMod p)} :
    x ∈ rowAccesses N inst j ↔
      (aSrcMemVal inst j = 1 ∧
        x = ⟨false, (aOffsetVal inst j).val, memStepVal N inst j 0, (aVal inst j 0, aVal inst j 1)⟩) ∨
      (bSrcMemVal inst j + bSrcIndVal inst j = 1 ∧
        x = ⟨false, (addr1Val inst j).val, memStepVal N inst j 1, (bVal inst j 0, bVal inst j 1)⟩) ∨
      (storeMemVal inst j + storeIndVal inst j = 1 ∧
        x = ⟨true, (addr2Val inst j).val, memStepVal N inst j 2,
          (cVal inst j 0, cVal inst j 1)⟩) := by
  simp only [rowAccesses, rowAccessesW, List.map_append, List.mem_append]
  split_ifs <;> simp_all [or_assoc]

omit [Fact (2 ^ 36 < p)] in
/-- With every access of a row of 8 bytes, the load of `b` and the store of `c` are of 8 bytes. -/
theorem bytes_eight {N : ℕ} {inst : Instance (ZMod p)} {j : ℕ}
    (hw : ∀ y ∈ rowAccessesW N inst j, y.2 = 8) :
    (bSrcMemVal inst j + bSrcIndVal inst j = 1 → bytesBVal inst j = 8) ∧
    (storeMemVal inst j + storeIndVal inst j = 1 → bytesCVal inst j = 8) := by
  constructor
  · intro h
    exact hw (⟨false, (addr1Val inst j).val, memStepVal N inst j 1, (bVal inst j 0, bVal inst j 1)⟩,
      bytesBVal inst j) (by simp [rowAccessesW, h])
  · intro h
    exact hw (⟨true, (addr2Val inst j).val, memStepVal N inst j 2, (cVal inst j 0, cVal inst j 1)⟩,
      bytesCVal inst j) (by simp [rowAccessesW, h])

omit [Fact (2 ^ 36 < p)] in
/-- A flag of the instruction, read on a row, is 1 only if it is set. -/
theorem flag_of_one (hp : 1 < p) {f : Bool} {x : ZMod p} (hx : x = 1)
    (e : x = (f.toNat : ZMod p)) : f = true := by
  have : Fact (1 < p) := ⟨hp⟩
  cases f
  · rw [e] at hx; simp at hx
  · rfl

/-- The Main segments of a proof, in order: `I 0, …, I (m - 1)`. Each establishes `MainSpec` with
the public inputs `publics`, and is numbered by its place; the first starts at `BOOT_ADDR` with
`c = 0`; each other starts where the one before ended; and the last ends at `END_PC_ADDR` with
`c = 0`. -/
structure Rows (N : ℕ) (prog : Program) (publics : ℕ → ZMod p) (m : ℕ)
    (I : ℕ → Instance (ZMod p)) : Prop where
  spec : ∀ s < m, MainSpec N prog (I s)
  publics : ∀ s < m, (I s).publics = publics
  seg : ∀ s < m, ((I s).airval 1).val = s
  startPc : pcVal (I 0) 0 = (BOOT_ADDR : ZMod p)
  startC : ∀ k < 2, prevCVal (I 0) 0 k = 0
  linkPc : ∀ s, s + 1 < m → pcVal (I (s + 1)) 0 = nextPcVal (I s) (N - 1)
  linkC : ∀ s, s + 1 < m → ∀ k < 2, prevCVal (I (s + 1)) 0 k = cVal (I s) (N - 1) k
  endPc : nextPcVal (I (m - 1)) (N - 1) = (END_PC_ADDR : ZMod p)
  endC : ∀ k < 2, cVal (I (m - 1)) (N - 1) k = 0

/-- Row `t` of the run starts from step `t` of the run: its program counter and its previous
result, in 32-bit limbs; and the memory then holds bytes. -/
def RowStarts (N : ℕ) (prog : Program) (I : ℕ → Instance (ZMod p)) (t : ℕ) : Prop :=
  pcVal (I (t / N)) (t % N) = ((State.step prog)^[t] (State.boot : State p)).pc ∧
    (prevCVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧
    (prevCVal (I (t / N)) (t % N) 1).val < 2 ^ 32 ∧
    limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1) =
      ((State.step prog)^[t] (State.boot : State p)).c ∧
    ∀ a, ((State.step prog)^[t] (State.boot : State p)).mem a < 256

section
variable {N : ℕ} {prog : Program} {publics : ℕ → ZMod p} {m : ℕ} {I : ℕ → Instance (ZMod p)}

/-- If a row's reads, all of 8 bytes at addresses below `2³²`, return the words of the memory at
their byte addresses, its loads read them. -/
theorem loadsFrom_of_reads {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} {mem : ℕ → ℕ}
    (hr : RowReads prog inst j) (hmem : ∀ a, mem a < 256)
    (hw : ∀ y ∈ rowAccessesW N inst j, y.2 = 8) (hb : ∀ x ∈ rowAccesses N inst j, x.addr < 2 ^ 32)
    (h : ∀ y ∈ rowAccesses N inst j, y.write = false → y.value = split (load8 mem y.addr)) :
    LoadsFrom mem inst j := by
  have hp := (Fact.out : 2 ^ 36 < p)
  obtain ⟨hv, -, -, -, hBM, -, -, -, -, hBI, -, hW, -⟩ := hr
  refine ⟨fun hA => ?_, fun hB => ?_, fun hI => ?_⟩
  · exact limbs_of_split (load8_lt hmem _) (h _ (mem_rowAccesses (N := N).2 (.inl ⟨hA, rfl⟩)) rfl)
  · -- a direct load of `b`: not indirect, at `b_offset_imm0`
    have hm := flag_of_one (by omega) hB hBM
    have hind : (prog.at (pcVal inst j)).bSrcInd = false := by
      cases h' : (prog.at (pcVal inst j)).bSrcInd
      · rfl
      · simp [(hv.bInd h').2] at hm
    have hI0 : bSrcIndVal inst j = 0 := by rw [hBI, hind]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hB, hI0, add_zero]
    have e := h _ (mem_rowAccesses (N := N).2 (.inr (.inl ⟨hs, rfl⟩))) rfl
    simp only [addr1Val, hI0, zero_mul, add_zero] at e
    exact limbs_of_split (load8_lt hmem _) e
  · -- an indirect load of `b`: of `ind_width = 8` bytes
    have hi := flag_of_one (by omega) hI hBI
    have hM0 : bSrcMemVal inst j = 0 := by rw [hBM, (hv.bInd hi).2]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hI, hM0, zero_add]
    have hx := mem_rowAccesses (N := N) |>.2 (.inr (.inl ⟨hs, rfl⟩))
    have e := h _ hx rfl
    have h8 := (bytes_eight hw).1 hs
    simp only [bytesBVal, hI, one_mul, sub_add_cancel] at h8
    obtain ⟨b0, b1, hb'⟩ := limbs_of_split (load8_lt hmem _) e
    refine ⟨b0, b1, hb _ hx, ?_⟩
    rw [hb', h8, show ((8 : ZMod p)).val = 8 from val_natCast_of_lt (n := 8) (by omega)]
    rfl

omit [Fact (2 ^ 36 < p)] in
/-- **The store of a row**, of 8 bytes at an address below `2³²`: the word `c` at the address
of its access, if it stores. -/
theorem store_eq {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} (hp : 2 ^ 34 < p)
    (hr : RowReads prog inst j) (ha0 : (aVal inst j 0).val < 2 ^ 32)
    (hw : ∀ y ∈ rowAccessesW N inst j, y.2 = 8) (hb : ∀ x ∈ rowAccesses N inst j, x.addr < 2 ^ 32)
    (mem : ℕ → ℕ) (c : ℕ) :
    (prog.at (pcVal inst j)).store (limbs (aVal inst j 0) (aVal inst j 1)) mem c =
      if storeMemVal inst j + storeIndVal inst j = 1 then store8 mem (addr2Val inst j).val c
      else mem := by
  obtain ⟨hv, -, -, -, -, hSM, -, -, hS, -, hSI, hW, ha1⟩ := hr
  have hx : storeMemVal inst j + storeIndVal inst j = 1 →
      (⟨true, (addr2Val inst j).val, memStepVal N inst j 2, (cVal inst j 0, cVal inst j 1)⟩ :
        MemAccess (ZMod p × ZMod p)) ∈ rowAccesses N inst j :=
    fun hs => mem_rowAccesses (N := N) |>.2 (.inr (.inr ⟨hs, rfl⟩))
  cases hm : (prog.at (pcVal inst j)).storeMem
  · cases hi : (prog.at (pcVal inst j)).storeInd
    · -- no store
      have : storeMemVal inst j + storeIndVal inst j = 0 := by rw [hSM, hSI, hm, hi]; simp
      rw [this, ite_eq_right zero_ne_one]
      simp [Instr.store, hm, hi]
    · -- an indirect store, at `a + store_offset`, of `ind_width = 8` bytes
      have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hSM, hSI, hm, hi]; simp
      have h8 := (bytes_eight hw).2 hs
      have hI1 : storeIndVal inst j = 1 := by rw [hSI, hi]; simp
      simp only [bytesCVal, hI1, one_mul, sub_add_cancel] at h8
      have hwidth : (prog.at (pcVal inst j)).indWidth = 8 := by
        rw [hW] at h8
        have := hv.indWidth
        exact natCast_inj (p := p) (by omega) (by omega) (by simpa using h8)
      have ha : limbs (aVal inst j 0) (aVal inst j 1) = (aVal inst j 0).val := by
        simp [limbs, ha1 (.inr hi)]
      have eaddr : indAddr (limbs (aVal inst j 0) (aVal inst j 1))
          (prog.at (pcVal inst j)).storeIndOffset = (addr2Val inst j).val := by
        rw [ha]
        refine indAddr_of_field hp ha0 hv.storeIndOffset (hb _ (hx hs)) ?_
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, addr2Val, hS, hI1, one_mul]
        simp [Instr.storeOffset0, hi]
      rw [ite_eq_left hs]
      simp only [Instr.store, hm, hi, Bool.false_eq_true, ite_false, ite_true, eaddr, hwidth]
      rfl
  · -- a direct store, at `store_offset`
    have hi : (prog.at (pcVal inst j)).storeInd = false := by
      cases h' : (prog.at (pcVal inst j)).storeInd
      · rfl
      · simp [hv.storeKind h'] at hm
    have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hSM, hSI, hm, hi]; simp
    have hI0 : storeIndVal inst j = 0 := by rw [hSI, hi]; simp
    have hoff : (addr2Val inst j).val = (prog.at (pcVal inst j)).storeOffset := by
      rw [addr2Val, hS, hI0, zero_mul, add_zero]
      simp only [Instr.storeOffset0, hi, Bool.false_eq_true, ite_false, Int.cast_natCast]
      exact val_natCast_of_lt (by have := hv.storeOffset; omega)
    rw [ite_eq_left hs, hoff]
    simp [Instr.store, hm]

omit [Fact (2 ^ 36 < p)] in
/-- One row is one step: from step `t`, if its loads read the memory, the run moves to the row's
`next_pc` and result, in 32-bit limbs, with the result stored if the row stores it. -/
theorem rows_step (rows : Rows N prog publics m I) (hN : 0 < N) {t : ℕ} (ht : t < m * N)
    (hs : RowStarts N prog I t)
    (hload : LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N)) :
    (cVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧ (cVal (I (t / N)) (t % N) 1).val < 2 ^ 32 ∧
      (State.step prog)^[t + 1] (State.boot : State p) =
        ⟨nextPcVal (I (t / N)) (t % N), limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1),
          (prog.at (pcVal (I (t / N)) (t % N))).store
            (limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1))
            ((State.step prog)^[t] (State.boot : State p)).mem
            (limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1))⟩ ∧
      (⟨pcVal (I (t / N)) (t % N),
          limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
          ((State.step prog)^[t] (State.boot : State p)).mem⟩ : State p).OutputAgrees prog publics ∧
      limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1) =
        (prog.at (pcVal (I (t / N)) (t % N))).srcA ((State.step prog)^[t] (State.boot : State p)).c
          ((State.step prog)^[t] (State.boot : State p)).mem ∧
      limbs (bVal (I (t / N)) (t % N) 0) (bVal (I (t / N)) (t % N) 1) =
        (prog.at (pcVal (I (t / N)) (t % N))).srcB
          (limbs (aVal (I (t / N)) (t % N) 0) (aVal (I (t / N)) (t % N) 1))
          ((State.step prog)^[t] (State.boot : State p)).c
          ((State.step prog)^[t] (State.boot : State p)).mem ∧
      (aVal (I (t / N)) (t % N) 0).val < 2 ^ 32 ∧ (aVal (I (t / N)) (t % N) 1).val < 2 ^ 32 := by
  obtain ⟨hpc, h0, h1, hc, -⟩ := hs
  have hsm : t / N < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  obtain ⟨c0, c1, e, out, ha, hb, xa0, xa1⟩ :=
    (rows.spec _ hsm).step _ (Nat.mod_lt t hN) h0 h1 _ hload
  have hσ : (State.step prog)^[t] (State.boot : State p) =
      ⟨pcVal (I (t / N)) (t % N),
        limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
        ((State.step prog)^[t] (State.boot : State p)).mem⟩ := by
    ext <;> simp [hpc, hc]
  refine ⟨c0, c1, ?_, ?_, ?_, ?_, xa0, xa1⟩
  · rw [Function.iterate_succ_apply', hσ, e]
  · rw [← rows.publics _ hsm]; exact out
  · rw [ha, hc]
  · rw [hb, hc]

omit [Fact (2 ^ 36 < p)] in
/-- The row after `t` starts from step `t + 1`. -/
theorem rows_next (rows : Rows N prog publics m I) (hN : 0 < N) {t : ℕ} (ht : t + 1 < m * N)
    (hs : RowStarts N prog I t)
    (hload : LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N)) :
    RowStarts N prog I (t + 1) := by
  obtain ⟨c0, c1, e, -⟩ := rows_step rows hN (by omega) hs hload
  have hmem := hs.2.2.2.2
  have hsm : t / N < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  -- the memory still holds bytes
  have hmem' : ∀ a, ((State.step prog)^[t + 1] (State.boot : State p)).mem a < 256 := by
    intro a
    rw [e]
    simp only [Instr.store]
    split_ifs
    · exact store8_lt hmem _ _ a
    · exact storeN_lt hmem _ _ _ a
    · exact hmem a
  rw [RowStarts, e]
  rcases succ_div_mod hN t with ⟨hj, hd, hm⟩ | ⟨hj, hd, hm⟩
  · -- the next row of the same segment
    rw [hd, hm]
    have hprev : ∀ k, prevCVal (I (t / N)) (t % N + 1) k = cVal (I (t / N)) (t % N) k := by
      intro k; simp [prevCVal]
    refine ⟨(rows.spec _ hsm).pcNext _ hj, ?_, ?_, ?_, ?_⟩
    · rw [hprev]; exact c0
    · rw [hprev]; exact c1
    · rw [hprev, hprev]
    · rw [← e]; exact hmem'
  · -- the first row of the next segment
    rw [hd, hm]
    have hsm' : t / N + 1 < m := by
      have := Nat.div_lt_of_lt_mul (show t + 1 < N * m by rw [Nat.mul_comm]; omega)
      rwa [hd] at this
    have hj' : t % N = N - 1 := by omega
    have hprev : ∀ k < 2, prevCVal (I (t / N + 1)) 0 k = cVal (I (t / N)) (t % N) k := by
      intro k hk; rw [rows.linkC _ hsm' k hk, hj']
    refine ⟨by rw [rows.linkPc _ hsm', hj'], ?_, ?_, ?_, ?_⟩
    · rw [hprev 0 (by norm_num)]; exact c0
    · rw [hprev 1 (by norm_num)]; exact c1
    · rw [hprev 0 (by norm_num), hprev 1 (by norm_num)]
    · rw [← e]; exact hmem'

/-- **The run.** If the Main segments of a proof, in order, are `rows`, their memory accesses are of
8 bytes at byte addresses that are multiples of 8 below `2³²`, and, at the words that hold them,
they are those of a log from the start, then every row starts from the step of the run it is, and its loads read the
memory; and after its `m · N` steps the run is at `END_PC_ADDR` with `c = 0`. -/
theorem run_of_rows (rows : Rows N prog publics m I) (hN : 0 < N) (hm : 0 < m)
    {A R : List (MemAccess (ZMod p × ZMod p))}
    (hA : ∀ x, x ∈ A ↔ ∃ s < m, ∃ j < N, x ∈ (rowAccesses N (I s) j).map toWords)
    (hperm : A.Perm R) (hlog : LogFrom (0, 0) none R)
    (halign : ∀ s < m, ∀ j < N, ∀ x ∈ rowAccesses N (I s) j, x.addr % 8 = 0 ∧ x.addr < 2 ^ 32)
    (hwidth : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 8) :
    (∀ t < m * N, RowStarts N prog I t ∧
      LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N)) ∧
    ((State.step prog)^[m * N] (State.boot : State p)).pc = (END_PC_ADDR : ZMod p) ∧
    ((State.step prog)^[m * N] (State.boot : State p)).c = 0 := by
  have hdiv (t : ℕ) (ht : t < m * N) : t / N < m :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  -- row `t` makes its memory accesses at steps `1 + 4 t + k`
  have hstepVal (t : ℕ) (ht : t < m * N) (k : ℕ) :
      memStepVal N (I (t / N)) (t % N) k = 1 + 4 * t + k := by
    rw [memStepVal, rows.seg _ (hdiv t ht), Nat.div_add_mod']
  have hA' : ∀ x, x ∈ A ↔ ∃ t < m * N, x ∈ (rowAccesses N (I (t / N)) (t % N)).map toWords := by
    intro x
    rw [hA]
    constructor
    · rintro ⟨s, hs, j, hj, hx⟩
      obtain ⟨e1, e2⟩ := div_mod_of_lt (s := s) hj
      refine ⟨s * N + j, ?_, by rw [e1, e2]; exact hx⟩
      calc s * N + j < s * N + N := by omega
        _ = (s + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hs
    · rintro ⟨t, ht, hx⟩
      exact ⟨t / N, hdiv t ht, t % N, Nat.mod_lt t hN, hx⟩
  have halign' (t : ℕ) (ht : t < m * N) : ∀ x ∈ rowAccesses N (I (t / N)) (t % N), x.addr % 8 = 0 :=
    fun x hx => (halign _ (hdiv t ht) _ (Nat.mod_lt t hN) x hx).1
  have hbound' (t : ℕ) (ht : t < m * N) : ∀ x ∈ rowAccesses N (I (t / N)) (t % N), x.addr < 2 ^ 32 :=
    fun x hx => (halign _ (hdiv t ht) _ (Nat.mod_lt t hN) x hx).2
  have hwidth' (t : ℕ) (ht : t < m * N) : ∀ y ∈ rowAccessesW N (I (t / N)) (t % N), y.2 = 8 :=
    hwidth _ (hdiv t ht) _ (Nat.mod_lt t hN)
  have hreads' (t : ℕ) (ht : t < m * N) : RowReads prog (I (t / N)) (t % N) :=
    (rows.spec _ (hdiv t ht)).reads _ (Nat.mod_lt t hN)
  -- a read of the word that holds a byte address reads the word at that byte address
  have conv (t : ℕ) (ht : t < m * N)
      (h : ∀ y ∈ (rowAccesses N (I (t / N)) (t % N)).map toWords, y.write = false →
        y.value = split (load8 ((State.step prog)^[t] (State.boot : State p)).mem (8 * y.addr))) :
      ∀ y ∈ rowAccesses N (I (t / N)) (t % N), y.write = false →
        y.value = split (load8 ((State.step prog)^[t] (State.boot : State p)).mem y.addr) := by
    intro y hy hw
    have := h (toWords y) (List.mem_map_of_mem hy) hw
    have ha := halign' t ht y hy
    simpa [toWords, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)] using this
  -- the first row starts from the start of the run
  have start : RowStarts N prog I 0 := by
    simp [RowStarts, rows.startPc, rows.startC 0 (by norm_num), rows.startC 1 (by norm_num),
      State.boot, limbs]
  -- the rows up to `t` start from their steps, if the loads before `t` read the memory
  have starts (t : ℕ) (ht : t < m * N)
      (hreads : ∀ t' < t, ∀ y ∈ rowAccesses N (I (t' / N)) (t' % N), y.write = false →
        y.value = split (load8 ((State.step prog)^[t'] (State.boot : State p)).mem y.addr)) :
      RowStarts N prog I t := by
    induction t with
    | zero => exact start
    | succ t ih =>
      have hs := ih (by omega) fun t' ht' => hreads t' (by omega)
      exact rows_next rows hN ht hs (loadsFrom_of_reads (hreads' t (by omega)) hs.2.2.2.2
        (hwidth' t (by omega)) (hbound' t (by omega)) (hreads t (by omega)))
  -- every load reads the memory, word by word
  have hloads := loads_of_log split (0, 0) 4 (m * N)
    (fun t a => load8 ((State.step prog)^[t] (State.boot : State p)).mem (8 * a))
    (fun t => (rowAccesses N (I (t / N)) (t % N)).map toWords) hA' hperm hlog
    (by
      intro t ht x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rcases mem_rowAccesses.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp only [toWords, hstepVal t ht] <;> omega)
    (by
      intro t ht x' hx' y' hy' hyr hxw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
      rcases mem_rowAccesses.1 hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [toWords] at hxw
      rcases mem_rowAccesses.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [toWords] at hyr <;>
        simp only [toWords, hstepVal t ht] <;> omega)
    (by intro a; simp [split, State.boot, load8, loadN])
    (by
      intro t ht hreads
      have hs := starts t ht fun t' ht' => conv t' (by omega) (hreads t' (by omega))
      obtain ⟨c0, c1, e, -, -, -, xa0, -⟩ := rows_step rows hN ht hs
        (loadsFrom_of_reads (hreads' t ht) hs.2.2.2.2 (hwidth' t ht) (hbound' t ht)
          (conv t ht (hreads t le_rfl)))
      -- the row's store: the word `c` at its access's address, if it stores
      rw [store_eq (lt_trans (by norm_num) (Fact.out : 2 ^ 36 < p)) (hreads' t ht) xa0
        (hwidth' t ht) (hbound' t ht)] at e
      have hc : limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1) < 2 ^ 64 := by
        unfold limbs; omega
      constructor
      · -- a word the row does not store to keeps its bytes
        intro a hno
        simp only [e]
        split_ifs with hst
        · have hmemS := (mem_rowAccesses (N := N)).2 (.inr (.inr ⟨hst, rfl⟩))
          have hx := hno _ (List.mem_map_of_mem hmemS) rfl
          have hal := halign' t ht _ hmemS
          simp only [toWords] at hx hal
          exact load8_store8_of_disjoint _ _ (by omega)
        · rfl
      · -- the store puts the result at its word
        intro x' hx' hw
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
        have hal := halign' t ht x hx
        rcases mem_rowAccesses.1 hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hS, rfl⟩
        · simp [toWords] at hw
        · simp [toWords] at hw
        · simp only [toWords] at hal ⊢
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)]
          simp only [e, hS, ite_true, load8_store8_self _ _ hc]
          exact split_limbs c0)
  -- so every row starts from its step, and reads the memory
  have all : ∀ t < m * N, RowStarts N prog I t ∧
      LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N) := by
    intro t ht
    have hs := starts t ht fun t' ht' => conv t' (by omega) (hloads t' (by omega))
    exact ⟨hs, loadsFrom_of_reads (hreads' t ht) hs.2.2.2.2 (hwidth' t ht) (hbound' t ht)
      (conv t ht (hloads t ht))⟩
  refine ⟨all, ?_⟩
  -- the last row ends the run
  have hlast : m * N - 1 < m * N := by
    have : 0 < m * N := Nat.mul_pos hm hN
    omega
  obtain ⟨hs, hl⟩ := all _ hlast
  obtain ⟨-, -, e, -⟩ := rows_step rows hN hlast hs hl
  obtain ⟨e1, e2⟩ := div_mod_of_lt (s := m - 1) (show N - 1 < N by omega)
  have ht : (m - 1) * N + (N - 1) = m * N - 1 := by
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
  rw [ht] at e1 e2
  rw [show m * N = m * N - 1 + 1 by omega, e]
  simp only [e1, e2, rows.endPc, rows.endC 0 (by norm_num), rows.endC 1 (by norm_num)]
  simp [limbs]

end

/-! ## What an accepted proof shows -/

/-- **What an accepted proof shows.** If the verifier accepts the ZisK system of a valid program,
with public inputs `publics`, `0 < N ≤ MAX_STEPS` rows per Main instance and `0 < M` per Mem
instance, over a field `p > 2³⁹` with `M · 2³⁸ + 2³⁴ < p` (so that Mem's region checks bound its
addresses), then the run of the program from `BOOT_ADDR`, with `c = 0` and an
empty memory, is at `END_PC_ADDR` with `c = 0` after `n ≤ MAX_STEPS` steps; every `PUBOUT` on the
way writes, to an index below `NUM_PUBLIC_OUTPUTS`, the public output of that index; and every
public output is written, at some step before `n`. This holds however many segments the prover
used. -/
theorem ziskSystem_run (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) (hp : 2 ^ 39 < p)
    (hpM : M * 2 ^ 38 + 2 ^ 34 < p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∃ n ≤ MAX_STEPS,
      ((State.step prog)^[n] (State.boot : State p)).pc = (END_PC_ADDR : ZMod p) ∧
      ((State.step prog)^[n] (State.boot : State p)).c = 0 ∧ OutputsAgree prog publics n ∧
      ∀ i < NUM_PUBLIC_OUTPUTS, ∃ k < n, WritesOutput (p := p) prog k i (publicOutput publics i) := by
  have hp36 := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (mainIndex N M hM prog hprog) with hL
  -- the Main segments, in order
  obtain ⟨m, hm, hlt, hex, huniq, h0, hlink, hlastIff, hfin⟩ :=
    ziskSystem_segments N M hM prog hprog hN hN_max publics w accepts
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments L (fun inst : Instance (ZMod p) => (inst.airval 1).val) m hlt hex huniq
  have hlen : order.length = m := by simpa using congrArg List.length hmap
  obtain ⟨inst0, -⟩ := hex 0 hm
  set I : ℕ → Instance (ZMod p) := fun s => order.getD s inst0 with hIdef
  have hI : ∀ s < m, I s ∈ L ∧ ((I s).airval 1).val = s := by
    intro s hs
    have hs' : s < order.length := by omega
    have e : I s = order[s] := List.getD_eq_getElem _ _ hs'
    have := congrArg (·[s]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hs', List.getElem?_range hs,
      Option.map_some, Option.some.injEq] at this
    exact ⟨e ▸ hperm.symm.subset (List.getElem_mem hs'), e ▸ this⟩
  -- a Main instance is the segment of its number
  have huniqI : ∀ inst ∈ L, inst = I (inst.airval 1).val := by
    intro inst hinst
    have hs := hlt inst hinst
    exact eq_of_countP_le_one (huniq (inst.airval 1).val) hinst (hI _ hs).1 (by simp)
      (by simp [(hI _ hs).2])
  have main (s : ℕ) (hs : s < m) := ziskSystem_main N M hM prog hprog publics w accepts (hI s hs).1
  -- the last segment is the last
  have hlastI : (I (m - 1)).airval 0 = 1 :=
    (hlastIff _ (hI _ (by omega)).1).2 (by rw [(hI _ (by omega)).2]; omega)
  obtain ⟨f5, f6, f7⟩ := hfin _ (hI _ (by omega)).1 hlastI
  have rows : Rows N prog publics m I :=
    { spec := fun s hs => (main s hs).1
      publics := fun s hs => (main s hs).2.2
      seg := fun s hs => (hI s hs).2
      startPc := by
        obtain ⟨e2, -, -⟩ := h0 _ (hI 0 hm).1 (hI 0 hm).2
        rw [(main 0 hm).1.initialPc hN, e2]
      startC := by
        obtain ⟨-, e3, e4⟩ := h0 _ (hI 0 hm).1 (hI 0 hm).2
        intro k hk
        interval_cases k <;> simp [prevCVal, e3, e4]
      linkPc := by
        intro s hs
        obtain ⟨e2, -, -⟩ := hlink _ (hI s (by omega)).1 _ (hI (s + 1) hs).1
          (by rw [(hI s (by omega)).2, (hI (s + 1) hs).2])
        rw [(main (s + 1) hs).1.initialPc hN, e2, (main s (by omega)).1.nextPc hN]
      linkC := by
        intro s hs k hk
        obtain ⟨-, e3, e4⟩ := hlink _ (hI s (by omega)).1 _ (hI (s + 1) hs).1
          (by rw [(hI s (by omega)).2, (hI (s + 1) hs).2])
        have l0 := (main s (by omega)).1.lastC hN 0 (by norm_num)
        have l1 := (main s (by omega)).1.lastC hN 1 (by norm_num)
        interval_cases k
        · simpa [prevCVal, e3] using l0
        · simpa [prevCVal, e4] using l1
      endPc := by rw [← (main (m - 1) (by omega)).1.nextPc hN, f5]
      endC := by
        intro k hk
        have l := (main (m - 1) (by omega)).1.lastC hN k hk
        interval_cases k
        · rw [← l]; simpa using f6
        · rw [← l]; simpa using f7 }
  -- the memory: Main's accesses are those of the log
  obtain ⟨orderMem, hpermMem, hlog⟩ := ziskSystem_memLog N M hM prog hprog hp publics w accepts
    fun inst hinst i hi hs => by
      have := ziskSystem_mem_accessBounds hpM hN hN_max accepts inst hinst i hi hs
      exact ⟨by omega, this.2⟩
  have hpermA := (ziskSystem_memPermWords hpM hN hN_max accepts).trans (hpermMem.flatMap_right _)
  have hA : ∀ x, x ∈ (L.flatMap (Main.accesses N)).map toWords ↔
      ∃ s < m, ∃ j < N, x ∈ (rowAccesses N (I s) j).map toWords := by
    intro x
    simp only [List.mem_map, List.mem_flatMap, Main.accesses, List.mem_range]
    constructor
    · rintro ⟨y, ⟨inst, hinst, j, hj, hy⟩, rfl⟩
      exact ⟨_, hlt inst hinst, j, hj, y, huniqI inst hinst ▸ hy, rfl⟩
    · rintro ⟨s, hs, j, hj, y, hy, rfl⟩
      exact ⟨y, ⟨I s, (hI s hs).1, j, hj, hy⟩, rfl⟩
  -- Main's accesses are of 8 bytes, at byte addresses that are multiples of 8 below `2³²`
  have halign : ∀ s < m, ∀ j < N, ∀ x ∈ rowAccesses N (I s) j, x.addr % 8 = 0 ∧ x.addr < 2 ^ 32 :=
    fun s hs j hj x hx => ziskSystem_mainAccess_aligned hpM hN hN_max accepts _ (hI s hs).1 x
      (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hx⟩)
  have hwidth : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 8 :=
    fun s hs j hj y hy => ziskSystem_mainWidths accepts _ (hI s hs).1 j hj y hy
  obtain ⟨hrows, hpc, hc⟩ := run_of_rows rows hN hm hA hpermA hlog halign hwidth
  -- the state of step `t`, as row `t` reads it
  have hσ (t : ℕ) (ht : t < m * N) : (State.step prog)^[t] (State.boot : State p) =
      ⟨pcVal (I (t / N)) (t % N),
        limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
        ((State.step prog)^[t] (State.boot : State p)).mem⟩ := by
    obtain ⟨⟨hpc, -, -, hc, -⟩, -⟩ := hrows t ht
    ext <;> simp [hpc, hc]
  refine ⟨m * N, ?_, hpc, hc, ?_, ?_⟩
  · -- the run takes at most `MAX_STEPS` steps
    have := steps_le_max hN hN_max ((main (m - 1) (by omega)).1.segment hN)
    rw [(hI (m - 1) (by omega)).2] at this
    calc m * N = (m - 1) * N + N := by
          rcases m with _ | m
          · omega
          · simp [Nat.add_mul]
      _ ≤ MAX_STEPS := this
  · -- every step writes only the public outputs the public inputs hold
    intro t ht
    obtain ⟨hs, hl⟩ := hrows t ht
    obtain ⟨-, -, -, out, -⟩ := rows_step rows hN ht hs hl
    rw [hσ t ht]
    exact out
  · -- every public output is written, by the row that pulls it
    intro i hi
    obtain ⟨inst, hinst, j, hj, hext, hop, ha, hb⟩ :=
      ziskSystem_outputs_pulled N M hM prog hprog publics w accepts i hi
    have hs := hlt inst hinst
    have e := huniqI inst hinst
    set s := (inst.airval 1).val with hsdef
    obtain ⟨e1, e2⟩ := div_mod_of_lt (s := s) hj
    have hk : s * N + j < m * N :=
      calc s * N + j < s * N + N := by omega
        _ = (s + 1) * N := by ring
        _ ≤ m * N := Nat.mul_le_mul_right N hs
    refine ⟨s * N + j, hk, _, rfl, ?_⟩
    obtain ⟨hst, hl⟩ := hrows _ hk
    obtain ⟨-, -, -, -, hA', hB', -, -⟩ := rows_step rows hN hk hst hl
    have hpcσ := hst.1
    simp only [e1, e2] at hA' hB' hpcσ
    rw [← e] at hA' hB' hpcσ
    rw [← hpcσ]
    -- the row runs a `PUBOUT`, external
    obtain ⟨hv, hE, hO, -⟩ := (e ▸ rows.spec s hs : MainSpec N prog inst).reads j hj
    have hext' : (prog.at (pcVal inst j)).external = true := by
      by_contra h
      simp only [Bool.not_eq_true] at h
      rw [hE, h] at hext
      simp at hext
    have hop' : (prog.at (pcVal inst j)).op = OP_PUBOUT := by
      have hmod := hv.external hext'
      have : (prog.at (pcVal inst j)).op < 2 ^ 8 := lt_of_mem_modelledOps hmod
      rw [hO] at hop
      exact natCast_inj (by omega) (by simp [OP_PUBOUT]; omega) hop
    refine ⟨hext', hop', ?_, ?_⟩
    · rw [← hA', ha]
    · rw [← hA', ← hB', hb]

end Zisk
