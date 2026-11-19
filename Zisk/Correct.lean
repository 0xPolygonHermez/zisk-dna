import Zisk.MemoryBus

/-!
# What an accepted proof shows

Putting it together. The Main segments of an accepted proof, in order, are the rows of the run:
row `t` is row `t % N` of segment `t / N` (`Rows`). Their accesses of 8 bytes, with the words the
byte ops of MemAlignByte read and write for their accesses of one byte, are those of the Mem log
(`ziskSystem_memPerm`, `ziskSystem_memLog`). So by `loads_of_log`, with each row's accesses at
their words, its own and its byte ops', every load returns the run's memory, and by induction
every row is one step of the run from `BOOT_ADDR` (`run_of_rows`). So the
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

/-- The limbs of a word, as numbers. -/
theorem split_vals {W : ℕ} (hW : W < 2 ^ 64) :
    (split (p := p) W).1.val = W % 2 ^ 32 ∧ (split (p := p) W).2.val = W / 2 ^ 32 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  exact ⟨val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)⟩

/-- **A byte op read from a word.** If a byte op read the word `W`, its byte is byte `offset` of
`W`, and, if it wrote `W'`, the word with that byte replaced, it left `W'`. -/
theorem ByteOp.of_split {op : ByteOp p} (hv : op.Valid) {W : ℕ} (hW : W < 2 ^ 64)
    (hb : op.before = split W) :
    (op.write = false → op.byte = W / 256 ^ op.offset % 256) ∧
    (op.write = true → ∀ W' < 2 ^ 64,
      W' + W / 256 ^ op.offset % 256 * 256 ^ op.offset = W + op.byte * 256 ^ op.offset →
      op.after = split W') := by
  have hp := (Fact.out : 2 ^ 36 < p)
  obtain ⟨v1, v2⟩ := split_vals (p := p) hW
  have ho := hv.offset
  have hhalf : (op.half op.before).val = if op.offset / 4 = 0 then W % 2 ^ 32 else W / 2 ^ 32 := by
    simp only [ByteOp.half, hb]; split_ifs <;> assumption
  refine ⟨fun hr => ?_, fun hw W' hW' hrel => ?_⟩
  · rw [hv.read hr, hhalf]
    generalize op.offset = o at ho
    interval_cases o <;> simp only [Nat.reduceMod, Nat.reducePow, Nat.reduceDiv] <;> simp <;> omega
  · obtain ⟨hother, hlt, heq⟩ := hv.written hw
    have hb8 := hv.byte
    simp only [ByteOp.half, ByteOp.other, hb] at hlt heq hother
    rcases (show op.offset < 4 ∨ 4 ≤ op.offset by omega) with h4 | h4
    · -- the byte in the low limb
      have hq : op.offset / 4 = 0 := by omega
      simp only [hq, ite_true] at hlt heq hother
      rw [v1] at heq
      have hA : op.after.1.val = W' % 2 ^ 32 ∧ W' / 2 ^ 32 = W / 2 ^ 32 := by
        generalize op.offset = o at h4 heq hrel
        interval_cases o <;> simp only [Nat.reduceMod, Nat.reducePow] at heq hrel ⊢ <;>
          constructor <;> omega
      refine Prod.ext ?_ ?_
      · rw [← ZMod.natCast_zmod_val op.after.1, hA.1]; rfl
      · rw [hother]; simp only [split]; rw [hA.2]
    · -- the byte in the high limb
      have hq : op.offset / 4 ≠ 0 := by omega
      simp only [hq, ite_false] at hlt heq hother
      rw [v2] at heq
      have hA : op.after.2.val = W' / 2 ^ 32 ∧ W' % 2 ^ 32 = W % 2 ^ 32 := by
        generalize op.offset = o at h4 ho heq hrel
        interval_cases o <;> simp only [Nat.reduceMod, Nat.reducePow] at heq hrel ⊢ <;>
          constructor <;> omega
      refine Prod.ext ?_ ?_
      · rw [hother]; simp only [split]; rw [hA.2]
      · rw [← ZMod.natCast_zmod_val op.after.2, hA.1]; rfl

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

/-- The accesses of a row that are not of one byte. -/
def rowWordAccs (N : ℕ) (inst : Instance (ZMod p)) (j : ℕ) : List (MemAccess (ZMod p × ZMod p)) :=
  ((rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map Prod.fst

omit [Fact (2 ^ 36 < p)] in
/-- The accesses of a row with their widths: the load of `a`, of 8 bytes; the load of `b` and the
store of `c`, of their widths. -/
theorem mem_rowAccessesW {N : ℕ} {inst : Instance (ZMod p)} {j : ℕ}
    {y : MemAccess (ZMod p × ZMod p) × ZMod p} :
    y ∈ rowAccessesW N inst j ↔
      (aSrcMemVal inst j = 1 ∧
        y = (⟨false, (aOffsetVal inst j).val, memStepVal N inst j 0, (aVal inst j 0, aVal inst j 1)⟩,
          8)) ∨
      (bSrcMemVal inst j + bSrcIndVal inst j = 1 ∧
        y = (⟨false, (addr1Val inst j).val, memStepVal N inst j 1, (bVal inst j 0, bVal inst j 1)⟩,
          bytesBVal inst j)) ∨
      (storeMemVal inst j + storeIndVal inst j = 1 ∧
        y = (⟨true, (addr2Val inst j).val, memStepVal N inst j 2, (cVal inst j 0, cVal inst j 1)⟩,
          bytesCVal inst j)) := by
  simp only [rowAccessesW, List.mem_append]
  split_ifs <;> simp_all [or_assoc]

/-- **A row's loads.** If a row's accesses are of 8 bytes or of one, at addresses below `2³²`, and
its reads return the memory, its words as words and its bytes as bytes, its loads read it. -/
theorem loadsFrom_of_reads {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} {mem : ℕ → ℕ}
    (hr : RowReads prog inst j) (hmem : ∀ a, mem a < 256)
    (hw : ∀ y ∈ rowAccessesW N inst j, y.2 = 8 ∨ y.2 = 1)
    (hb : ∀ x ∈ rowAccesses N inst j, x.addr < 2 ^ 32)
    (hword : ∀ y ∈ rowAccessesW N inst j, y.2 = 8 → y.1.write = false →
      y.1.value = split (load8 mem y.1.addr))
    (hbyte : ∀ y ∈ rowAccessesW N inst j, y.2 = 1 → y.1.write = false →
      y.1.value = (((mem y.1.addr : ℕ) : ZMod p), 0)) :
    LoadsFrom mem inst j := by
  have hp := (Fact.out : 2 ^ 36 < p)
  obtain ⟨hv, -, -, -, hBM, -, -, -, -, hBI, -, hW, -⟩ := hr
  refine ⟨fun hA => ?_, fun hB => ?_, fun hI => ?_⟩
  · exact limbs_of_split (load8_lt hmem _)
      (hword _ (mem_rowAccessesW (N := N).2 (.inl ⟨hA, rfl⟩)) rfl rfl)
  · -- a direct load of `b`: not indirect, at `b_offset_imm0`, of 8 bytes
    have hm := flag_of_one (by omega) hB hBM
    have hind : (prog.at (pcVal inst j)).bSrcInd = false := by
      cases h' : (prog.at (pcVal inst j)).bSrcInd
      · rfl
      · simp [(hv.bInd h').2] at hm
    have hI0 : bSrcIndVal inst j = 0 := by rw [hBI, hind]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hB, hI0, add_zero]
    have e := hword _ (mem_rowAccessesW (N := N).2 (.inr (.inl ⟨hs, rfl⟩)))
      (by simp [bytesBVal, hI0]) rfl
    simp only [addr1Val, hI0, zero_mul, add_zero] at e
    exact limbs_of_split (load8_lt hmem _) e
  · -- an indirect load of `b`: of `ind_width` bytes, 8 or 1
    have hi := flag_of_one (by omega) hI hBI
    have hM0 : bSrcMemVal inst j = 0 := by rw [hBM, (hv.bInd hi).2]; simp
    have hs : bSrcMemVal inst j + bSrcIndVal inst j = 1 := by rw [hI, hM0, zero_add]
    have hy := mem_rowAccessesW (N := N) |>.2 (.inr (.inl ⟨hs, rfl⟩))
    have hx : (⟨false, (addr1Val inst j).val, memStepVal N inst j 1, (bVal inst j 0, bVal inst j 1)⟩ :
        MemAccess (ZMod p × ZMod p)) ∈ rowAccesses N inst j := List.mem_map.2 ⟨_, hy, rfl⟩
    have hbw : bytesBVal inst j = indWidthVal inst j := by simp [bytesBVal, hI]
    rcases hw _ hy with h8 | h1
    · simp only at h8
      have e := hword _ hy h8 rfl
      obtain ⟨b0, b1, hb'⟩ := limbs_of_split (load8_lt hmem _) e
      refine ⟨b0, b1, hb _ hx, ?_⟩
      rw [hb', ← hbw, h8, show ((8 : ZMod p)).val = 8 from val_natCast_of_lt (n := 8) (by omega)]
      rfl
    · simp only at h1
      have e := hbyte _ hy h1 rfl
      simp only [Prod.mk.injEq] at e
      have hm := hmem (addr1Val inst j).val
      refine ⟨?_, ?_, hb _ hx, ?_⟩
      · rw [e.1, val_natCast_of_lt (by omega)]; omega
      · rw [e.2]; simp
      · rw [← hbw, h1, e.1, e.2, limbs, val_natCast_of_lt (by omega), ZMod.val_one]
        simp [loadN]

omit [Fact (2 ^ 36 < p)] in
/-- **The store of a row**, of 8 bytes or of one, at an address below `2³²`: its bytes of `c` at
the address of its access, if it stores. -/
theorem store_eq {prog : Program} {inst : Instance (ZMod p)} {j : ℕ} (hp : 2 ^ 34 < p)
    (hr : RowReads prog inst j) (ha0 : (aVal inst j 0).val < 2 ^ 32)
    (hb : ∀ x ∈ rowAccesses N inst j, x.addr < 2 ^ 32) (mem : ℕ → ℕ) (c : ℕ) :
    (prog.at (pcVal inst j)).store (limbs (aVal inst j 0) (aVal inst j 1)) mem c =
      if storeMemVal inst j + storeIndVal inst j = 1 then
        storeN mem (addr2Val inst j).val c (bytesCVal inst j).val
      else mem := by
  obtain ⟨hv, -, -, -, -, hSM, -, -, hS, -, hSI, hW, ha1⟩ := hr
  have hy : storeMemVal inst j + storeIndVal inst j = 1 →
      ((⟨true, (addr2Val inst j).val, memStepVal N inst j 2, (cVal inst j 0, cVal inst j 1)⟩ :
        MemAccess (ZMod p × ZMod p)), bytesCVal inst j) ∈ rowAccessesW N inst j :=
    fun hs => mem_rowAccessesW (N := N) |>.2 (.inr (.inr ⟨hs, rfl⟩))
  have hx : storeMemVal inst j + storeIndVal inst j = 1 →
      (⟨true, (addr2Val inst j).val, memStepVal N inst j 2, (cVal inst j 0, cVal inst j 1)⟩ :
        MemAccess (ZMod p × ZMod p)) ∈ rowAccesses N inst j :=
    fun hs => List.mem_map.2 ⟨_, hy hs, rfl⟩
  cases hm : (prog.at (pcVal inst j)).storeMem
  · cases hi : (prog.at (pcVal inst j)).storeInd
    · -- no store
      have : storeMemVal inst j + storeIndVal inst j = 0 := by rw [hSM, hSI, hm, hi]; simp
      rw [this, ite_eq_right zero_ne_one]
      simp [Instr.store, hm, hi]
    · -- an indirect store, at `a + store_offset`, of `ind_width` bytes
      have hs : storeMemVal inst j + storeIndVal inst j = 1 := by rw [hSM, hSI, hm, hi]; simp
      have hI1 : storeIndVal inst j = 1 := by rw [hSI, hi]; simp
      have hwidth : (bytesCVal inst j).val = (prog.at (pcVal inst j)).indWidth := by
        simp only [bytesCVal, hI1, one_mul, sub_add_cancel, hW]
        have := hv.indWidth
        exact val_natCast_of_lt (by omega)
      have ha : limbs (aVal inst j 0) (aVal inst j 1) = (aVal inst j 0).val := by
        simp [limbs, ha1 (.inr hi)]
      have eaddr : indAddr (limbs (aVal inst j 0) (aVal inst j 1))
          (prog.at (pcVal inst j)).storeIndOffset = (addr2Val inst j).val := by
        rw [ha]
        refine indAddr_of_field hp ha0 hv.storeIndOffset (hb _ (hx hs)) ?_
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, addr2Val, hS, hI1, one_mul]
        simp [Instr.storeOffset0, hi]
      rw [ite_eq_left hs, hwidth]
      simp only [Instr.store, hm, hi, Bool.false_eq_true, ite_false, ite_true, eaddr]
  · -- a direct store, at `store_offset`, of 8 bytes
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
    have h8 : (bytesCVal inst j).val = 8 := by
      simp only [bytesCVal, hI0, zero_mul, zero_add]
      exact val_natCast_of_lt (n := 8) (by omega)
    rw [ite_eq_left hs, hoff, h8]
    simp [Instr.store, hm, store8]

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

/-- The row of a byte op: the row whose block of steps holds its step. -/
def opRow (op : ByteOp p) : ℕ := (op.step.val - 1) / 4

/-- **The run.** Let the Main segments of a proof, in order, be `rows`, and `O` valid byte ops.
Suppose every access of a row is of 8 bytes or of one; the word accesses are at multiples of 8
below `2³²`, and so are the words of the byte ops; every byte access is the access of a byte op,
and every byte op is one; and the word accesses with the words of the byte ops are, at the words
that hold them, those of a log from the start. Then every row starts from the step of the run it
is, and its loads read the memory; and after its `m · N` steps the run is at `END_PC_ADDR` with
`c = 0`. -/
theorem run_of_rows (rows : Rows N prog publics m I) (hN : 0 < N) (hm : 0 < m)
    (hT : m * N ≤ MAX_STEPS) (hp40 : 2 ^ 40 < p) {A R : List (MemAccess (ZMod p × ZMod p))} {O : List (ByteOp p)} (hO : ∀ op ∈ O, op.Valid)
    (hA : ∀ x, x ∈ A ↔ (∃ s < m, ∃ j < N, x ∈ (rowWordAccs N (I s) j).map toWords) ∨
      ∃ op ∈ O, x ∈ op.wordAccs.map toWords)
    (hperm : A.Perm R) (hlog : LogFrom (0, 0) none R)
    (hwidth : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 8 ∨ y.2 = 1)
    (hwalign : ∀ s < m, ∀ j < N, ∀ x ∈ rowWordAccs N (I s) j, x.addr % 8 = 0 ∧ x.addr < 2 ^ 32)
    (hoalign : ∀ op ∈ O, (op.addr * 8).val % 8 = 0 ∧ (op.addr * 8).val < 2 ^ 32)
    (hbyte : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 1 →
      ∃ op ∈ O, op.msg = accessMsgW y.1 1)
    (hop : ∀ op ∈ O, ∃ s < m, ∃ j < N, ∃ y ∈ rowAccessesW N (I s) j, y.2 = 1 ∧
      op.msg = accessMsgW y.1 1) :
    (∀ t < m * N, RowStarts N prog I t ∧
      LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N)) ∧
    ((State.step prog)^[m * N] (State.boot : State p)).pc = (END_PC_ADDR : ZMod p) ∧
    ((State.step prog)^[m * N] (State.boot : State p)).c = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hdiv (t : ℕ) (ht : t < m * N) : t / N < m :=
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
  have hrow (s j : ℕ) (hs : s < m) (hj : j < N) : s * N + j < m * N ∧
      (s * N + j) / N = s ∧ (s * N + j) % N = j := by
    obtain ⟨e1, e2⟩ := div_mod_of_lt (s := s) hj
    refine ⟨?_, e1, e2⟩
    calc s * N + j < s * N + N := by omega
      _ = (s + 1) * N := by ring
      _ ≤ m * N := Nat.mul_le_mul_right N hs
  -- row `t` makes its memory accesses at steps `1 + 4 t + k`
  have hstepVal (t : ℕ) (ht : t < m * N) (k : ℕ) :
      memStepVal N (I (t / N)) (t % N) k = 1 + 4 * t + k := by
    rw [memStepVal, rows.seg _ (hdiv t ht), Nat.div_add_mod']
  have hst (s j : ℕ) (hs : s < m) (hj : j < N) (k : ℕ) :
      memStepVal N (I s) j k = 1 + 4 * (s * N + j) + k := by
    obtain ⟨h1, e1, e2⟩ := hrow s j hs hj
    have := hstepVal _ h1 k
    rwa [e1, e2] at this
  have h12 : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := fun h => by
    have := natCast_inj (p := p) (m := 1) (n := 2) (by omega) (by omega)
      (by simpa [MEMORY_LOAD_OP, MEMORY_STORE_OP] using h)
    omega
  -- a byte access and its byte op: the same read or write, step and byte, at the op's word
  have opOf (s j : ℕ) (hs : s < m) (hj : j < N) (y : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW N (I s) j) (h1 : y.2 = 1) (op : ByteOp p) (hopO : op ∈ O)
      (hmsg : op.msg = accessMsgW y.1 1) :
      op.write = y.1.write ∧ op.step.val = y.1.step ∧
        y.1.addr = (op.addr * 8).val + op.offset ∧ y.1.value = ((op.byte : ZMod p), 0) ∧
        opRow op = s * N + j ∧
        ((y.1.step = 1 + 4 * (s * N + j) + 1 ∧ y.1.write = false) ∨
          (y.1.step = 1 + 4 * (s * N + j) + 2 ∧ y.1.write = true)) := by
    have hv := hO op hopO
    -- which access it is: the load of `b` or the store of `c`, not the load of `a`
    have hslot : (y.1.step = 1 + 4 * (s * N + j) + 1 ∧ y.1.write = false) ∨
        (y.1.step = 1 + 4 * (s * N + j) + 2 ∧ y.1.write = true) := by
      rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd h1 (by simpa using eight_ne_one)
      · exact .inl ⟨hst s j hs hj 1, rfl⟩
      · exact .inr ⟨hst s j hs hj 2, rfl⟩
    have hyst : y.1.step < 2 ^ 38 := by
      have := hrow s j hs hj
      simp only [MAX_STEPS, MAIN_STEP_BITS] at hT
      rcases hslot with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    have e0 := congrArg (·[0]?) hmsg
    have ea := congrArg (·[1]?) hmsg
    have es := congrArg (·[2]?) hmsg
    have eb := congrArg (·[4]?) hmsg
    have ez := congrArg (·[5]?) hmsg
    simp only [ByteOp.msg, accessMsgW, ByteOp.opCode] at e0 ea es eb ez
    simp at e0 ea es eb ez
    have hw : op.write = y.1.write := by
      cases h : op.write <;> cases h' : y.1.write <;> simp_all
    have hstep : op.step.val = y.1.step := by rw [es, val_natCast_of_lt (by omega)]
    have hK := hoalign op hopO
    have haddr : y.1.addr = (op.addr * 8).val + op.offset := by
      have hy' : y.1.addr < p := by
        rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ZMod.val_lt _
      refine (natCast_inj (p := p) hy' (by have := hv.offset; omega) ?_)
      rw [← ea]; push_cast; rw [ZMod.natCast_zmod_val]
    refine ⟨hw, hstep, haddr, Prod.ext eb.symm ez.symm, ?_, hslot⟩
    rw [opRow, hstep]
    rcases hslot with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  -- the memory of the run, and its words
  set mem : ℕ → ℕ → ℕ := fun t => ((State.step prog)^[t] (State.boot : State p)).mem with hmemdef
  -- the accesses of row `t`, at their words: its own of 8 bytes, and the words of its byte ops
  let acc : ℕ → List (MemAccess (ZMod p × ZMod p)) := fun t =>
    (rowWordAccs N (I (t / N)) (t % N)).map toWords ++
      ((O.filter fun op => opRow op = t).flatMap ByteOp.wordAccs).map toWords
  -- every byte op is in the row of the byte access it serves
  have opIn (op : ByteOp p) (hopO : op ∈ O) : ∃ s < m, ∃ j < N,
      ∃ y ∈ rowAccessesW N (I s) j, y.2 = 1 ∧ op.msg = accessMsgW y.1 1 ∧
        opRow op = s * N + j ∧ op.write = y.1.write ∧ op.step.val = y.1.step ∧
        y.1.addr = (op.addr * 8).val + op.offset ∧ y.1.value = ((op.byte : ZMod p), 0) ∧
        ((y.1.step = 1 + 4 * (s * N + j) + 1 ∧ y.1.write = false) ∨
          (y.1.step = 1 + 4 * (s * N + j) + 2 ∧ y.1.write = true)) := by
    obtain ⟨s, hs, j, hj, y, hy, h1, hmsg⟩ := hop op hopO
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := opOf s j hs hj y hy h1 op hopO hmsg
    exact ⟨s, hs, j, hj, y, hy, h1, hmsg, a5, a1, a2, a3, a4, a6⟩
  have hdm (s j : ℕ) (hs : s < m) (hj : j < N) (t : ℕ) (h : s * N + j = t) :
      t < m * N ∧ t / N = s ∧ t % N = j := by
    subst h; exact hrow s j hs hj
  -- the steps of a row's own word accesses, and whether they write
  have wordFacts (t : ℕ) (ht : t < m * N) (x : MemAccess (ZMod p × ZMod p))
      (hx : x ∈ rowWordAccs N (I (t / N)) (t % N)) :
      ((x.step = 1 + 4 * t ∨ x.step = 1 + 4 * t + 1) ∧ x.write = false) ∨
        (x.step = 1 + 4 * t + 2 ∧ x.write = true ∧
          ∀ y ∈ rowAccessesW N (I (t / N)) (t % N), y.1.step = x.step → y.2 ≠ 1) := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hy, hy1⟩ := List.mem_filter.1 hy
    simp only [decide_eq_true_eq] at hy1
    have h0 := hstepVal t ht 0
    have h1 := hstepVal t ht 1
    have h2 := hstepVal t ht 2
    rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hsel, rfl⟩
    · left; exact ⟨by simp only; omega, rfl⟩
    · left; exact ⟨by simp only; omega, rfl⟩
    · right
      refine ⟨by simp only; omega, rfl, fun y' hy' hs' => ?_⟩
      rcases mem_rowAccessesW.1 hy' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only at hs' ⊢
      · omega
      · omega
      · exact hy1
  -- the steps of a byte op of a row, and of its word accesses
  have opFacts (t : ℕ) (op : ByteOp p) (hopO : op ∈ O) (hrt : opRow op = t) :
      t < m * N ∧ ((op.step.val = 1 + 4 * t + 1 ∧ op.write = false) ∨
        (op.step.val = 1 + 4 * t + 2 ∧ op.write = true ∧
          ∃ y ∈ rowAccessesW N (I (t / N)) (t % N), y.2 = 1 ∧ y.1.step = op.step.val)) := by
    obtain ⟨s, hs, j, hj, y, hy, h1, -, hr, hw, hstp, -, -, hslot⟩ := opIn op hopO
    obtain ⟨ht, e1, e2⟩ := hdm s j hs hj t (hr.symm.trans hrt)
    rw [← hr, hrt] at hslot
    refine ⟨ht, ?_⟩
    rcases hslot with ⟨h, h'⟩ | ⟨h, h'⟩
    · left; exact ⟨hstp.trans h, hw.trans h'⟩
    · right; exact ⟨hstp.trans h, hw.trans h', y, by rw [e1, e2]; exact hy, h1, hstp.symm⟩
  have wordAccsFacts (op : ByteOp p) (hst : op.step.val < 2 ^ 38) :
      ∀ x ∈ op.wordAccs, x.addr = (op.addr * 8).val ∧
        ((x.write = false ∧ x.step = op.step.val ∧ x.value = op.before) ∨
          (x.write = true ∧ op.write = true ∧ x.step = op.step.val + 1 ∧ x.value = op.after)) := by
    intro x hx
    simp only [ByteOp.wordAccs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · cases hwr : op.write <;> simp [hwr] at hx
      subst hx
      refine ⟨rfl, .inr ⟨rfl, rfl, ?_, rfl⟩⟩
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
  have opStep (op : ByteOp p) (hopO : op ∈ O) : op.step.val < 2 ^ 38 := by
    obtain ⟨t, -, hrt⟩ : ∃ t, True ∧ opRow op = t := ⟨_, trivial, rfl⟩
    obtain ⟨ht, h⟩ := opFacts t op hopO hrt
    simp only [MAX_STEPS, MAIN_STEP_BITS] at hT
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  -- the log holds the accesses of the rows
  have hA' : ∀ x, x ∈ A ↔ ∃ t < m * N, x ∈ acc t := by
    intro x
    rw [hA]
    constructor
    · rintro (⟨s, hs, j, hj, hx⟩ | ⟨op, hopO, hx⟩)
      · obtain ⟨ht, e1, e2⟩ := hrow s j hs hj
        exact ⟨_, ht, List.mem_append_left _ (by rw [e1, e2]; exact hx)⟩
      · obtain ⟨ht, -⟩ := opFacts _ op hopO rfl
        refine ⟨_, ht, List.mem_append_right _ ?_⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        exact List.mem_map.2 ⟨z, List.mem_flatMap.2 ⟨op, List.mem_filter.2 ⟨hopO, by simp⟩, hz⟩,
          rfl⟩
    · rintro ⟨t, ht, hx⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨t / N, hdiv t ht, t % N, Nat.mod_lt t hN, hx⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨op, hop', hz⟩ := List.mem_flatMap.1 hz
        exact .inr ⟨op, (List.mem_filter.1 hop').1, List.mem_map.2 ⟨z, hz, rfl⟩⟩
  -- a row's accesses are at its steps, its reads before its writes
  have accFacts (t : ℕ) (ht : t < m * N) (x : MemAccess (ZMod p × ZMod p)) (hx : x ∈ acc t) :
      ((1 + 4 * t ≤ x.step ∧ x.step ≤ 1 + 4 * t + 1) ∧ x.write = false) ∨
        (x.step = 1 + 4 * t + 2 ∧ x.write = true ∧
          ∀ y ∈ rowAccessesW N (I (t / N)) (t % N), y.1.step = x.step → y.2 ≠ 1) ∨
        (x.step = 1 + 4 * t + 3 ∧ x.write = true) ∨
        (x.step = 1 + 4 * t + 2 ∧ x.write = false ∧
          ∃ y ∈ rowAccessesW N (I (t / N)) (t % N), y.2 = 1 ∧ y.1.step = x.step) := by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      rcases wordFacts t ht z hz with ⟨h, hw⟩ | ⟨h, hw, hno⟩
      · left; simp only [toWords]; exact ⟨by omega, hw⟩
      · right; left; simp only [toWords]; exact ⟨h, hw, hno⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨op, hop', hz⟩ := List.mem_flatMap.1 hz
      obtain ⟨hopO, hrt⟩ := List.mem_filter.1 hop'
      simp only [decide_eq_true_eq] at hrt
      obtain ⟨-, hf⟩ := opFacts t op hopO hrt
      obtain ⟨-, hz'⟩ := wordAccsFacts op (opStep op hopO) z hz
      simp only [toWords]
      rcases hz' with ⟨hw, hs, -⟩ | ⟨hw, hw', hs, -⟩
      · rcases hf with ⟨h, -⟩ | ⟨h, -, y, hy, h1, hy'⟩
        · left; exact ⟨by omega, hw⟩
        · right; right; right; exact ⟨by omega, hw, y, hy, h1, by omega⟩
      · rcases hf with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hw'] at h; simp at h
        · right; right; left; exact ⟨by omega, hw⟩
  have hwidth' (t : ℕ) (ht : t < m * N) := hwidth _ (hdiv t ht) _ (Nat.mod_lt t hN)
  have hreads' (t : ℕ) (ht : t < m * N) : RowReads prog (I (t / N)) (t % N) :=
    (rows.spec _ (hdiv t ht)).reads _ (Nat.mod_lt t hN)
  -- the byte op of a byte access of row `t`
  have opAt (t : ℕ) (ht : t < m * N) (y : MemAccess (ZMod p × ZMod p) × ZMod p)
      (hy : y ∈ rowAccessesW N (I (t / N)) (t % N)) (h1 : y.2 = 1) :
      ∃ op ∈ O, opRow op = t ∧ op.write = y.1.write ∧ op.step.val = y.1.step ∧
        y.1.addr = (op.addr * 8).val + op.offset ∧ y.1.value = ((op.byte : ZMod p), 0) := by
    obtain ⟨op, hopO, hmsg⟩ := hbyte _ (hdiv t ht) _ (Nat.mod_lt t hN) y hy h1
    obtain ⟨hw, hstp, haddr, hval, hrt, -⟩ :=
      opOf _ _ (hdiv t ht) (Nat.mod_lt t hN) y hy h1 op hopO hmsg
    rw [Nat.div_add_mod'] at hrt
    exact ⟨op, hopO, hrt, hw, hstp, haddr, hval⟩
  -- a row's accesses are at addresses below `2³²`
  have rowBounds (t : ℕ) (ht : t < m * N) :
      ∀ x ∈ rowAccesses N (I (t / N)) (t % N), x.addr < 2 ^ 32 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases hwidth' t ht y hy with h8 | h1
    · exact (hwalign _ (hdiv t ht) _ (Nat.mod_lt t hN) y.1
        (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simp [h8, eight_ne_one]⟩, rfl⟩)).2
    · obtain ⟨op, hopO, -, -, -, haddr, -⟩ := opAt t ht y hy h1
      obtain ⟨hK8, hK⟩ := hoalign op hopO
      have := (hO op hopO).offset
      rw [haddr]; omega
  -- the word an op reads, at its word address
  have opRead (t : ℕ) (op : ByteOp p) (hopO : op ∈ O) (hrt : opRow op = t) :
      toWords ⟨false, (op.addr * 8).val, op.step.val, op.before⟩ ∈ acc t :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2
      ⟨op, List.mem_filter.2 ⟨hopO, by simp [hrt]⟩, by simp [ByteOp.wordAccs]⟩))
  -- a row's loads read the memory, if its accesses' reads, at their words, do
  have rowLoads (t : ℕ) (ht : t < m * N) (hmemB : ∀ a, mem t a < 256)
      (h : ∀ y ∈ acc t, y.write = false → y.value = split (load8 (mem t) (8 * y.addr))) :
      LoadsFrom (mem t) (I (t / N)) (t % N) := by
    refine loadsFrom_of_reads (hreads' t ht) hmemB (hwidth' t ht) (rowBounds t ht) ?_ ?_
    · -- a word: its read, at its word
      intro y hy h8 hr
      have hx : y.1 ∈ rowWordAccs N (I (t / N)) (t % N) :=
        List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simp [h8, eight_ne_one]⟩, rfl⟩
      have := h (toWords y.1) (List.mem_append_left _ (List.mem_map_of_mem hx)) hr
      have hal := (hwalign _ (hdiv t ht) _ (Nat.mod_lt t hN) _ hx).1
      simpa [toWords, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal)] using this
    · -- a byte: the byte of the word its op reads
      intro y hy h1 hr
      obtain ⟨op, hopO, hrt, hw, -, haddr, hval⟩ := opAt t ht y hy h1
      have hb := h _ (opRead t op hopO hrt) rfl
      obtain ⟨hK8, -⟩ := hoalign op hopO
      simp only [toWords] at hb
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hK8)] at hb
      have hbyte' := (ByteOp.of_split (hO op hopO) (load8_lt hmemB _) hb).1 (hw.trans hr)
      rw [hval, haddr, hbyte', load8_byte hmemB _ (hO op hopO).offset]
  -- the first row starts from the start of the run
  have start : RowStarts N prog I 0 := by
    simp [RowStarts, rows.startPc, rows.startC 0 (by norm_num), rows.startC 1 (by norm_num),
      State.boot, limbs]
  -- the rows up to `t` start from their steps, if the reads before `t` read the memory
  have starts (t : ℕ) (ht : t < m * N)
      (hreads : ∀ t' < t, ∀ y ∈ acc t', y.write = false →
        y.value = split (load8 (mem t') (8 * y.addr))) :
      RowStarts N prog I t := by
    induction t with
    | zero => exact start
    | succ t ih =>
      have hs := ih (by omega) fun t' ht' => hreads t' (by omega)
      exact rows_next rows hN ht hs (rowLoads t (by omega) hs.2.2.2.2 (hreads t (by omega)))
  -- every read of the accesses reads the memory, word by word
  have hloads := loads_of_log split (0, 0) 4 1 (m * N) (fun t a => load8 (mem t) (8 * a)) acc hA'
    hperm hlog
    (by
      intro t ht x hx
      rcases accFacts t ht x hx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
    (by
      intro t ht x hx y hy hyr hxw
      rcases accFacts t ht y hy with hy' | hy' | hy' | hy'
      · rcases accFacts t ht x hx with hx' | hx' | hx' | hx'
        · simp [hx'.2] at hxw
        · have := hy'.1.2; have := hx'.1; omega
        · have := hy'.1.2; have := hx'.1; omega
        · simp [hx'.2.1] at hxw
      · simp [hy'.2.1] at hyr
      · simp [hy'.2] at hyr
      · obtain ⟨hys, -, z, hz, hz1, hzs⟩ := hy'
        rcases accFacts t ht x hx with hx' | hx' | hx' | hx'
        · simp [hx'.2] at hxw
        · exact absurd hz1 (hx'.2.2 z hz (by omega))
        · have := hx'.1; omega
        · simp [hx'.2.1] at hxw)
    (by intro a; simp [split, State.boot, load8, loadN, hmemdef])
    (by
      intro t ht hreads
      have hs := starts t ht fun t' ht' => hreads t' (by omega)
      have hmemB := hs.2.2.2.2
      obtain ⟨c0, c1, e, -, -, -, xa0, -⟩ :=
        rows_step rows hN ht hs (rowLoads t ht hmemB (hreads t le_rfl))
      rw [store_eq (lt_trans (by norm_num) hp) (hreads' t ht) xa0 (rowBounds t ht)] at e
      have hc : limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1) < 2 ^ 64 := by
        unfold limbs; omega
      -- the store of `c`, with its width
      have hyc (hs : storeMemVal (I (t / N)) (t % N) + storeIndVal (I (t / N)) (t % N) = 1) :
          ((⟨true, (addr2Val (I (t / N)) (t % N)).val, memStepVal N (I (t / N)) (t % N) 2,
            (cVal (I (t / N)) (t % N) 0, cVal (I (t / N)) (t % N) 1)⟩ :
              MemAccess (ZMod p × ZMod p)), bytesCVal (I (t / N)) (t % N)) ∈
            rowAccessesW N (I (t / N)) (t % N) :=
        mem_rowAccessesW (N := N) |>.2 (.inr (.inr ⟨hs, rfl⟩))
      have hm1 : (mem (t + 1)) = if storeMemVal (I (t / N)) (t % N) +
          storeIndVal (I (t / N)) (t % N) = 1 then
            storeN (mem t) (addr2Val (I (t / N)) (t % N)).val
              (limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1))
              (bytesCVal (I (t / N)) (t % N)).val
          else mem t := by
        simp only [hmemdef, e]
      constructor
      · -- a word the row does not write keeps its bytes
        intro a hno
        simp only [hm1]
        split_ifs with hsel
        · rcases hwidth' t ht _ (hyc hsel) with h8 | h1
          · -- a word store: at its word, which is not `a`
            simp only at h8
            have hx : (⟨true, (addr2Val (I (t / N)) (t % N)).val, memStepVal N (I (t / N)) (t % N) 2,
                (cVal (I (t / N)) (t % N) 0, cVal (I (t / N)) (t % N) 1)⟩ :
                  MemAccess (ZMod p × ZMod p)) ∈ rowWordAccs N (I (t / N)) (t % N) :=
              List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hyc hsel, by simp [h8, eight_ne_one]⟩, rfl⟩
            have hne := hno _ (List.mem_append_left _ (List.mem_map_of_mem hx)) rfl
            have hal := hwalign _ (hdiv t ht) _ (Nat.mod_lt t hN) _ hx
            simp only [toWords] at hne hal
            rw [h8, show ((8 : ZMod p)).val = 8 from val_natCast_of_lt (n := 8) (by omega)]
            exact load8_storeN_of_disjoint _ _ (by omega)
          · -- a byte store: in the word of its op, which is not `a`
            simp only at h1
            obtain ⟨op, hopO, hrt, hw, -, haddr, -⟩ := opAt t ht _ (hyc hsel) h1
            obtain ⟨hK8, -⟩ := hoalign op hopO
            have hwr : toWords ⟨true, (op.addr * 8).val, (op.step + 1).val, op.after⟩ ∈ acc t :=
              List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2
                ⟨op, List.mem_filter.2 ⟨hopO, by simp [hrt]⟩, by simp [ByteOp.wordAccs, hw]⟩))
            have hne := hno _ hwr rfl
            have ho := (hO op hopO).offset
            simp only [toWords] at hne haddr
            rw [h1, ZMod.val_one, haddr]
            exact load8_storeN_of_disjoint _ _ (by omega)
        · rfl
      · -- what the row writes: its word, or its byte in its op's word
        intro x hx hxw
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
          obtain ⟨hy, hy1⟩ := List.mem_filter.1 hy
          simp only [decide_eq_true_eq] at hy1
          rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hsel, rfl⟩
          · simp [toWords] at hxw
          · simp [toWords] at hxw
          · have h8 := (hwidth' t ht _ (hyc hsel)).resolve_right hy1
            simp only at h8
            have hal := (hwalign _ (hdiv t ht) _ (Nat.mod_lt t hN) _ hz).1
            simp only [toWords] at hal ⊢
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal), hm1, ite_eq_left hsel, h8,
              show ((8 : ZMod p)).val = 8 from val_natCast_of_lt (n := 8) (by omega)]
            rw [show storeN (mem t) _ _ 8 = store8 (mem t) _ _ from rfl,
              load8_store8_self _ _ hc]
            exact split_limbs c0
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
          obtain ⟨op, hop', hz⟩ := List.mem_flatMap.1 hz
          obtain ⟨hopO, hrt⟩ := List.mem_filter.1 hop'
          simp only [decide_eq_true_eq] at hrt
          obtain ⟨hza, hz'⟩ := wordAccsFacts op (opStep op hopO) z hz
          rcases hz' with ⟨hw, -⟩ | ⟨-, hopw, -, hzv⟩
          · simp [toWords, hw] at hxw
          · -- the op is the store of the row's byte
            obtain ⟨sr, hsr, jr, hjr, y, hy, h1, -, hr, hw, -, haddr, hval, -⟩ := opIn op hopO
            obtain ⟨-, e1, e2⟩ := hdm sr jr hsr hjr t (hr.symm.trans hrt)
            rw [← e1, ← e2] at hy
            -- its access is the row's store of `c`, of one byte
            have hyw : y.1.write = true := hw.symm.trans hopw
            rcases mem_rowAccessesW.1 hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hsel, rfl⟩
            · simp at hyw
            · simp at hyw
            simp only at h1 haddr hval
            obtain ⟨hK8, -⟩ := hoalign op hopO
            have hb8 := (hO op hopO).byte
            have ho := (hO op hopO).offset
            -- the word it read, and the byte it wrote
            have hbefore := hreads t le_rfl _ (opRead t op hopO hrt) rfl
            simp only [toWords] at hbefore
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hK8)] at hbefore
            have hcv : limbs (cVal (I (t / N)) (t % N) 0) (cVal (I (t / N)) (t % N) 1) = op.byte := by
              simp only [Prod.mk.injEq] at hval
              rw [limbs, hval.1, hval.2, val_natCast_of_lt (by omega), ZMod.val_zero]; ring
            have hW' := load8_storeN_byte hmemB ((op.addr * 8).val) ho hb8
            have hafter := (ByteOp.of_split (hO op hopO) (load8_lt hmemB _) hbefore).2 hopw _
              (load8_lt (fun x => storeN_lt hmemB _ _ _ x) _) hW'
            simp only [toWords, hza, hzv]
            rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hK8), hm1, ite_eq_left hsel, h1,
              ZMod.val_one, haddr, hcv, ← hafter]
    )
  -- so every row starts from its step, and reads the memory
  have all : ∀ t < m * N, RowStarts N prog I t ∧
      LoadsFrom ((State.step prog)^[t] (State.boot : State p)).mem (I (t / N)) (t % N) := by
    intro t ht
    have hs := starts t ht fun t' ht' => hloads t' (by omega)
    exact ⟨hs, rowLoads t ht hs.2.2.2.2 (hloads t ht)⟩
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
instance, over a field `p > 2⁴⁰` with `M · 2³⁸ + 2³⁴ < p` (so that Mem's region checks bound its
addresses), then the run of the program from `BOOT_ADDR`, with `c = 0` and an
empty memory, is at `END_PC_ADDR` with `c = 0` after `n ≤ MAX_STEPS` steps; every `PUBOUT` on the
way writes, to an index below `NUM_PUBLIC_OUTPUTS`, the public output of that index; and every
public output is written, at some step before `n`. This holds however many segments the prover
used. -/
theorem ziskSystem_run (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) (hp : 2 ^ 40 < p)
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
  -- the run takes at most `MAX_STEPS` steps
  have hT : m * N ≤ MAX_STEPS := by
    have := steps_le_max hN hN_max ((main (m - 1) (by omega)).1.segment hN)
    rw [(hI (m - 1) (by omega)).2] at this
    calc m * N = (m - 1) * N + N := by
          rcases m with _ | m
          · omega
          · simp [Nat.add_mul]
      _ ≤ MAX_STEPS := this
  -- the byte ops of the proof, and how they share the memory bus with Main and Mem
  obtain ⟨O, hO, hpush, hpull⟩ := ziskSystem_byteOps accepts
  obtain ⟨hbytes, -⟩ := ziskSystem_memSplit accepts hpush hpull
  -- the memory: the word accesses are those of the log
  obtain ⟨orderMem, hpermMem, hlog⟩ := ziskSystem_memLog N M hM prog hprog hp publics w accepts
    fun inst hinst i hi hs => by
      have := ziskSystem_mem_accessBounds hp hpM hN hN_max accepts inst hinst i hi hs
      exact ⟨by omega, this.2⟩
  have hpermA := (ziskSystem_memPermWords hp hpM hN hN_max accepts hpush hpull).trans
    (hpermMem.flatMap_right _)
  have hA : ∀ x, x ∈ (L.flatMap (Main.wordAccs N) ++ O.flatMap ByteOp.wordAccs).map toWords ↔
      (∃ s < m, ∃ j < N, x ∈ (rowWordAccs N (I s) j).map toWords) ∨
        ∃ op ∈ O, x ∈ op.wordAccs.map toWords := by
    intro x
    simp only [List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap,
      Main.wordAccs, List.mem_range, rowWordAccs]
    constructor
    · rintro (⟨inst, hinst, j, hj, hx⟩ | ⟨op, hop, hx⟩)
      · exact .inl ⟨_, hlt inst hinst, j, hj, huniqI inst hinst ▸ hx⟩
      · exact .inr ⟨op, hop, hx⟩
    · rintro (⟨s, hs, j, hj, hx⟩ | ⟨op, hop, hx⟩)
      · exact .inl ⟨I s, (hI s hs).1, j, hj, hx⟩
      · exact .inr ⟨op, hop, hx⟩
  have halignAll := ziskSystem_wordAccess_aligned hp hpM hN hN_max accepts hpush hpull
  have hwalign : ∀ s < m, ∀ j < N, ∀ x ∈ rowWordAccs N (I s) j,
      x.addr % 8 = 0 ∧ x.addr < 2 ^ 32 :=
    fun s hs j hj x hx => halignAll x (List.mem_append_left _ (List.mem_flatMap.2
      ⟨I s, (hI s hs).1, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hx⟩⟩))
  have hoalign : ∀ op ∈ O, (op.addr * 8).val % 8 = 0 ∧ (op.addr * 8).val < 2 ^ 32 :=
    fun op hop => halignAll ⟨false, (op.addr * 8).val, op.step.val, op.before⟩
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨op, hop, by simp [ByteOp.wordAccs]⟩))
  have hwidth : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 8 ∨ y.2 = 1 :=
    fun s hs j hj y hy => ziskSystem_mainWidths accepts _ (hI s hs).1 j hj y hy
  have hbyte : ∀ s < m, ∀ j < N, ∀ y ∈ rowAccessesW N (I s) j, y.2 = 1 →
      ∃ op ∈ O, op.msg = accessMsgW y.1 1 := by
    intro s hs j hj y hy h1
    have hm : accessMsgW y.1 y.2 ∈ L.flatMap (Main.byteMsgs N) :=
      List.mem_flatMap.2 ⟨I s, (hI s hs).1, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
        List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simp [h1]⟩, rfl⟩⟩⟩
    obtain ⟨op, hop, e⟩ := List.mem_map.1 (hbytes.subset hm)
    exact ⟨op, hop, by rw [e, h1]⟩
  have hop : ∀ op ∈ O, ∃ s < m, ∃ j < N, ∃ y ∈ rowAccessesW N (I s) j, y.2 = 1 ∧
      op.msg = accessMsgW y.1 1 := by
    intro op hop
    obtain ⟨inst, hinst, hm⟩ := List.mem_flatMap.1 (hbytes.symm.subset (List.mem_map_of_mem hop))
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    obtain ⟨hy, h1⟩ := List.mem_filter.1 hy
    simp only [decide_eq_true_eq] at h1
    refine ⟨_, hlt inst hinst, j, List.mem_range.1 hj, y, huniqI inst hinst ▸ hy, h1, ?_⟩
    rw [← e, h1]
  obtain ⟨hrows, hpc, hc⟩ := run_of_rows rows hN hm hT hp hO hA hpermA hlog hwidth hwalign
    hoalign hbyte hop
  -- the state of step `t`, as row `t` reads it
  have hσ (t : ℕ) (ht : t < m * N) : (State.step prog)^[t] (State.boot : State p) =
      ⟨pcVal (I (t / N)) (t % N),
        limbs (prevCVal (I (t / N)) (t % N) 0) (prevCVal (I (t / N)) (t % N) 1),
        ((State.step prog)^[t] (State.boot : State p)).mem⟩ := by
    obtain ⟨⟨hpc, -, -, hc, -⟩, -⟩ := hrows t ht
    ext <;> simp [hpc, hc]
  refine ⟨m * N, hT, hpc, hc, ?_, ?_⟩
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
