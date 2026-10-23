import Mathlib.Algebra.BigOperators.Fin
import Zisk.Segments

/-!
# The memory bus

Main assumes its loads and stores on the memory bus, and Mem proves its log there. The bus carries
no predicate: counting does the work. On a balanced bus, the accesses Main makes and the accesses
Mem holds are the same, up to order (`ziskSystem_memPerm`).

An access travels as the message `[op, addr, step, ...value]` (`accessMsg`), and is read back from
it (`msgAccess`) when its address and step are below `p`.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- The message of an access on the memory bus: `[op, addr, step, ...value]`. -/
def accessMsg (x : MemAccess (ZMod p × ZMod p)) : Array (ZMod p) :=
  #[if x.write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p), (x.addr : ZMod p),
    (x.step : ZMod p), x.value.1, x.value.2]

/-- An access, read back from its message. -/
def msgAccess (m : Array (ZMod p)) : MemAccess (ZMod p × ZMod p) :=
  ⟨decide (m[0]! = (MEMORY_STORE_OP : ZMod p)), m[1]!.val, m[2]!.val, (m[3]!, m[4]!)⟩

/-- An access whose address and step are below `p` is read back from its message. -/
theorem msgAccess_accessMsg {x : MemAccess (ZMod p × ZMod p)} (ha : x.addr < p) (hs : x.step < p) :
    msgAccess (accessMsg x) = x := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h12 : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := fun h => by
    have := natCast_inj (p := p) (by simp [MEMORY_LOAD_OP]; omega)
      (by simp [MEMORY_STORE_OP]; omega) h
    simp [MEMORY_LOAD_OP, MEMORY_STORE_OP] at this
  obtain ⟨wr, a, s, v0, v1⟩ := x
  cases wr <;> simp_all [msgAccess, accessMsg, Nat.mod_eq_of_lt]

/-! ## Main's accesses -/

namespace Main

/-- The memory step of the `k`-th access of row `i`, `main_step_to_mem_step(STEP, k)`, as a
number: `RESERVED_MEM_STEPS + MAX_MEM_STEPS_PER_MAIN_STEP * STEP + k`. -/
def memStepVal (N : ℕ) (inst : Instance (ZMod p)) (i k : ℕ) : ℕ :=
  1 + 4 * ((inst.airval 1).val * N + i) + k

/-- The memory accesses of row `i`, those it makes: the load of `a`, the load of `b` and the store
of `c`. -/
def rowAccesses (N : ℕ) (inst : Instance (ZMod p)) (i : ℕ) : List (MemAccess (ZMod p × ZMod p)) :=
  (if aSrcMemVal inst i = 1 then
    [⟨false, (aOffsetVal inst i).val, memStepVal N inst i 0, (aVal inst i 0, aVal inst i 1)⟩]
  else []) ++
  (if bSrcMemVal inst i = 1 then
    [⟨false, (bOffsetVal inst i).val, memStepVal N inst i 1, (bVal inst i 0, bVal inst i 1)⟩]
  else []) ++
  (if storeMemVal inst i = 1 then
    [⟨true, (storeOffsetVal inst i).val, memStepVal N inst i 2, (cVal inst i 0, cVal inst i 1)⟩]
  else [])

/-- The memory accesses of an instance, row by row. -/
def accesses (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  (List.range N).flatMap (rowAccesses N inst)

end Main

section
variable {N : ℕ} {inst : Instance (ZMod p)}
open Main

omit [Fact (2 ^ 36 < p)] in
/-- The row terms of Main. -/
theorem mainAir_rowTerms :
    (mainAir N).rowTerms = [rangeCheck segmentNumber 0 (MAX_STEPS / N - 1), assumeOp, readRom,
      loadA N, loadB N, storeC N] := by
  simp [Air.rowTerms, mainAir, assumeOp, readRom, loadA, loadB, storeC, pullStart, pushEnd]

omit [Fact (2 ^ 36 < p)] in
/-- What the `k`-th memory step reads on row `i`. -/
theorem eval_memStep {i : ℕ} (hi : i < N) (k : ℕ) :
    (Mem.mainStepToMemStep (step N) k).eval ((mainAir N).env inst) i =
      (memStepVal N inst i k : ZMod p) := by
  rw [Mem.mainStepToMemStep, Expr.eval_add', Expr.eval_add', Expr.eval_mul', eval_step hi]
  simp [memStepVal, stepVal, RESERVED_MEM_STEPS, MAX_MEM_STEPS_PER_MAIN_STEP]

/-- On one row, Main pulls its accesses from the memory bus, and pushes nothing there. -/
theorem mainAir_countP_row_memory (hc : (mainAir N).ConstraintsHold inst) {i : ℕ} (hi : i < N)
    (m : Array (ZMod p)) :
    ((mainAir N).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) =
      ((rowAccesses N inst i).map accessMsg).count m ∧
    ((mainAir N).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (mainAir N).N := hi
  have one_ne := one_ne_neg_one (p := p) (by omega)
  have bA := eval_bool hc (x := aSrcMem) (by simp [mainAir]) hi
  have bB := eval_bool hc (x := bSrcMem) (by simp [mainAir]) hi
  have bC := eval_bool hc (x := storeMem) (by simp [mainAir]) hi
  simp only [aSrcMem, bSrcMem, storeMem, Air.eval_witness_cur _ _ hi'] at bA bB bC
  have eA : (loadA N).eval ((mainAir N).env inst) i = ⟨MEMORY_ID, -aSrcMemVal inst i,
      accessMsg ⟨false, (aOffsetVal inst i).val, memStepVal N inst i 0,
        (aVal inst i 0, aVal inst i 1)⟩⟩ := by
    simp [BusTerm.eval, loadA, BusKind.sign, accessMsg, eval_memStep hi, aSrcMem, aImm, Main.a,
      aSrcMemVal, aOffsetVal, aVal, Air.eval_witness_cur _ _ hi']
  have eB : (loadB N).eval ((mainAir N).env inst) i = ⟨MEMORY_ID, -bSrcMemVal inst i,
      accessMsg ⟨false, (bOffsetVal inst i).val, memStepVal N inst i 1,
        (bVal inst i 0, bVal inst i 1)⟩⟩ := by
    simp [BusTerm.eval, loadB, BusKind.sign, accessMsg, eval_memStep hi, bSrcMem, bImm, Main.b,
      bSrcMemVal, bOffsetVal, bVal, Air.eval_witness_cur _ _ hi']
  have eC : (storeC N).eval ((mainAir N).env inst) i = ⟨MEMORY_ID, -storeMemVal inst i,
      accessMsg ⟨true, (storeOffsetVal inst i).val, memStepVal N inst i 2,
        (cVal inst i 0, cVal inst i 1)⟩⟩ := by
    simp [BusTerm.eval, storeC, BusKind.sign, accessMsg, eval_memStep hi, storeMem, storeOffset,
      Main.c, storeMemVal, storeOffsetVal, cVal, Air.eval_witness_cur _ _ hi']
  rw [Air.rowInteractions, mainAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eA, eB, eC]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rcases bA with hA | hA <;> rcases bB with hB | hB <;> rcases bC with hC | hC <;>
    simp [rowAccesses, aSrcMemVal, bSrcMemVal, storeMemVal, hA, hB, hC, List.countP_cons,
      List.count_cons, BusTerm.eval, assumeOp, readRom, hr, one_ne.symm, MEMORY_ID,
      OPERATION_BUS_ID, ROM_BUS_ID]

omit [Fact (2 ^ 36 < p)] in
/-- Main's interactions once per instance are on its continuation bus. -/
theorem mainAir_countP_instance_memory (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_ID) :
    ((mainAir N).instanceInteractions inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have := hq x hqx
  simp [Air.instanceInteractions, Air.instanceTerms, mainAir, assumeOp, readRom, loadA, loadB,
    storeC, pullStart, pushEnd] at hx
  rcases hx with rfl | rfl <;> simp [BusTerm.eval, MEMORY_ID, MAIN_CONTINUATION_ID] at this

/-- An instance of Main pulls its accesses from the memory bus, and pushes nothing there. -/
theorem mainAir_countP_memory (hc : (mainAir N).ConstraintsHold inst) (m : Array (ZMod p)) :
    ((mainAir N).interactions inst).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) =
      ((accesses N inst).map accessMsg).count m ∧
    ((mainAir N).interactions inst).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) = 0 := by
  rw [Air.interactions, List.countP_append, List.countP_append,
    mainAir_countP_instance_memory _ (by simp_all), mainAir_countP_instance_memory _ (by simp_all),
    List.countP_flatMap, List.countP_flatMap, accesses, List.map_flatMap, List.count_flatMap]
  constructor
  · simp only [add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (mainAir_countP_row_memory hc (List.mem_range.1 hi) m).1
  · simp only [add_zero]
    apply List.sum_eq_zero
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact (mainAir_countP_row_memory hc (List.mem_range.1 hi) m).2

end

/-! ## Mem's accesses -/

section
variable {M : ℕ} {inst : Instance (ZMod p)}

/-- The row terms of Mem. -/
theorem memAir_rowTerms :
    (memAir M).rowTerms = [rangeCheck Mem.lInc 0 (2 ^ 22 - 1), rangeCheck Mem.hInc 0 (2 ^ 16 - 1),
      Mem.proveAccess] := by
  simp [Air.rowTerms, memAir, Mem.proveAccess, Mem.pullStart, Mem.pushEnd]

/-- On one row, Mem pushes its access, if it is selected, to the memory bus, and pulls nothing
there. -/
theorem memAir_countP_row_memory (hc : (memAir M).ConstraintsHold inst) {i : ℕ} (hi : i < M)
    (m : Array (ZMod p)) :
    ((memAir M).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) =
      (if inst.witness 6 i = 1 ∧ accessMsg (Mem.access inst i) = m then 1 else 0) ∧
    ((memAir M).rowInteractions inst i).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have hi' : i < (memAir M).N := hi
  have one_ne := one_ne_neg_one (p := p) (by omega)
  have bool (x : Expr) (hx : Mem.boolean x ∈ (memAir M).constraints) :
      x.eval ((memAir M).env inst) i = 0 ∨ x.eval ((memAir M).env inst) i = 1 := by
    have e := hc _ hx i hi'
    simp only [Mem.boolean, Expr.eval_sub', Expr.eval_mul', Expr.eval_const, Int.cast_one,
      Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have bS := bool Mem.isAccess (by simp [memAir])
  have bW := bool Mem.wr (by simp [memAir])
  simp only [Mem.isAccess, Mem.wr, Air.eval_witness_cur _ _ hi'] at bS bW
  have eP : Mem.proveAccess.eval ((memAir M).env inst) i =
      ⟨MEMORY_ID, inst.witness 6 i, accessMsg (Mem.access inst i)⟩ := by
    rcases bW with hw | hw <;>
      simp [BusTerm.eval, Mem.proveAccess, BusKind.sign, accessMsg, Mem.access, Mem.memOp, Mem.wr,
        Mem.isAccess, Mem.value, Mem.eval_addr hi, Mem.eval_stepExpr hi, hw,
        Air.eval_witness_cur _ _ hi', MEMORY_STORE_OP, MEMORY_LOAD_OP, one_add_one_eq_two]
  have hr := rangeBusId_ne_of_lt (show (10 : ℕ) < RANGE_BUS_ID_BASE by decide)
  rw [Air.rowInteractions, memAir_rowTerms]
  simp only [List.map_cons, List.map_nil, eP]
  rcases bS with hs | hs <;> simp [List.countP_cons, BusTerm.eval, hr, hs, one_ne, MEMORY_ID]

omit [Fact (2 ^ 36 < p)] in
/-- Mem's interactions once per instance are on its continuation bus. -/
theorem memAir_countP_instance_memory (q : Interaction (ZMod p) → Bool)
    (hq : ∀ x, q x = true → x.busId = MEMORY_ID) :
    ((memAir M).instanceInteractions inst).countP q = 0 := by
  rw [List.countP_eq_zero]
  intro x hx hqx
  have := hq x hqx
  simp [Air.instanceInteractions, Air.instanceTerms, memAir, Mem.proveAccess, Mem.pullStart,
    Mem.pushEnd] at hx
  rcases hx with rfl | rfl <;> simp [BusTerm.eval, MEMORY_ID, MEMORY_CONTINUATION_ID] at this

/-- An instance of Mem pushes its accesses to the memory bus, and pulls nothing there. -/
theorem memAir_countP_memory (hc : (memAir M).ConstraintsHold inst) (m : Array (ZMod p)) :
    ((memAir M).interactions inst).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) =
      ((Mem.accesses M inst).map accessMsg).count m ∧
    ((memAir M).interactions inst).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) = 0 := by
  rw [Air.interactions, List.countP_append, List.countP_append,
    memAir_countP_instance_memory _ (by simp_all), memAir_countP_instance_memory _ (by simp_all),
    List.countP_flatMap, List.countP_flatMap]
  constructor
  · rw [Mem.accesses, List.map_map, List.count_eq_countP, List.countP_map, List.countP_filter,
      ← sum_map_ite_eq_countP]
    simp only [add_zero]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [Function.comp_apply, (memAir_countP_row_memory hc (List.mem_range.1 hi) m).1]
    simp [and_comm]
  · simp only [add_zero]
    apply List.sum_eq_zero
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact (memAir_countP_row_memory hc (List.mem_range.1 hi) m).2

end

/-! ## The whole system -/

/-- Only Mem and Main use the memory bus. -/
theorem ziskSystem_memory_only (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (k : Fin (ziskSystem (p := p) N M prog hprog).system.airs.length)
    (hk : k ≠ memIndex N M prog hprog) (hk' : k ≠ mainIndex N M prog hprog) :
    MEMORY_ID ∉ ((ziskSystem (p := p) N M prog hprog).system.airs[k]).buses := by
  obtain ⟨k, hk9⟩ := k
  have hk9 : k < 9 := by simpa [FormalSystem.system, ziskSystem] using hk9
  interval_cases k
  all_goals first
    | exact absurd rfl hk
    | exact absurd rfl hk'
    | simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, binaryTableFormal,
        binaryTableAir, romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.proveAdd,
        BinaryAdd.padding, binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp,
        Binary.padding, Air.buses, eq_rangeBusId_false (busId := 10) (by decide),
        BINARY_TABLE_BUS_ID, ROM_BUS_ID, OPERATION_BUS_ID, MEMORY_ID]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- Every interaction of Mem on the memory bus is the access of a row. -/
theorem memAir_mem_memory {M : ℕ} {inst : Instance (ZMod p)} {x : Interaction (ZMod p)}
    (hx : x ∈ (memAir M).interactions inst) (h_bus : x.busId = MEMORY_ID) :
    ∃ i < M, x = Mem.proveAccess.eval ((memAir M).env inst) i := by
  obtain ⟨t, ht, ⟨hscope, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨i, hi, ?_⟩
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd h_bus (rangeBusId_ne_of_lt (busId := MEMORY_ID) (by decide) _ _)
      | rfl
      | simp [Mem.pullStart, Mem.pushEnd] at hscope
  · exfalso
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals simp [Mem.proveAccess, Mem.pullStart, Mem.pushEnd, MEMORY_ID,
      MEMORY_CONTINUATION_ID] at h_bus hscope

section
variable {N M : ℕ} {prog : Program} {hprog : prog.Valid p} {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p)}

/-- On the memory bus, a message is pushed once for each access of a Mem instance that it carries,
and pulled once for each access of a Main instance. -/
theorem ziskSystem_countP_memory
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) (m : Array (ZMod p)) :
    (w.interactions publics).countP (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) =
      (((w.instances (memIndex N M prog hprog)).flatMap (Mem.accesses M)).map accessMsg).count m ∧
    (w.interactions publics).countP (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) =
      (((w.instances (mainIndex N M prog hprog)).flatMap (Main.accesses N)).map accessMsg).count
        m := by
  -- no global term is on the memory bus
  have hglobal (μ : ZMod p) : ((ziskSystem (p := p) N M prog hprog).system.globalInteractions
      publics).countP (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = μ) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx hq
    simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
      List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
    simp only [decide_eq_true_eq] at hq
    rcases hx with (rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;>
      simp [BusTerm.eval, Main.initialState, Main.finalState, Mem.memoryStart, publicOutputTerm,
        MEMORY_ID, MAIN_CONTINUATION_ID, MEMORY_CONTINUATION_ID, OPERATION_BUS_ID] at hq
  -- an AIR other than Mem and Main adds nothing to the bus
  have hother (μ : ZMod p) (k : Fin (ziskSystem (p := p) N M prog hprog).system.airs.length)
      (hk : k ≠ memIndex N M prog hprog) (hk' : k ≠ mainIndex N M prog hprog) :
      ((w.instances k).map fun inst =>
        (((ziskSystem (p := p) N M prog hprog).system.airs[k]).interactions inst).countP
          (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = μ)).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨inst, -, rfl⟩ := List.mem_map.1 hc
    exact Air.countP_interactions_eq_zero (ziskSystem_memory_only N M prog hprog k hk hk')
      (by simp_all)
  have hne : memIndex N M prog hprog ≠ mainIndex N M prog hprog := by
    simp [memIndex, mainIndex]
  constructor
  · rw [System.Witness.countP_interactions, hglobal, zero_add, ← Fin.sum_univ_def,
      Finset.sum_eq_single (memIndex N M prog hprog)]
    · -- Mem pushes its accesses
      rw [List.map_flatMap, List.count_flatMap]
      congr 1
      apply List.map_congr_left
      intro inst hinst
      exact (memAir_countP_memory (accepts.1 _ inst hinst) m).1
    · -- Main pushes nothing
      intro k _ hk
      by_cases hk' : k = mainIndex N M prog hprog
      · subst hk'
        apply List.sum_eq_zero
        intro c hc
        obtain ⟨inst, hinst, rfl⟩ := List.mem_map.1 hc
        exact (mainAir_countP_memory (accepts.1 _ inst hinst) m).2
      · exact hother 1 k hk hk'
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [System.Witness.countP_interactions, hglobal, zero_add, ← Fin.sum_univ_def,
      Finset.sum_eq_single (mainIndex N M prog hprog)]
    · -- Main pulls its accesses
      rw [List.map_flatMap, List.count_flatMap]
      congr 1
      apply List.map_congr_left
      intro inst hinst
      exact (mainAir_countP_memory (accepts.1 _ inst hinst) m).1
    · -- Mem pulls nothing
      intro k _ hk
      by_cases hk' : k = memIndex N M prog hprog
      · subst hk'
        apply List.sum_eq_zero
        intro c hc
        obtain ⟨inst, hinst, rfl⟩ := List.mem_map.1 hc
        exact (memAir_countP_memory (accepts.1 _ inst hinst) m).2
      · exact hother (-1) k hk' hk
    · exact fun h => absurd (Finset.mem_univ _) h

/-- On the memory bus, every message Main pulls is pushed by Mem as many times: the messages of
Main's accesses are those of Mem's, up to order. -/
theorem ziskSystem_memMsgPerm
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    (((w.instances (mainIndex N M prog hprog)).flatMap (Main.accesses N)).map accessMsg).Perm
      (((w.instances (memIndex N M prog hprog)).flatMap (Mem.accesses M)).map accessMsg) := by
  have one_ne := one_ne_neg_one (p := p) (by have := (Fact.out : 2 ^ 36 < p); omega)
  rw [List.perm_iff_count]
  intro m
  have hbal := accepts.2.1 MEMORY_ID
  -- the multiplicities are those of selectors, pulled or pushed
  have hmult : ∀ x ∈ (w.interactions publics).filter (·.busId = MEMORY_ID),
      x.msg = m → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1 := by
    intro x hx _
    rw [List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨hx, hxbus⟩ := hx
    rcases System.Witness.mem_interactions.1 hx with hg | ⟨k, inst, hinst, hx⟩
    · simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
        List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hg
      rcases hg with (rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;>
        simp [BusTerm.eval, Main.initialState, Main.finalState, Mem.memoryStart, publicOutputTerm,
          MEMORY_ID, MAIN_CONTINUATION_ID, MEMORY_CONTINUATION_ID, OPERATION_BUS_ID] at hxbus
    · by_cases hk : k = memIndex N M prog hprog
      · subst hk
        have hc : (memAir M).ConstraintsHold inst := accepts.1 _ inst hinst
        obtain ⟨i, hi, rfl⟩ := memAir_mem_memory hx hxbus
        have hi' : i < (memAir M).N := hi
        have e := hc (Mem.boolean Mem.isAccess) (by simp [memAir]) i hi'
        simp only [Mem.boolean, Mem.isAccess, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
          Int.cast_one, Int.cast_zero, sub_zero, Air.eval_witness_cur _ _ hi'] at e
        simp only [BusTerm.eval, Mem.proveAccess, Std.permutationProves, BusKind.sign,
          Int.cast_one, one_mul, Mem.isAccess, Air.eval_witness_cur _ _ hi']
        rcases mul_eq_zero.1 e with h | h
        · exact .inl h
        · exact .inr (.inl (sub_eq_zero.1 h).symm)
      by_cases hk' : k = mainIndex N M prog hprog
      · subst hk'
        have hc : (mainAir N).ConstraintsHold inst := accepts.1 _ inst hinst
        obtain ⟨j, hj, h | h | h⟩ := mainAir_mem_memory hx hxbus <;> subst h
        · rcases Main.eval_bool hc (x := Main.aSrcMem) (by simp [mainAir]) hj with h | h <;>
            simp [BusTerm.eval, Main.loadA, BusKind.sign, h]
        · rcases Main.eval_bool hc (x := Main.bSrcMem) (by simp [mainAir]) hj with h | h <;>
            simp [BusTerm.eval, Main.loadB, BusKind.sign, h]
        · rcases Main.eval_bool hc (x := Main.storeMem) (by simp [mainAir]) hj with h | h <;>
            simp [BusTerm.eval, Main.storeC, BusKind.sign, h]
      · exact absurd (hxbus ▸ Air.bus_mem_buses hx) (ziskSystem_memory_only N M prog hprog k hk hk')
  have h := countP_push_eq_countP_pull one_ne hbal m hmult
  simp only [List.countP_filter] at h
  obtain ⟨e1, e2⟩ := ziskSystem_countP_memory accepts m
  have e1' : (w.interactions publics).countP (fun x => decide (x.msg = m ∧ x.mult = 1) &&
      decide (x.busId = MEMORY_ID)) = (w.interactions publics).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = 1) := by
    apply List.countP_congr; intro x _; simp [and_comm]
  have e2' : (w.interactions publics).countP (fun x => decide (x.msg = m ∧ x.mult = -1) &&
      decide (x.busId = MEMORY_ID)) = (w.interactions publics).countP
        (fun x => x.busId = MEMORY_ID ∧ x.msg = m ∧ x.mult = -1) := by
    apply List.countP_congr; intro x _; simp [and_comm]
  rw [e1', e2', e1, e2] at h
  exact h.symm

/-- Main's accesses are at 32-bit addresses, the instruction's offsets, and at steps below `2³⁸`,
for `0 < N ≤ MAX_STEPS` rows per instance. -/
theorem ziskSystem_mainAccess_bounds (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N M prog hprog), ∀ x ∈ Main.accesses N inst,
      x.addr < 2 ^ 32 ∧ x.step < 2 ^ 38 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  intro inst hinst x hx
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
  have hj := List.mem_range.1 hj
  have spec := ziskSystem_main_spec accepts inst hinst
  -- the step: `1 + 4 * STEP + k`, with `STEP` below `MAX_STEPS`
  have hseg := steps_le_max hN hN_max (spec.segment hN)
  have hmax : MAX_STEPS = 2 ^ 36 := rfl
  have hjN : (inst.airval 1).val * N + j < 2 ^ 36 := by omega
  -- the address: an offset of the instruction, below `2³²`
  obtain ⟨hv, -, -, -, -, -, hA, hB, hS⟩ := spec.reads j hj
  have off (n : ℕ) (h : n < 2 ^ 32) : ((n : ZMod p)).val < 2 ^ 32 := by
    rw [val_natCast_of_lt (by omega)]; exact h
  simp only [Main.rowAccesses, List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> split_ifs at hx <;> simp at hx <;> subst hx <;>
    refine ⟨?_, by simp only [Main.memStepVal]; omega⟩
  · rw [hA]; exact off _ (Nat.mod_lt _ (by norm_num))
  · rw [hB]; exact off _ (Nat.mod_lt _ (by norm_num))
  · rw [hS]; exact off _ hv.storeOffset

/-- **What the memory bus bounds.** Every access Mem holds is one Main makes, so the selected rows
of Mem have addresses below `2³²` and steps below `2³⁸`: Mem need not range-check them. -/
theorem ziskSystem_mem_accessBounds (hp : 2 ^ 39 < p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (memIndex N M prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32 ∧ Mem.stepVal inst i < 2 ^ 38 := by
  intro inst hinst i hi hs
  -- its message is that of an access Main makes
  have hmem : accessMsg (Mem.access inst i) ∈
      ((w.instances (memIndex N M prog hprog)).flatMap (Mem.accesses M)).map accessMsg :=
    List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨inst, hinst,
      List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp [hs]⟩, rfl⟩⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 ((ziskSystem_memMsgPerm accepts).symm.subset hmem)
  obtain ⟨jnst, hjnst, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨ya, ys⟩ := ziskSystem_mainAccess_bounds hN hN_max accepts jnst hjnst y hy
  -- the address and step are read back from the message
  simp only [accessMsg, Array.mk.injEq, List.cons.injEq] at e
  obtain ⟨-, ea, es, -⟩ := e
  have ha : Mem.addrVal inst i < p := ZMod.val_lt _
  have hs' : Mem.stepVal inst i < p := ZMod.val_lt _
  simp only [Mem.access] at ea es
  have e1 : y.addr = Mem.addrVal inst i := natCast_inj (by omega) ha ea
  have e2 : y.step = Mem.stepVal inst i := natCast_inj (by omega) hs' es
  exact ⟨e1 ▸ ya, e2 ▸ ys⟩

/-- **The memory bus.** In an accepted proof, with `0 < N ≤ MAX_STEPS` rows per Main instance and
over a field `p > 2³⁹`, the accesses Main makes are those Mem holds, up to order. -/
theorem ziskSystem_memPerm (hp : 2 ^ 39 < p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    ((w.instances (mainIndex N M prog hprog)).flatMap (Main.accesses N)).Perm
      ((w.instances (memIndex N M prog hprog)).flatMap (Mem.accesses M)) := by
  -- read back, the accesses themselves
  have back (l : List (MemAccess (ZMod p × ZMod p))) (hl : ∀ x ∈ l, x.addr < p ∧ x.step < p) :
      (l.map accessMsg).map msgAccess = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    exact msgAccess_accessMsg (hl x hx).1 (hl x hx).2
  have := (ziskSystem_memMsgPerm accepts).map msgAccess
  rwa [back, back] at this
  · -- Mem's addresses and steps are field elements
    intro x hx
    obtain ⟨inst, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  · -- Main's are below `2³²` and `2³⁸`
    intro x hx
    obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨ha, hs⟩ := ziskSystem_mainAccess_bounds hN hN_max accepts inst hinst x hx
    exact ⟨by omega, by omega⟩

end

end Zisk
