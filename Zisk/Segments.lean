import Mathlib.Algebra.BigOperators.Fin
import PilLean.Arguments.Chain
import PilLean.Arguments.Memory
import Zisk.System

/-!
# The segments form chains

What the continuation buses carry no predicate for, counting proves. The Main instances of an
accepted proof are its segments `0, …, n - 1`, one each, each starting where the one before ended,
from the global start, the last ending at `END_PC_ADDR` (`ziskSystem_segments`). The Mem instances
are also segments `0, …, n - 1`, one each, chained from the empty log; so their accesses, in order,
form one log from the start (`ziskSystem_memLog`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

open Main

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- A sum of ones, one for each element with a property, is how many elements have it. -/
theorem sum_map_ite_eq_countP {α : Type} (l : List α) (q : α → Bool) :
    (l.map fun x => if q x then 1 else 0).sum = l.countP q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    omega

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A bus below the range buses is not a range bus. -/
theorem eq_rangeBusId_false {busId : ℕ} (h : busId < RANGE_BUS_ID_BASE) (a b : ℕ) :
    (busId = rangeBusId a b) = False :=
  eq_false fun e => rangeBusId_ne_of_lt h a b e.symm

/-! ## Main's segments -/

/-- `[k, 0, pc, c0, c1]`: segment `k` starts at `pc`, with result `(c0, c1)`. -/
def segStartMsg (k : ℕ) (b : ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(k : ZMod p), 0, b.1, b.2.1, b.2.2]

/-- `[0, 1, pc, c0, c1]`: the run ends at `pc`, with result `(c0, c1)`. -/
def segEndMsg (b : ZMod p × ZMod p × ZMod p) : Array (ZMod p) := #[0, 1, b.1, b.2.1, b.2.2]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A Main instance adds two interactions to the continuation bus: its start pull and its end
push. -/
theorem mainAir_countP_continuation (N : ℕ) (inst : Instance (ZMod p))
    (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MAIN_CONTINUATION_ID) :
    ((mainAir N).interactions inst).countP q =
      (if q (pullStart.eval ((mainAir N).env inst) 0) then 1 else 0) +
        (if q (pushEnd.eval ((mainAir N).env inst) 0) then 1 else 0) := by
  have hterms : (mainAir N).instanceTerms = [pullStart, pushEnd] := by
    simp [Air.instanceTerms, mainAir, pullStart, pushEnd, assumeOp, readRom, loadA, loadB, storeC]
  have hrows : ((List.range (mainAir N).N).flatMap ((mainAir N).rowInteractions inst)).countP q =
      0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have hbus := hq x hqx
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, Air.rowTerms,
      List.mem_map, List.mem_filter] at hx
    obtain ⟨_, _, t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [mainAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    all_goals first
      | (simp [assumeOp, readRom, loadA, loadB, storeC, OPERATION_BUS_ID, ROM_BUS_ID, MEMORY_ID,
          MAIN_CONTINUATION_ID] at hbus; done)
      | simp_all [pullStart, pushEnd]
  rw [Air.interactions, List.countP_append, hrows, Air.instanceInteractions, hterms]
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  omega

/-- Only Main uses the continuation bus: every other AIR of the system adds nothing to it. -/
theorem ziskSystem_continuation_only_main (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (k : Fin (ziskSystem (p := p) N M prog hprog).system.airs.length)
    (hk : k ≠ mainIndex N M prog hprog) :
    MAIN_CONTINUATION_ID ∉ ((ziskSystem (p := p) N M prog hprog).system.airs[k]).buses := by
  obtain ⟨k, hk9⟩ := k
  have hk9 : k < 9 := by simpa [FormalSystem.system, ziskSystem] using hk9
  interval_cases k
  all_goals first
    | exact absurd rfl hk
    | simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, binaryTableFormal,
        binaryTableAir, romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.proveAdd,
        BinaryAdd.padding, binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp,
        Binary.padding, memFormal, memAir, Mem.proveAccess, Mem.pullStart, Mem.pushEnd, Air.buses,
        eq_rangeBusId_false (busId := 1000) (by decide), BINARY_TABLE_BUS_ID, ROM_BUS_ID,
        OPERATION_BUS_ID, MEMORY_ID,
        MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID]

/-- On the continuation bus, how many interactions have a property: the global terms that have it,
and the start pull and end push of every Main instance that have it. -/
theorem ziskSystem_countP_continuation (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MAIN_CONTINUATION_ID) :
    (w.interactions publics).countP q =
      (if q (Main.initialState.eval (System.globalEnv publics) 0) then 1 else 0) +
        (if q (Main.finalState.eval (System.globalEnv publics) 0) then 1 else 0) +
        (w.instances (mainIndex N M prog hprog)).countP (fun inst =>
          q (pullStart.eval ((mainAir N).env inst) 0)) +
        (w.instances (mainIndex N M prog hprog)).countP (fun inst =>
          q (pushEnd.eval ((mainAir N).env inst) 0)) := by
  rw [System.Witness.countP_interactions, ← Fin.sum_univ_def,
    Finset.sum_eq_single (mainIndex N M prog hprog)]
  · -- Main: its start pull and end push
    have e : ∀ inst, (((ziskSystem (p := p) N M prog hprog).system.airs[
        mainIndex N M prog hprog]).interactions inst).countP q =
        (if q (pullStart.eval ((mainAir N).env inst) 0) then 1 else 0) +
          (if q (pushEnd.eval ((mainAir N).env inst) 0) then 1 else 0) :=
      fun inst => mainAir_countP_continuation N inst q hq
    simp only [e]
    -- the global terms: the initial and final states, and the memory start and the public
    -- outputs on other buses
    have hglobal : ((ziskSystem (p := p) N M prog hprog).system.globalInteractions
        publics).countP q =
        (if q (Main.initialState.eval (System.globalEnv publics) 0) then 1 else 0) +
          (if q (Main.finalState.eval (System.globalEnv publics) 0) then 1 else 0) := by
      have hpub : (((List.range NUM_PUBLIC_OUTPUTS).map publicOutputTerm).map
          (·.eval (System.globalEnv publics) 0)).countP q = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hqx
        have := hq x hqx
        simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
        obtain ⟨j, -, rfl⟩ := hx
        simp [BusTerm.eval, publicOutputTerm, OPERATION_BUS_ID, MAIN_CONTINUATION_ID] at this
      have hmem : q (Mem.memoryStart.eval (System.globalEnv publics) 0) = false := by
        by_contra h
        have := hq _ (by simpa using h)
        simp [BusTerm.eval, Mem.memoryStart, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID] at this
      simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
        List.countP_append, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
        hmem, Bool.false_eq_true, ite_false] at hpub ⊢
      omega
    rw [hglobal, List.sum_map_add, sum_map_ite_eq_countP, sum_map_ite_eq_countP]
    omega
  · -- the other AIRs do not use the bus
    intro k _ hk
    rw [List.sum_eq_zero]
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨inst, -, rfl⟩ := hc
    exact Air.countP_interactions_eq_zero
      (ziskSystem_continuation_only_main N M prog hprog k hk) hq
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- What a Main instance of an accepted proof establishes: its spec and its constraints, with the
proof's public inputs. -/
theorem ziskSystem_main (N M : ℕ) (prog : Program) (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (mainIndex N M prog hprog)) :
    MainSpec N prog inst ∧ (mainAir N).ConstraintsHold inst ∧ inst.publics = publics :=
  ⟨ziskSystem_main_spec accepts inst hinst, accepts.1 _ inst hinst, accepts.2.2 _ inst hinst⟩

/-- The segments of an accepted proof form one chain: its Main instances are numbered
`0, …, n - 1`, one each; segment 0 starts at `BOOT_ADDR` with `c = 0`; each starts where the one
before ended; and only the last one, `n - 1`, is the last, and ends at `END_PC_ADDR` with
`c = 0`. -/
theorem ziskSystem_segments (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (mainIndex N M prog hprog), (inst.airval 1).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (mainIndex N M prog hprog), (inst.airval 1).val = k) ∧
      (∀ k, (w.instances (mainIndex N M prog hprog)).countP (fun inst => (inst.airval 1).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (mainIndex N M prog hprog), (inst.airval 1).val = 0 →
        inst.airval 2 = (BOOT_ADDR : ZMod p) ∧ inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (mainIndex N M prog hprog), ∀ j ∈ w.instances (mainIndex N M prog hprog),
        (j.airval 1).val = (i.airval 1).val + 1 →
        j.airval 2 = i.airval 5 ∧ j.airval 3 = i.airval 6 ∧ j.airval 4 = i.airval 7) ∧
      (∀ inst ∈ w.instances (mainIndex N M prog hprog),
        inst.airval 0 = 1 ↔ (inst.airval 1).val + 1 = n) ∧
      (∀ inst ∈ w.instances (mainIndex N M prog hprog), inst.airval 0 = 1 →
        inst.airval 5 = (END_PC_ADDR : ZMod p) ∧ inst.airval 6 = 0 ∧ inst.airval 7 = 0) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (mainIndex N M prog hprog) with hL
  -- every Main instance: its segment number is in range, and its last flag a boolean
  have hseg : ∀ inst ∈ L, (inst.airval 1).val < MAX_STEPS / N := by
    intro inst hinst
    have := (ziskSystem_main N M prog hprog publics w accepts hinst).1.segment hN
    have : 1 ≤ MAX_STEPS / N := (Nat.one_le_div_iff hN).2 hN_max
    omega
  have hbool : ∀ inst ∈ L, inst.airval 0 = 0 ∨ inst.airval 0 = 1 := by
    intro inst hinst
    have hc := (ziskSystem_main N M prog hprog publics w accepts hinst).2.1
    simpa [isLastSegment] using eval_bool hc (x := isLastSegment) (by simp [mainAir]) hN
  have hK : MAX_STEPS / N < p := by
    have := Nat.div_le_self MAX_STEPS N
    simp only [MAX_STEPS, MAIN_STEP_BITS] at this ⊢
    omega
  have one_ne := one_ne_neg_one (p := p) (by omega)
  -- the multiplicities: the global start and Main's end pushes are pushes, the global end and
  -- Main's start pulls are pulls
  have mult_init : (Main.initialState.eval (System.globalEnv publics) 0).mult = 1 := by
    simp [BusTerm.eval, BusKind.sign, Main.initialState]
  have mult_final : (Main.finalState.eval (System.globalEnv publics) 0).mult = -1 := by
    simp [BusTerm.eval, BusKind.sign, Main.finalState]
  have mult_pull : ∀ inst : Instance (ZMod p),
      (pullStart.eval ((mainAir N).env inst) 0).mult = -1 := by
    intro inst; simp [BusTerm.eval, BusKind.sign, pullStart]
  have mult_push : ∀ inst : Instance (ZMod p),
      (pushEnd.eval ((mainAir N).env inst) 0).mult = 1 := by
    intro inst; simp [BusTerm.eval, BusKind.sign, pushEnd]
  -- on the continuation bus, every message is pushed as many times as it is pulled
  have hcount : ∀ m : Array (ZMod p),
      (if segStartMsg 0 ((BOOT_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => (pushEnd.eval ((mainAir N).env inst) 0).msg = m) =
        (if segEndMsg ((END_PC_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => (pullStart.eval ((mainAir N).env inst) 0).msg = m) := by
    intro m
    have hbal := accepts.2.1 MAIN_CONTINUATION_ID
    -- its interactions are the global terms and Main's, all with multiplicity `1` or `-1`
    have hmult : ∀ x ∈ (w.interactions publics).filter (·.busId = MAIN_CONTINUATION_ID),
        x.msg = m → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1 := by
      intro x hx _
      rw [List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨hx, hxbus⟩ := hx
      rcases System.Witness.mem_interactions.1 hx with hg | ⟨k, inst, hinst, hx⟩
      · simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
          List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hg
        rcases hg with (rfl | rfl | rfl) | ⟨j, -, rfl⟩
        · exact .inr (.inl mult_init)
        · exact .inr (.inr mult_final)
        · simp [BusTerm.eval, Mem.memoryStart, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID] at hxbus
        · simp [BusTerm.eval, publicOutputTerm, OPERATION_BUS_ID, MAIN_CONTINUATION_ID] at hxbus
      · by_cases hk : k = mainIndex N M prog hprog
        · subst hk
          rcases mainAir_mem_continuation hx hxbus with rfl | rfl
          · exact .inr (.inr (mult_pull inst))
          · exact .inr (.inl (mult_push inst))
        · exact absurd (hxbus ▸ Air.bus_mem_buses hx)
            (ziskSystem_continuation_only_main N M prog hprog k hk)
    have h := countP_push_eq_countP_pull one_ne hbal m hmult
    simp only [List.countP_filter] at h
    rw [ziskSystem_countP_continuation N M prog hprog publics w _ (by simp_all),
      ziskSystem_countP_continuation N M prog hprog publics w _ (by simp_all)] at h
    simp only [mult_init, mult_final, mult_pull, mult_push, one_ne, one_ne.symm, and_true,
      and_false, decide_false, Bool.false_and, List.countP_false] at h
    simp only [BusTerm.eval_busId] at h
    have e0 : (Main.initialState.eval (System.globalEnv publics) 0).msg =
        segStartMsg 0 ((BOOT_ADDR : ZMod p), 0, 0) := by
      simp [BusTerm.eval, Main.initialState, segStartMsg, System.globalEnv]
    have ef : (Main.finalState.eval (System.globalEnv publics) 0).msg =
        segEndMsg ((END_PC_ADDR : ZMod p), 0, 0) := by
      simp [BusTerm.eval, Main.finalState, segEndMsg, System.globalEnv]
    have b1 : Main.initialState.busId = MAIN_CONTINUATION_ID := rfl
    have b2 : Main.finalState.busId = MAIN_CONTINUATION_ID := rfl
    have b3 : pullStart.busId = MAIN_CONTINUATION_ID := rfl
    have b4 : pushEnd.busId = MAIN_CONTINUATION_ID := rfl
    simp only [b1, b2, b3, b4, decide_true, Bool.and_true, Function.const_apply,
      Bool.false_eq_true, ite_false, add_zero, zero_add, decide_eq_true_eq, e0, ef] at h
    exact h
  -- the messages: injective, and starts are not ends
  have hinj : ∀ k ≤ MAX_STEPS / N, ∀ k' ≤ MAX_STEPS / N, ∀ b b' : ZMod p × ZMod p × ZMod p,
      segStartMsg k b = segStartMsg k' b' → k = k' ∧ b = b' := by
    intro k hk k' hk' b b' h
    simp only [segStartMsg, Array.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨h1, -, h3, h4, h5⟩ := h
    exact ⟨natCast_inj (by omega) (by omega) h1, Prod.ext h3 (Prod.ext h4 h5)⟩
  have hend_inj : ∀ b b' : ZMod p × ZMod p × ZMod p, segEndMsg b = segEndMsg b' → b = b' := by
    intro b b' h
    simp only [segEndMsg, Array.mk.injEq, List.cons.injEq, and_true, true_and] at h
    obtain ⟨h3, h4, h5⟩ := h
    exact Prod.ext h3 (Prod.ext h4 h5)
  have hne : ∀ k (b b' : ZMod p × ZMod p × ZMod p), segStartMsg k b ≠ segEndMsg b' := by
    intro k b b' h
    simp only [segStartMsg, segEndMsg, Array.mk.injEq, List.cons.injEq] at h
    exact zero_ne_one h.2.1
  -- what each Main instance pulls and pushes
  have hpull : ∀ inst ∈ L, (pullStart.eval ((mainAir N).env inst) 0).msg =
      segStartMsg (inst.airval 1).val (inst.airval 2, inst.airval 3, inst.airval 4) := by
    intro inst _
    simp [BusTerm.eval, pullStart, segStartMsg, segmentNumber, segmentInitialPc, segmentPreviousC]
  have hpush : ∀ inst ∈ L, (pushEnd.eval ((mainAir N).env inst) 0).msg =
      if decide (inst.airval 0 = 1) then segEndMsg (inst.airval 5, inst.airval 6, inst.airval 7)
      else segStartMsg ((inst.airval 1).val + 1) (inst.airval 5, inst.airval 6, inst.airval 7) := by
    intro inst hinst
    rcases hbool inst hinst with h0 | h0
    · simp [BusTerm.eval, pushEnd, nextSegmentNumber, isLastSegment, segmentNumber,
        segmentNextPc, segmentLastC, segStartMsg, h0]
    · simp [BusTerm.eval, pushEnd, nextSegmentNumber, isLastSegment, segmentNumber,
        segmentNextPc, segmentLastC, segEndMsg, h0]
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, hlast, hfin⟩ := chain_of_counts L (MAX_STEPS / N)
    (fun inst => (inst.airval 1).val) (fun inst => decide (inst.airval 0 = 1))
    (fun inst => (inst.airval 2, inst.airval 3, inst.airval 4))
    (fun inst => (inst.airval 5, inst.airval 6, inst.airval 7))
    segStartMsg segEndMsg
    (fun inst => (pullStart.eval ((mainAir N).env inst) 0).msg)
    (fun inst => (pushEnd.eval ((mainAir N).env inst) 0).msg)
    ((BOOT_ADDR : ZMod p), 0, 0) ((END_PC_ADDR : ZMod p), 0, 0)
    hseg hinj hend_inj hne hpull hpush hcount
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_,
    fun inst hinst => ?_, fun inst hinst hl => ?_⟩
  · simpa [segStartMsg, Prod.ext_iff] using h0 inst hinst hs
  · simpa [Prod.ext_iff] using (hlink i hi j hj hs).2
  · simpa using hlast inst hinst
  · have := hfin inst hinst (by simpa using hl)
    simpa [Prod.ext_iff] using this

/-! ## Mem's segments -/

/-- `[k, is_first, addr, step, value]`: Mem segment `k` starts with `b`, whether it is the first
and where the log stands. -/
def memStartMsg (k : ℕ) (b : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(k : ZMod p), b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]

omit [Fact p.Prime] [Fact (2 ^ 36 < p)] in
/-- A Mem instance adds two interactions to the memory continuation bus: its start pull and its
end push. -/
theorem memAir_countP_continuation (M : ℕ) (inst : Instance (ZMod p))
    (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_ID) :
    ((memAir M).interactions inst).countP q =
      (if q (Mem.pullStart.eval ((memAir M).env inst) 0) then 1 else 0) +
        (if q (Mem.pushEnd.eval ((memAir M).env inst) 0) then 1 else 0) := by
  have hterms : (memAir M).instanceTerms = [Mem.pullStart, Mem.pushEnd] := by
    simp [Air.instanceTerms, memAir, Mem.pullStart, Mem.pushEnd, Mem.proveAccess]
  have hrows : ((List.range (memAir M).N).flatMap ((memAir M).rowInteractions inst)).countP q =
      0 := by
    rw [List.countP_eq_zero]
    intro x hx hqx
    have hbus := hq x hqx
    simp only [List.mem_flatMap, List.mem_range, Air.rowInteractions, Air.rowTerms,
      List.mem_map, List.mem_filter] at hx
    obtain ⟨_, _, t, ⟨ht, _⟩, rfl⟩ := hx
    simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    any_goals exact rangeBusId_ne_of_lt (by decide) _ _ hbus
    all_goals first
      | (simp [Mem.proveAccess, MEMORY_ID, MEMORY_CONTINUATION_ID] at hbus; done)
      | simp_all [Mem.pullStart, Mem.pushEnd]
  rw [Air.interactions, List.countP_append, hrows, Air.instanceInteractions, hterms]
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil]
  omega

/-- Only Mem uses the memory continuation bus: every other AIR of the system adds nothing to it. -/
theorem ziskSystem_memContinuation_only_mem (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (k : Fin (ziskSystem (p := p) N M prog hprog).system.airs.length)
    (hk : k ≠ memIndex N M prog hprog) :
    MEMORY_CONTINUATION_ID ∉ ((ziskSystem (p := p) N M prog hprog).system.airs[k]).buses := by
  obtain ⟨k, hk9⟩ := k
  have hk9 : k < 9 := by simpa [FormalSystem.system, ziskSystem] using hk9
  interval_cases k
  all_goals first
    | exact absurd rfl hk
    | simp [FormalSystem.system, ziskSystem, rangeTableFormal, rangeTableAir, binaryTableFormal,
        binaryTableAir, romFormal, romAir, binaryAddFormal, binaryAddAir, BinaryAdd.proveAdd,
        BinaryAdd.padding, binaryFormal, binaryAir, Binary.lookupTable, Binary.proveOp,
        Binary.padding, mainFormal, mainAir, assumeOp, readRom, loadA, loadB, storeC, pullStart,
        pushEnd, Air.buses, eq_rangeBusId_false (busId := 11) (by decide), BINARY_TABLE_BUS_ID,
        ROM_BUS_ID, OPERATION_BUS_ID, MEMORY_ID, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID]

/-- On the memory continuation bus, how many interactions have a property: the global memory start
if it has it, and the start pull and end push of every Mem instance that have it. -/
theorem ziskSystem_countP_memContinuation (N M : ℕ) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (q : Interaction (ZMod p) → Bool) (hq : ∀ x, q x = true → x.busId = MEMORY_CONTINUATION_ID) :
    (w.interactions publics).countP q =
      (if q (Mem.memoryStart.eval (System.globalEnv publics) 0) then 1 else 0) +
        (w.instances (memIndex N M prog hprog)).countP (fun inst =>
          q (Mem.pullStart.eval ((memAir M).env inst) 0)) +
        (w.instances (memIndex N M prog hprog)).countP (fun inst =>
          q (Mem.pushEnd.eval ((memAir M).env inst) 0)) := by
  rw [System.Witness.countP_interactions, ← Fin.sum_univ_def,
    Finset.sum_eq_single (memIndex N M prog hprog)]
  · -- Mem: its start pull and end push
    have e : ∀ inst, (((ziskSystem (p := p) N M prog hprog).system.airs[
        memIndex N M prog hprog]).interactions inst).countP q =
        (if q (Mem.pullStart.eval ((memAir M).env inst) 0) then 1 else 0) +
          (if q (Mem.pushEnd.eval ((memAir M).env inst) 0) then 1 else 0) :=
      fun inst => memAir_countP_continuation M inst q hq
    simp only [e]
    -- the global terms: the memory start, and Main's states and the public outputs on other buses
    have hglobal : ((ziskSystem (p := p) N M prog hprog).system.globalInteractions
        publics).countP q =
        (if q (Mem.memoryStart.eval (System.globalEnv publics) 0) then 1 else 0) := by
      have hpub : (((List.range NUM_PUBLIC_OUTPUTS).map publicOutputTerm).map
          (·.eval (System.globalEnv publics) 0)).countP q = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hqx
        have := hq x hqx
        simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
        obtain ⟨j, -, rfl⟩ := hx
        simp [BusTerm.eval, publicOutputTerm, OPERATION_BUS_ID, MEMORY_CONTINUATION_ID] at this
      have hother (t : BusTerm) (ht : t.busId = MAIN_CONTINUATION_ID) :
          q (t.eval (System.globalEnv publics) 0) = false := by
        by_contra h
        have := hq _ (by simpa using h)
        simp [BusTerm.eval, ht, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID] at this
      simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
        List.countP_append, List.map_cons, List.map_nil, List.countP_cons, List.countP_nil,
        hother Main.initialState rfl, hother Main.finalState rfl, Bool.false_eq_true, ite_false] at hpub ⊢
      omega
    rw [hglobal, List.sum_map_add, sum_map_ite_eq_countP, sum_map_ite_eq_countP]
    omega
  · -- the other AIRs do not use the bus
    intro k _ hk
    rw [List.sum_eq_zero]
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨inst, -, rfl⟩ := hc
    exact Air.countP_interactions_eq_zero
      (ziskSystem_memContinuation_only_mem N M prog hprog k hk) hq
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- What a Mem instance of an accepted proof establishes: its range bounds and its constraints. -/
theorem ziskSystem_mem (N M : ℕ) (prog : Program) (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (memIndex N M prog hprog)) :
    MemBounds M inst ∧ (memAir M).ConstraintsHold inst :=
  ⟨ziskSystem_mem_bounds accepts inst hinst, accepts.1 _ inst hinst⟩

/-- The Mem segments of an accepted proof form one chain: its Mem instances are numbered
`0, …, n - 1`, one each; segment 0 is the first, and starts from the empty log; and each other
starts where the one before ended. -/
theorem ziskSystem_memSegments (N M : ℕ) (prog : Program) (hprog : prog.Valid p) (hM : 0 < M)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (memIndex N M prog hprog), (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (memIndex N M prog hprog), (inst.airval 0).val = k) ∧
      (∀ k, (w.instances (memIndex N M prog hprog)).countP (fun inst => (inst.airval 0).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (memIndex N M prog hprog), (inst.airval 0).val = 0 →
        inst.airval 1 = 1 ∧ inst.airval 5 = 0 ∧ inst.airval 6 = 0 ∧ inst.airval 3 = 0 ∧
          inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (memIndex N M prog hprog), ∀ j ∈ w.instances (memIndex N M prog hprog),
        (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 1 = 0 ∧ j.airval 5 = i.airval 9 ∧ j.airval 6 = i.airval 10 ∧
          j.airval 3 = i.airval 7 ∧ j.airval 4 = i.airval 8) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (memIndex N M prog hprog) with hL
  -- every Mem instance: its segment number is a field element, and its last flag a boolean
  have hseg : ∀ inst ∈ L, (inst.airval 0).val ≤ p - 1 := by
    intro inst _
    have := ZMod.val_lt (inst.airval 0)
    omega
  have hbool : ∀ inst ∈ L, inst.airval 2 = 0 ∨ inst.airval 2 = 1 := by
    intro inst hinst
    have e := (ziskSystem_mem N M prog hprog publics w accepts hinst).2 (Mem.boolean Mem.isLast)
      (by simp [memAir]) 0 hM
    simp only [Mem.boolean, Mem.isLast, Expr.eval_sub', Expr.eval_mul', Expr.eval_const,
      Expr.eval_airval, Air.env_airval, Int.cast_one, Int.cast_zero, sub_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact .inl h
    · exact .inr (sub_eq_zero.1 h).symm
  have one_ne := one_ne_neg_one (p := p) (by omega)
  -- the multiplicities: the memory start is a push, the start pulls are pulls, and the end push
  -- is a push unless the segment is the last
  have mult_start : (Mem.memoryStart.eval (System.globalEnv publics) 0).mult = 1 := by
    simp [BusTerm.eval, BusKind.sign, Mem.memoryStart]
  have mult_pull : ∀ inst : Instance (ZMod p),
      (Mem.pullStart.eval ((memAir M).env inst) 0).mult = -1 := by
    intro inst; simp [BusTerm.eval, BusKind.sign, Mem.pullStart]
  have mult_push : ∀ inst : Instance (ZMod p),
      (Mem.pushEnd.eval ((memAir M).env inst) 0).mult = 1 - inst.airval 2 := by
    intro inst; simp [BusTerm.eval, BusKind.sign, Mem.pushEnd, Mem.isLast]
  -- on the memory continuation bus, every message is pushed as many times as it is pulled
  have hcount : ∀ m : Array (ZMod p),
      (if memStartMsg 0 (1, 0, 0, 0, 0) = m then 1 else 0) +
          L.countP (fun inst => decide (inst.airval 2 = 1) = false ∧
            (Mem.pushEnd.eval ((memAir M).env inst) 0).msg = m) =
        L.countP (fun inst => (Mem.pullStart.eval ((memAir M).env inst) 0).msg = m) := by
    intro m
    have hbal := accepts.2.1 MEMORY_CONTINUATION_ID
    -- its interactions are the memory start and Mem's, with multiplicity `1`, `0` or `-1`
    have hmult : ∀ x ∈ (w.interactions publics).filter (·.busId = MEMORY_CONTINUATION_ID),
        x.msg = m → x.mult = 0 ∨ x.mult = 1 ∨ x.mult = -1 := by
      intro x hx _
      rw [List.mem_filter, decide_eq_true_eq] at hx
      obtain ⟨hx, hxbus⟩ := hx
      rcases System.Witness.mem_interactions.1 hx with hg | ⟨k, inst, hinst, hx⟩
      · simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
          List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hg
        rcases hg with (rfl | rfl | rfl) | ⟨j, -, rfl⟩
        · simp [BusTerm.eval, Main.initialState, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID] at hxbus
        · simp [BusTerm.eval, Main.finalState, MEMORY_CONTINUATION_ID, MAIN_CONTINUATION_ID] at hxbus
        · exact .inr (.inl mult_start)
        · simp [BusTerm.eval, publicOutputTerm, OPERATION_BUS_ID, MEMORY_CONTINUATION_ID] at hxbus
      · by_cases hk : k = memIndex N M prog hprog
        · subst hk
          have hm : x ∈ (memAir M).interactions inst := hx
          obtain ⟨t, ht, ⟨hscope, _, _, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hm
          · exfalso
            simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl
            any_goals exact rangeBusId_ne_of_lt (by decide) _ _ hxbus
            all_goals first
              | (simp [Mem.proveAccess, MEMORY_ID, MEMORY_CONTINUATION_ID] at hxbus; done)
              | simp [Mem.pullStart, Mem.pushEnd] at hscope
          · simp only [memAir, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl
            any_goals simp [Mem.proveAccess] at hscope
            · exact .inr (.inr (mult_pull inst))
            · rw [mult_push]
              rcases hbool inst hinst with h | h <;> simp [h]
        · exact absurd (hxbus ▸ Air.bus_mem_buses hx)
            (ziskSystem_memContinuation_only_mem N M prog hprog k hk)
    have h := countP_push_eq_countP_pull one_ne hbal m hmult
    simp only [List.countP_filter] at h
    rw [ziskSystem_countP_memContinuation N M prog hprog publics w _ (by simp_all),
      ziskSystem_countP_memContinuation N M prog hprog publics w _ (by simp_all)] at h
    have b1 : Mem.memoryStart.busId = MEMORY_CONTINUATION_ID := rfl
    have b3 : Mem.pullStart.busId = MEMORY_CONTINUATION_ID := rfl
    have b4 : Mem.pushEnd.busId = MEMORY_CONTINUATION_ID := rfl
    have e0 : (Mem.memoryStart.eval (System.globalEnv publics) 0).msg =
        memStartMsg 0 (1, 0, 0, 0, 0) := by
      simp [BusTerm.eval, Mem.memoryStart, memStartMsg, System.globalEnv]
    -- the pushes: the memory start, and the end pushes of the segments that are not the last
    have epush : L.countP (fun inst => decide (((Mem.pushEnd.eval ((memAir M).env inst) 0).msg = m ∧
        (Mem.pushEnd.eval ((memAir M).env inst) 0).mult = 1)) &&
          decide ((Mem.pushEnd.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        L.countP (fun inst => decide (inst.airval 2 = 1) = false ∧
          (Mem.pushEnd.eval ((memAir M).env inst) 0).msg = m) := by
      apply List.countP_congr
      intro inst hinst
      rw [mult_push, BusTerm.eval_busId, b4]
      rcases hbool inst hinst with h | h <;> simp [h, and_comm]
    have epull : L.countP (fun inst => decide
        (((Mem.pullStart.eval ((memAir M).env inst) 0).msg = m ∧
        (Mem.pullStart.eval ((memAir M).env inst) 0).mult = 1)) &&
          decide ((Mem.pullStart.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        0 := by
      rw [List.countP_eq_zero]
      intro inst _
      simp [mult_pull, one_ne.symm]
    -- the pulls: the start pulls
    have fpull : L.countP (fun inst => decide
        (((Mem.pullStart.eval ((memAir M).env inst) 0).msg = m ∧
        (Mem.pullStart.eval ((memAir M).env inst) 0).mult = -1)) &&
          decide ((Mem.pullStart.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        L.countP (fun inst => (Mem.pullStart.eval ((memAir M).env inst) 0).msg = m) := by
      apply List.countP_congr
      intro inst _
      simp [mult_pull, BusTerm.eval_busId, b3]
    have fpush : L.countP (fun inst => decide (((Mem.pushEnd.eval ((memAir M).env inst) 0).msg = m ∧
        (Mem.pushEnd.eval ((memAir M).env inst) 0).mult = -1)) &&
          decide ((Mem.pushEnd.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        0 := by
      rw [List.countP_eq_zero]
      intro inst hinst
      rw [mult_push]
      rcases hbool inst hinst with h | h
      · simp [h, one_ne]
      · simp [h]
    rw [epush, epull, fpull, fpush] at h
    simp only [mult_start, BusTerm.eval_busId, b1, e0, one_ne, decide_true, Bool.and_true,
      and_true, and_false, decide_false, Bool.false_eq_true, ite_false, zero_add, add_zero,
      decide_eq_true_eq] at h
    exact h
  -- fewer than `p` interactions on the bus: the memory start, and a pull and a push per segment
  have hlen : L.length ≤ p - 1 := by
    have h := (accepts.2.1 MEMORY_CONTINUATION_ID).1
    rw [ZMod.ringChar_zmod_n] at h
    have hcnt := ziskSystem_countP_memContinuation N M prog hprog publics w
      (fun x => x.busId = MEMORY_CONTINUATION_ID) (by simp)
    have e1 : L.countP (fun inst => decide
        ((Mem.pullStart.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        L.length := List.countP_eq_length.2 (by simp [Mem.pullStart])
    have e2 : L.countP (fun inst => decide
        ((Mem.pushEnd.eval ((memAir M).env inst) 0).busId = MEMORY_CONTINUATION_ID)) =
        L.length := List.countP_eq_length.2 (by simp [Mem.pushEnd])
    rw [e1, e2] at hcnt
    -- the countP form of the filtered list
    have : ((w.interactions publics).filter (·.busId = MEMORY_CONTINUATION_ID)).length =
        (w.interactions publics).countP (fun x => x.busId = MEMORY_CONTINUATION_ID) :=
      (List.countP_eq_length_filter ..).symm
    omega
  -- the messages: injective for numbers below `p`, and the push after `p - 1` starts segment 0
  have hwrap : ∀ b : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p,
      memStartMsg (p - 1 + 1) b = memStartMsg 0 b := by
    intro b
    have : p - 1 + 1 = p := by omega
    simp [memStartMsg, this]
  have hinj : ∀ k ≤ p - 1, ∀ k' ≤ p - 1, ∀ b b' : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p,
      memStartMsg k b = memStartMsg k' b' → k = k' ∧ b = b' := by
    intro k hk k' hk' b b' h
    simp only [memStartMsg, Array.mk.injEq, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨natCast_inj (by omega) (by omega) h1,
      Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 h6)))⟩
  -- what each Mem instance pulls and pushes
  have hpull : ∀ inst ∈ L, (Mem.pullStart.eval ((memAir M).env inst) 0).msg =
      memStartMsg (inst.airval 0).val
        (inst.airval 1, inst.airval 5, inst.airval 6, inst.airval 3, inst.airval 4) := by
    intro inst _
    simp [BusTerm.eval, Mem.pullStart, memStartMsg, Mem.segmentNumber, Mem.isFirst,
      Mem.segmentPreviousAddr,
      Mem.segmentPreviousStep, Mem.segmentPreviousValue]
  have hpush : ∀ inst ∈ L, (Mem.pushEnd.eval ((memAir M).env inst) 0).msg =
      memStartMsg ((inst.airval 0).val + 1)
        (0, inst.airval 9, inst.airval 10, inst.airval 7, inst.airval 8) := by
    intro inst _
    simp [BusTerm.eval, Mem.pushEnd, memStartMsg, Mem.segmentNumber, Mem.segmentLastAddr,
      Mem.segmentLastStep,
      Mem.segmentLastValue]
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, -⟩ := chain_of_counts_mod L (p - 1)
    (fun inst => (inst.airval 0).val) (fun inst => decide (inst.airval 2 = 1))
    (fun inst => (inst.airval 1, inst.airval 5, inst.airval 6, inst.airval 3, inst.airval 4))
    (fun inst => (0, inst.airval 9, inst.airval 10, inst.airval 7, inst.airval 8))
    memStartMsg
    (fun inst => (Mem.pullStart.eval ((memAir M).env inst) 0).msg)
    (fun inst => (Mem.pushEnd.eval ((memAir M).env inst) 0).msg)
    (1, 0, 0, 0, 0) hseg hlen hinj hwrap hpull hpush hcount
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_⟩
  · simpa [Prod.ext_iff] using h0 inst hinst hs
  · simpa [Prod.ext_iff] using (hlink i hi j hj hs).2

/-- **The log.** In an accepted proof, over a field `p > 2³⁹`, if the selected rows of its Mem
instances have addresses below `2³²` and steps below `2³⁸`, which the memory bus gives
(`ziskSystem_mem_accessBounds`), the Mem segments can be put in order, and their accesses, in that
order, form one log from the start: sorted by address and step, each read returning the value of the
access before it at its address, or 0. -/
theorem ziskSystem_memLog (N M : ℕ) (prog : Program) (hprog : prog.Valid p) (hp : 2 ^ 39 < p)
    (hM : 0 < M) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M prog hprog).system.Accepts publics w)
    (hbound : ∀ inst ∈ w.instances (memIndex N M prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32 ∧ Mem.stepVal inst i < 2 ^ 38) :
    ∃ order : List (Instance (ZMod p)), (w.instances (memIndex N M prog hprog)).Perm order ∧
      LogFrom (0, 0) none (order.flatMap (Mem.accesses M)) := by
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_memSegments N M prog hprog hM publics w accepts
  -- the segments in order
  obtain ⟨order, hperm, hmap⟩ :=
    exists_perm_of_segments _ (fun inst : Instance (ZMod p) => (inst.airval 0).val) n hlt hex huniq
  have hseg : ∀ k (hk : k < order.length), (order[k].airval 0).val = k := by
    intro k hk
    have := congrArg (·[k]?) hmap
    have hn : k < n := by
      have := congrArg List.length hmap
      simp only [List.length_map, List.length_range] at this
      omega
    simpa [hk, hn] using this
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ w.instances (memIndex N M prog hprog) :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  refine ⟨order, hperm, ?_⟩
  -- segment by segment: the log so far is from the start, and the next segment starts where it
  -- stands
  have key : ∀ k ≤ order.length, LogFrom (0, 0) none ((order.take k).flatMap (Mem.accesses M)) ∧
      ∀ hk : k < order.length,
        Mem.Carries (((order.take k).flatMap (Mem.accesses M)).getLast?.or none)
          (order[k].airval 5) (order[k].airval 6) (order[k].airval 3) (order[k].airval 4) ∧
        (order[k].airval 1 = 1 →
          ((order.take k).flatMap (Mem.accesses M)).getLast?.or none = none) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨trivial, fun hk => ?_⟩
      obtain ⟨-, e3, e4, e5, e6⟩ := h0 _ (hmem 0 hk) (hseg 0 hk)
      simp [Mem.Carries, e3, e4, e5, e6]
    | succ k ih =>
      intro hk
      obtain ⟨hlog, hcar⟩ := ih (by omega)
      obtain ⟨hc, hf⟩ := hcar (by omega)
      obtain ⟨hb, hcon⟩ := ziskSystem_mem N M prog hprog publics w accepts (hmem k (by omega))
      obtain ⟨hseglog, hout⟩ := Mem.memAir_segment hp hM hcon hb (hbound _ (hmem k (by omega))) hc hf
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
        List.flatMap_singleton, logFrom_append, List.getLast?_append, Option.or_assoc]
      refine ⟨⟨hlog, hseglog⟩, fun hk' => ?_⟩
      -- the next segment starts where this one ended
      obtain ⟨e1, e3, e4, e5, e6⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk')
        (by rw [hseg, hseg])
      rw [e3, e4, e5, e6, e1]
      exact ⟨hout, fun h => absurd h zero_ne_one⟩
  simpa using (key order.length le_rfl).1

end Zisk
