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

/-- How many times `m` is among the images of `l`: how many of its elements `f` maps to `m`. -/
theorem count_map_eq_countP {α β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (l : List α)
    (f : α → β) (m : β) : (l.map f).count m = l.countP fun a => f a = m := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro x _
  simp

/-- How many times `m` is among the images of the elements of `l` that `c` does not drop. -/
theorem count_flatMap_ite {α β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (l : List α)
    (c : α → Prop) [DecidablePred c] (f : α → β) (m : β) :
    (l.flatMap fun a => if c a then [] else [f a]).count m =
      l.countP fun a => decide (c a) = false ∧ f a = m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : c a <;> simp [h, ih, List.count_cons, List.countP_cons]

/-! ## Main's segments -/

/-- `[k, 0, pc, c0, c1]`: segment `k` starts at `pc`, with result `(c0, c1)`. -/
def segStartMsg (k : ℕ) (b : ZMod p × ZMod p × ZMod p) : Array (ZMod p) :=
  #[(k : ZMod p), 0, b.1, b.2.1, b.2.2]

/-- `[0, 1, pc, c0, c1]`: the run ends at `pc`, with result `(c0, c1)`. -/
def segEndMsg (b : ZMod p × ZMod p × ZMod p) : Array (ZMod p) := #[0, 1, b.1, b.2.1, b.2.2]

/-- What a Main instance of an accepted proof establishes: its spec and its constraints, with the
proof's public inputs. -/
theorem ziskSystem_main (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (mainIndex N M hM prog hprog)) :
    MainSpec N prog publics inst ∧ (mainAir N).ConstraintsHold publics inst :=
  ⟨ziskSystem_main_spec accepts inst hinst, accepts.1 _ inst hinst⟩

/-- The segments of an accepted proof form one chain: its Main instances are numbered
`0, …, n - 1`, one each; segment 0 starts at `BOOT_ADDR` with `c = 0`; each starts where the one
before ended; and only the last one, `n - 1`, is the last, and ends at `END_PC_ADDR` with
`c = 0`. -/
theorem ziskSystem_segments (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (mainIndex N M hM prog hprog), (inst.airval 1).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (mainIndex N M hM prog hprog), (inst.airval 1).val = k) ∧
      (∀ k, (w.instances (mainIndex N M hM prog hprog)).countP (fun inst => (inst.airval 1).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (mainIndex N M hM prog hprog), (inst.airval 1).val = 0 →
        inst.airval 2 = (BOOT_ADDR : ZMod p) ∧ inst.airval 3 = 0 ∧ inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (mainIndex N M hM prog hprog), ∀ j ∈ w.instances (mainIndex N M hM prog hprog),
        (j.airval 1).val = (i.airval 1).val + 1 →
        j.airval 2 = i.airval 5 ∧ j.airval 3 = i.airval 6 ∧ j.airval 4 = i.airval 7) ∧
      (∀ inst ∈ w.instances (mainIndex N M hM prog hprog),
        inst.airval 0 = 1 ↔ (inst.airval 1).val + 1 = n) ∧
      (∀ inst ∈ w.instances (mainIndex N M hM prog hprog), inst.airval 0 = 1 →
        inst.airval 5 = (END_PC_ADDR : ZMod p) ∧ inst.airval 6 = 0 ∧ inst.airval 7 = 0) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (mainIndex N M hM prog hprog) with hL
  -- every Main instance: its segment number is in range, and its last flag a boolean
  have hseg : ∀ inst ∈ L, (inst.airval 1).val < MAX_STEPS / N := by
    intro inst hinst
    have := (ziskSystem_main N M hM prog hprog publics w accepts hinst).1.segment hN
    have : 1 ≤ MAX_STEPS / N := (Nat.one_le_div_iff hN).2 hN_max
    omega
  have hbool : ∀ inst ∈ L, inst.airval 0 = 0 ∨ inst.airval 0 = 1 := by
    intro inst hinst
    have hc := (ziskSystem_main N M hM prog hprog publics w accepts hinst).2
    simpa [isLastSegment] using eval_bool hc (x := isLastSegment) (by simp [mainAir]) hN
  have hK : MAX_STEPS / N < p := by
    have := Nat.div_le_self MAX_STEPS N
    simp only [MAX_STEPS, MAIN_STEP_BITS] at this ⊢
    omega
  have one_ne := one_ne_neg_one (p := p) (by omega)
  -- by the ledgers, the global start and every segment's end are pushed on the continuation bus,
  -- and the global end and every segment's start are pulled
  have hother : ∀ j, j ≠ mainIndex N M hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPushes MAIN_CONTINUATION_BUS_ID
        publics inst = [] ∧
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPulls MAIN_CONTINUATION_BUS_ID
        publics inst = [] :=
    fun j hj => ziskSystem_ledger_eq_nil N M hM prog hprog j (fun _ => by decide) (absurd · hj)
      (fun _ => by decide) (fun _ => by decide) publics
  have epush : w.pushed publics MAIN_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPushes
        MAIN_CONTINUATION_BUS_ID publics) =
      segStartMsg 0 ((BOOT_ADDR : ZMod p), 0, 0) ::
        L.map fun inst => (pushEnd.eval ((mainAir N).env publics inst) 0).msg := by
    have hg : pushesOn MAIN_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics) =
        [segStartMsg 0 ((BOOT_ADDR : ZMod p), 0, 0)] := by
      simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, publicOutputTerm, segStartMsg, System.globalEnv, one_ne.symm,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hM prog hprog).formal
        (mainIndex N M hM prog hprog)).ledgerPushes MAIN_CONTINUATION_BUS_ID publics =
        fun inst => [(pushEnd.eval ((mainAir N).env publics inst) 0).msg] := by
      funext inst
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hM prog hprog).1,
        (ziskSystem_formal_main N M hM prog hprog).2.1, Main.pushes]
    rw [System.Witness.pushed_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).1, hg, hl,
      ← List.map_eq_flatMap]
    rfl
  have epull : w.pulled publics MAIN_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPulls
        MAIN_CONTINUATION_BUS_ID publics) =
      segEndMsg ((END_PC_ADDR : ZMod p), 0, 0) ::
        L.map fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg := by
    have hg : pullsOn MAIN_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics) =
        [segEndMsg ((END_PC_ADDR : ZMod p), 0, 0)] := by
      simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, publicOutputTerm, segEndMsg, System.globalEnv, one_ne,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hM prog hprog).formal
        (mainIndex N M hM prog hprog)).ledgerPulls MAIN_CONTINUATION_BUS_ID publics =
        fun inst => [(pullStart.eval ((mainAir N).env publics inst) 0).msg] := by
      funext inst
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hM prog hprog).1,
        (ziskSystem_formal_main N M hM prog hprog).2.2, Main.pulls]
    rw [System.Witness.pulled_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).2, hg, hl,
      ← List.map_eq_flatMap]
    rfl
  -- on the continuation bus, every message is pushed as many times as it is pulled
  have hcount : ∀ m : Array (ZMod p),
      (if segStartMsg 0 ((BOOT_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => (pushEnd.eval ((mainAir N).env publics inst) 0).msg = m) =
        (if segEndMsg ((END_PC_ADDR : ZMod p), 0, 0) = m then 1 else 0) +
          L.countP (fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg = m) := by
    intro m
    have h := ((ziskSystem_matched accepts (bus := MAIN_CONTINUATION_BUS_ID) (by simp)).1).count_eq m
    rw [epush, epull, List.count_cons, List.count_cons, count_map_eq_countP,
      count_map_eq_countP] at h
    simp only [beq_iff_eq] at h
    omega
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
  have hpull : ∀ inst ∈ L, (pullStart.eval ((mainAir N).env publics inst) 0).msg =
      segStartMsg (inst.airval 1).val (inst.airval 2, inst.airval 3, inst.airval 4) := by
    intro inst _
    simp [BusTerm.eval, pullStart, segStartMsg, segmentNumber, segmentInitialPc, segmentPreviousC]
  have hpush : ∀ inst ∈ L, (pushEnd.eval ((mainAir N).env publics inst) 0).msg =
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
    (fun inst => (pullStart.eval ((mainAir N).env publics inst) 0).msg)
    (fun inst => (pushEnd.eval ((mainAir N).env publics inst) 0).msg)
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

/-- What a Mem instance of an accepted proof establishes: its range bounds, the bound on the step
it hands on, and its constraints; `ziskSystem_mem_bounds` also gives its region. -/
theorem ziskSystem_mem (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {inst : Instance (ZMod p)} (hinst : inst ∈ w.instances (memIndex N M hM prog hprog)) :
    MemBounds M inst ∧ MemLastStep M inst ∧ (memAir M).ConstraintsHold publics inst :=
  ⟨(ziskSystem_mem_bounds accepts inst hinst).1, (ziskSystem_mem_bounds accepts inst hinst).2.2,
    accepts.1 _ inst hinst⟩

/-- The Mem segments of an accepted proof form one chain: its Mem instances are numbered
`0, …, n - 1`, one each; segment 0 is the first, and starts from the empty log; and each other
starts where the one before ended. -/
theorem ziskSystem_memSegments (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (publics : ℕ → ZMod p) (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∃ n, 0 < n ∧
      (∀ inst ∈ w.instances (memIndex N M hM prog hprog), (inst.airval 0).val < n) ∧
      (∀ k < n, ∃ inst ∈ w.instances (memIndex N M hM prog hprog), (inst.airval 0).val = k) ∧
      (∀ k, (w.instances (memIndex N M hM prog hprog)).countP (fun inst => (inst.airval 0).val = k)
        ≤ 1) ∧
      (∀ inst ∈ w.instances (memIndex N M hM prog hprog), (inst.airval 0).val = 0 →
        inst.airval 1 = 1 ∧ inst.airval 5 = 0 ∧ inst.airval 6 = 0 ∧ inst.airval 3 = 0 ∧
          inst.airval 4 = 0) ∧
      (∀ i ∈ w.instances (memIndex N M hM prog hprog), ∀ j ∈ w.instances (memIndex N M hM prog hprog),
        (j.airval 0).val = (i.airval 0).val + 1 →
        j.airval 1 = 0 ∧ j.airval 5 = i.airval 9 ∧ j.airval 6 = i.airval 10 ∧
          j.airval 3 = i.airval 7 ∧ j.airval 4 = i.airval 8) := by
  have hp := (Fact.out : 2 ^ 36 < p)
  set L := w.instances (memIndex N M hM prog hprog) with hL
  -- every Mem instance: its segment number is a field element
  have hseg : ∀ inst ∈ L, (inst.airval 0).val ≤ p - 1 := by
    intro inst _
    have := ZMod.val_lt (inst.airval 0)
    omega
  have one_ne := one_ne_neg_one (p := p) (by omega)
  -- by the ledgers, the memory start and the end of every segment but the last are pushed on the
  -- memory continuation bus, and the start of every segment is pulled
  have hother : ∀ j, j ≠ memIndex N M hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPushes MEMORY_CONTINUATION_BUS_ID
        publics inst =
        [] ∧
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPulls MEMORY_CONTINUATION_BUS_ID
        publics inst =
        [] :=
    fun j hj => ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hj) (fun _ => by decide)
      (fun _ => by decide) (fun _ => by decide) publics
  have epush : w.pushed publics MEMORY_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPushes
        MEMORY_CONTINUATION_BUS_ID publics) =
      memStartMsg 0 (1, 0, 0, 0, 0) :: L.flatMap fun inst =>
        if inst.airval 2 =
          1 then [] else [(Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg] := by
    have hg : pushesOn MEMORY_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics) =
        [memStartMsg 0 (1, 0, 0, 0, 0)] := by
      simp [pushesOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, publicOutputTerm, memStartMsg, System.globalEnv,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hM prog hprog).formal
        (memIndex N M hM prog hprog)).ledgerPushes MEMORY_CONTINUATION_BUS_ID publics = fun inst =>
        if inst.airval 2 =
          1 then [] else [(Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg] := by
      funext inst
      by_cases h : inst.airval 2 = 1 <;>
        simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hM prog hprog).1,
          (ziskSystem_formal_mem N M hM prog hprog).2.1, Mem.pushes, h, MEMORY_BUS_ID,
          MEMORY_CONTINUATION_BUS_ID]
    rw [System.Witness.pushed_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).1, hg, hl]
    rfl
  have epull : w.pulled publics MEMORY_CONTINUATION_BUS_ID (fun k =>
      ((ziskSystem (p := p) N M hM prog hprog).formal k).ledgerPulls
        MEMORY_CONTINUATION_BUS_ID publics) =
      L.map fun inst => (Mem.pullStart.eval ((memAir M).env publics inst) 0).msg := by
    have hg : pullsOn MEMORY_CONTINUATION_BUS_ID
        ((ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics) = [] := by
      simp [pullsOn, System.globalInteractions, FormalSystem.system, ziskSystem, List.filter_map,
        Function.comp_def, BusTerm.eval, BusKind.sign, Main.initialState, Main.finalState,
        Mem.memoryStart, publicOutputTerm, one_ne, MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID,
        OPERATION_BUS_ID]
    have hl : ((ziskSystem (p := p) N M hM prog hprog).formal
        (memIndex N M hM prog hprog)).ledgerPulls MEMORY_CONTINUATION_BUS_ID publics =
        fun inst => [(Mem.pullStart.eval ((memAir M).env publics inst) 0).msg] := by
      funext inst
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hM prog hprog).1,
        (ziskSystem_formal_mem N M hM prog hprog).2.2, Mem.pulls]
    rw [System.Witness.pulled_eq_single _ _ _ _ _ fun j hj inst => (hother j hj inst).2, hg, hl,
      ← List.map_eq_flatMap]
    rfl
  -- on the memory continuation bus, every message is pushed as many times as it is pulled
  have hcount : ∀ m : Array (ZMod p),
      (if memStartMsg 0 (1, 0, 0, 0, 0) = m then 1 else 0) +
          L.countP (fun inst => decide (inst.airval 2 = 1) = false ∧
            (Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg = m) =
        L.countP (fun inst => (Mem.pullStart.eval ((memAir M).env publics inst) 0).msg = m) := by
    intro m
    have h := ((ziskSystem_matched accepts (bus := MEMORY_CONTINUATION_BUS_ID) (by simp)).1).count_eq m
    rw [epush, epull, List.count_cons, count_flatMap_ite, count_map_eq_countP] at h
    simp only [beq_iff_eq] at h
    omega
  -- fewer than `p` interactions on the bus: a pull per segment
  have hlen : L.length ≤ p - 1 := by
    have h := (ziskSystem_matched accepts (bus := MEMORY_CONTINUATION_BUS_ID) (by simp)).2
    rw [epull, List.length_map] at h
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
  have hpull : ∀ inst ∈ L, (Mem.pullStart.eval ((memAir M).env publics inst) 0).msg =
      memStartMsg (inst.airval 0).val
        (inst.airval 1, inst.airval 5, inst.airval 6, inst.airval 3, inst.airval 4) := by
    intro inst _
    simp [BusTerm.eval, Mem.pullStart, memStartMsg, Mem.segmentNumber, Mem.isFirst,
      Mem.segmentPreviousAddr,
      Mem.segmentPreviousStep, Mem.segmentPreviousValue]
  have hpush : ∀ inst ∈ L, (Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg =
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
    (fun inst => (Mem.pullStart.eval ((memAir M).env publics inst) 0).msg)
    (fun inst => (Mem.pushEnd.eval ((memAir M).env publics inst) 0).msg)
    (1, 0, 0, 0, 0) hseg hlen hinj hwrap hpull hpush hcount
  refine ⟨n, hn0, hlt, hex, huniq, fun inst hinst hs => ?_, fun i hi j hj hs => ?_⟩
  · simpa [Prod.ext_iff] using h0 inst hinst hs
  · simpa [Prod.ext_iff] using (hlink i hi j hj hs).2

/-- **The clock of the log.** In an accepted proof, with `M` rows per Mem instance and
`M · 2³⁹ + 2⁴⁰ < p`, if the selected rows of its Mem instances have addresses below `2³²`, which the
region checks give, then in the order of the Mem segments no address repeats a step: Mem holds at
most one access per address and step. -/
theorem ziskSystem_memClock (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    (haddr : ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32) :
    ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.entries M)).Pairwise
      DistinctSteps := by
  have hp : 2 ^ 40 < p := by omega
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_memSegments N M hM prog hprog publics w accepts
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
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ w.instances (memIndex N M hM prog hprog) :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  -- segment by segment: the clock so far, and the next segment starts after its last access
  have key : ∀ k ≤ order.length,
      ((order.take k).flatMap (Mem.entries M)).IsChain StepFollows ∧
      (∀ seg ∈ (order.take k).map (Mem.entries M), ∀ e ∈ seg.getLast?, e.2.val < 2 ^ 38) ∧
      ∀ hk : k < order.length, ∀ e, ((order.take k).flatMap (Mem.entries M)).getLast? = some e →
        e.1 < 2 ^ 32 ∧ order[k].airval 5 = (e.1 : ZMod p) ∧ order[k].airval 6 = e.2 ∧
          order[k].airval 1 = 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨hch, hl, hnext⟩ := ih (by omega)
      obtain ⟨hb, hls, hcon⟩ := ziskSystem_mem N M hM prog hprog publics w accepts (hmem k (by omega))
      have glast : ∀ l1 l2 : List (ℕ × ZMod p),
          (l1.getLast?.toList ++ l2).getLast? = (l1 ++ l2).getLast? := by
        intro l1 l2
        rw [List.getLast?_append, List.getLast?_append]
        cases l1.getLast? <;> simp
      rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append,
        List.flatMap_singleton]
      generalize hP : (order.take k).flatMap (Mem.entries M) = pre at hch hnext ⊢
      obtain ⟨hch', hout⟩ := Mem.memAir_entries hp hM hcon hb (haddr _ (hmem k (by omega)))
        (prev := pre.getLast?) (fun e he => hnext (by omega) e he)
      refine ⟨?_, ?_, fun hk' e he => ?_⟩
      · -- the chain: the prefix, then this segment after its last access
        rw [List.isChain_append]
        refine ⟨hch, ?_, fun x hx y hy => ?_⟩
        · cases hpre : pre.getLast? with
          | none => simpa [hpre] using hch'
          | some e =>
            rw [hpre, Option.toList_some, List.singleton_append] at hch'
            exact (List.isChain_cons.1 hch').2
        · rw [Option.mem_def] at hx
          rw [hx, Option.toList_some, List.singleton_append] at hch'
          exact (List.isChain_cons.1 hch').1 y hy
      · -- the last access of this segment is below `2³⁸`
        intro seg hseg' e he
        rw [List.map_append, List.mem_append] at hseg'
        rcases hseg' with hseg' | hseg'
        · exact hl seg hseg' e he
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hseg'
          subst hseg'
          have := hout e (by
            rw [glast, List.getLast?_append]
            simp only [Option.mem_def] at he
            rw [he]; simp)
          rw [← this.2.1]
          exact hls hM
      · -- the next segment starts after the last access so far
        obtain ⟨e1, e3, e4, -, -⟩ := hlink _ (hmem k (by omega)) _ (hmem (k + 1) hk')
          (by rw [hseg, hseg])
        obtain ⟨a9, a10, a32⟩ := hout e (by rw [glast]; exact he)
        exact ⟨a32, e3.trans a9, e4.trans a10, e1⟩
  obtain ⟨hch, hl, -⟩ := key order.length le_rfl
  rw [List.take_length] at hch hl
  have := steps_distinct (M := M) hpM (order.map (Mem.entries M))
    (fun seg hs => by
      obtain ⟨inst, -, rfl⟩ := List.mem_map.1 hs
      simp only [Mem.entries, Mem.accesses, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp))
    hl (by simpa [List.flatMap] using hch)
  replace this : ((order.flatMap (Mem.entries M))).Pairwise DistinctSteps := by
    simpa [List.flatMap] using this
  exact (List.Perm.pairwise_iff (fun h e => h e.symm ∘ Eq.symm) (hperm.flatMap_right _)).2 this

/-- **The log.** In an accepted proof, with `M` rows per Mem instance and `M · 2³⁸ + 2⁴⁰ < p`, if
the selected rows of its Mem instances have addresses below `2³²` and its writes steps below `2³⁹`,
which the region checks and the memory bus give, the Mem segments can be put in order, and the
accesses the log keeps (`Mem.keptAccesses`: all but reads past `2³⁹`), in that order, form one log
from the start: sorted by address and step, each read returning the value of the access before it
at its address, or 0. -/
theorem ziskSystem_memLog (N M : ℕ) (hM : 0 < M) (prog : Program) (hprog : prog.Valid p)
    (hpM : M * 2 ^ 38 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    (haddr : ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32)
    (hwrite : ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      inst.witness 5 i = 1 → Mem.stepVal inst i < 2 ^ 39) :
    ∃ order : List (Instance (ZMod p)), (w.instances (memIndex N M hM prog hprog)).Perm order ∧
      LogFrom (0, 0) none (order.flatMap (Mem.keptAccesses M)) := by
  obtain ⟨n, -, hlt, hex, huniq, h0, hlink⟩ :=
    ziskSystem_memSegments N M hM prog hprog publics w accepts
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
  have hmem : ∀ k (hk : k < order.length), order[k] ∈ w.instances (memIndex N M hM prog hprog) :=
    fun k hk => hperm.symm.subset (List.getElem_mem hk)
  refine ⟨order, hperm, ?_⟩
  -- segment by segment: the log so far is from the start, and the next segment starts where it
  -- stands
  have key : ∀ k ≤ order.length,
      LogFrom (0, 0) none ((order.take k).flatMap (Mem.keptAccesses M)) ∧
      ∀ hk : k < order.length,
        Mem.Carries (((order.take k).flatMap (Mem.keptAccesses M)).getLast?.or none)
          (order[k].airval 5) (order[k].airval 6) (order[k].airval 3) (order[k].airval 4) ∧
        (order[k].airval 1 = 1 →
          ((order.take k).flatMap (Mem.keptAccesses M)).getLast?.or none = none) := by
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
      obtain ⟨hb, hl, hcon⟩ := ziskSystem_mem N M hM prog hprog publics w accepts (hmem k (by omega))
      obtain ⟨hseglog, hout⟩ := Mem.memAir_segment hpM hM hcon hb hl (haddr _ (hmem k (by omega)))
        (hwrite _ (hmem k (by omega))) hc hf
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
