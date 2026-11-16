import Mathlib.Algebra.BigOperators.Fin
import Zisk.Segments

/-!
# The memory bus

Main assumes its loads and stores on the memory bus, and Mem proves its log there. The bus carries
no predicate: it is a counted bus, and System Soundness gives that the messages pushed there are the
messages pulled. By the ledgers of Main and Mem, the accesses Main makes and the accesses Mem holds
are the same, up to order (`ziskSystem_memPerm`).

An access travels as the message `[op, addr, step, ...value]` (`accessMsg`), and is read back from
it (`msgAccess`) when its address and step are below `p`.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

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

/-! ## The whole system -/

section
variable {N M : ℕ} {hM : 0 < M} {prog : Program} {hprog : prog.Valid p} {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)}

/-- On the memory bus, every message Main pulls is pushed by Mem as many times: the messages of
Main's accesses are those of Mem's, up to order. This is System Soundness on a counted bus: by their
ledgers, Mem pushes its accesses there, Main pulls its own, and nothing else is on the bus. -/
theorem ziskSystem_memMsgPerm
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    (((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.accesses N)).map accessMsg).Perm
      (((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map accessMsg) := by
  -- no global term is on the memory bus
  have hglobal : ∀ x ∈ (ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics,
      x.busId ≠ MEMORY_BUS_ID := by
    intro x hx
    simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
      List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
    rcases hx with (rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;>
      simp [BusTerm.eval, Main.initialState, Main.finalState, Mem.memoryStart, publicOutputTerm,
        MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, OPERATION_BUS_ID]
  -- Mem pushes its accesses, Main pushes nothing, and the other AIRs have no ledger
  have hpush : ∀ j, j ≠ memIndex N M hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPushes MEMORY_BUS_ID inst = [] := by
    intro j hj inst
    by_cases hj' : j = mainIndex N M hM prog hprog
    · rw [hj']
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hM prog hprog).1,
        (ziskSystem_formal_main N M hM prog hprog).2.1, Main.pushes, MEMORY_BUS_ID,
        MAIN_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hj) (absurd · hj') inst).1
  -- Main pulls its accesses, Mem pulls nothing, and the other AIRs have no ledger
  have hpull : ∀ j, j ≠ mainIndex N M hM prog hprog → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPulls MEMORY_BUS_ID inst = [] := by
    intro j hj inst
    by_cases hj' : j = memIndex N M hM prog hprog
    · rw [hj']
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hM prog hprog).1,
        (ziskSystem_formal_mem N M hM prog hprog).2.2, Mem.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hj') (absurd · hj) inst).2
  have hm : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID =
      fun inst => (Mem.accesses M inst).map accessMsg := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hM prog hprog).1,
      (ziskSystem_formal_mem N M hM prog hprog).2.1, Mem.pushes]
  have hn : ((ziskSystem (p := p) N M hM prog hprog).formal
      (mainIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID =
      fun inst => (Main.accesses N inst).map accessMsg := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hM prog hprog).1,
      (ziskSystem_formal_main N M hM prog hprog).2.2, Main.pulls, MEMORY_BUS_ID, MAIN_CONTINUATION_BUS_ID]
  have h := (ziskSystem_matched accepts (bus := MEMORY_BUS_ID) (by simp)).1
  rw [System.Witness.pushed_eq_single _ _ _ _ _ hpush,
    System.Witness.pulled_eq_single _ _ _ _ _ hpull, pushesOn_eq_nil hglobal,
    pullsOn_eq_nil hglobal, hm, hn, List.nil_append, List.nil_append] at h
  rw [List.map_flatMap, List.map_flatMap]
  exact h.symm

/-- Main's accesses are at 32-bit addresses, the instruction's offsets, and at steps below `2³⁸`,
for `0 < N ≤ MAX_STEPS` rows per instance. -/
theorem ziskSystem_mainAccess_bounds (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N M hM prog hprog), ∀ x ∈ Main.accesses N inst,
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
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 32 ∧ Mem.stepVal inst i < 2 ^ 38 := by
  intro inst hinst i hi hs
  -- its message is that of an access Main makes
  have hmem : accessMsg (Mem.access inst i) ∈
      ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map accessMsg :=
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
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.accesses N)).Perm
      ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)) := by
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
