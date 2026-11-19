import Mathlib.Algebra.BigOperators.Fin
import Zisk.Segments

/-!
# The memory bus

Main assumes its loads and stores on the memory bus; Mem proves its log there, and MemAlignByte the
accesses of one byte, from the words it reads and writes. The bus carries no predicate: it is a
counted bus, and System Soundness gives that the messages pushed there are the messages pulled
(`ziskSystem_memMsgPerm`). Split by width (`ziskSystem_memSplit`): Main's accesses of one byte
are those of the byte ops of MemAlignByte, and Main's other accesses, with the words the byte ops
read and write, are those Mem holds (`ziskSystem_memPerm`), at the words that hold them
(`ziskSystem_memPermWords`). Every access of Main is of 8 bytes or of one
(`ziskSystem_mainWidths`).

A word access travels as the message `[op, addr, step, 8, ...value]` (`accessMsg`), at a byte
address, and is read back from it (`msgAccess`) when its address and step are below `p`. Mem's word
addresses are below `2²⁹` by its region checks, and its steps below `2³⁹`: each of its accesses is
one Main makes, at a step of the run, or a byte op's, at its step or the one after
(`ziskSystem_mem_accessBounds`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-- An access, read back from its message. -/
def msgAccess (m : Array (ZMod p)) : MemAccess (ZMod p × ZMod p) :=
  ⟨decide (m[0]! = (MEMORY_STORE_OP : ZMod p)), m[1]!.val, m[2]!.val, (m[4]!, m[5]!)⟩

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

/-! ## Accesses by width

Main's accesses are of 8 bytes (served by Mem) or of 1 byte (served by MemAlignByte); a byte op of
MemAlignByte reads, and may write back, the word that holds its byte.
-/

namespace Main

/-- The accesses of an instance that are not of one byte, row by row. -/
def wordAccs (N : ℕ) (inst : Instance (ZMod p)) : List (MemAccess (ZMod p × ZMod p)) :=
  (List.range N).flatMap fun j => ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map Prod.fst

/-- The messages of the accesses of an instance of one byte, row by row. -/
def byteMsgs (N : ℕ) (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  (List.range N).flatMap fun j =>
    ((rowAccessesW N inst j).filter fun y => y.2 = 1).map fun y => accessMsgW y.1 y.2

end Main

namespace ByteOp

/-- The accesses to its word a byte op makes, at its byte address: the read at its step and, if it
writes, the write one step later. -/
def wordAccs (op : ByteOp p) : List (MemAccess (ZMod p × ZMod p)) :=
  ⟨false, (op.addr * 8).val, op.step.val, op.before⟩ ::
    if op.write then [⟨true, (op.addr * 8).val, (op.step + 1).val, op.after⟩] else []

omit [Fact (2 ^ 36 < p)] in
/-- The messages of its accesses to its word are its word messages. -/
theorem wordAccs_msgs (op : ByteOp p) : op.wordAccs.map accessMsg = op.wordMsgs := by
  cases h : op.write <;>
    simp [wordAccs, wordMsgs, wordMsg, accessMsg, opCode, h]

end ByteOp

/-- The width of a message on the memory bus, its fourth field. -/
def msgWidth (m : Array (ZMod p)) : Option (ZMod p) := m[3]?

omit [Fact (2 ^ 36 < p)] in
/-- Main's messages split into those of one byte and those of a word. -/
theorem Main.msgs_split (N : ℕ) (inst : Instance (ZMod p)) :
    ((Main.msgs N inst).filter fun m => msgWidth m = some 1) = Main.byteMsgs N inst ∧
    ((Main.msgs N inst).filter fun m => msgWidth m ≠ some 1) =
      ((List.range N).flatMap fun j => ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map
        fun y => accessMsgW y.1 y.2) := by
  simp only [Main.msgs, Main.byteMsgs, Main.rowMsgs, List.filter_flatMap, List.filter_map]
  constructor <;> congr 1 <;> funext j <;> congr 1 <;> simp [Function.comp_def, msgWidth, accessMsgW]

/-! ## The whole system -/

section
variable {N M : ℕ} {hM : 0 < M} {prog : Program} {hprog : prog.Valid p} {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)}

/-- **The memory bus, as messages.** What Mem and MemAlignByte push is what Main and MemAlignByte
pull, up to order. This is System Soundness on a counted bus: by their ledgers, Mem pushes its
accesses, MemAlignByte its byte accesses, Main pulls its accesses, MemAlignByte its words, and
nothing else is on the bus. -/
theorem ziskSystem_memMsgPerm
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.msgs N) ++
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pulls MEMORY_BUS_ID)).Perm
      ((((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
        fun x => accessMsg (toBytes x)) ++
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pushes MEMORY_BUS_ID)) := by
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
  have hmemB : memIndex N M hM prog hprog ≠ memAlignByteIndex N M hM prog hprog := by
    simp [memIndex, memAlignByteIndex]
  have hmainB : mainIndex N M hM prog hprog ≠ memAlignByteIndex N M hM prog hprog := by
    simp [mainIndex, memAlignByteIndex]
  -- Mem and MemAlignByte push, Main pushes nothing, and the other AIRs have no ledger
  have hpush : ∀ j, j ≠ memIndex N M hM prog hprog → j ≠ memAlignByteIndex N M hM prog hprog →
      ∀ inst, ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPushes MEMORY_BUS_ID inst =
        [] := by
    intro j hj hj'' inst
    by_cases hj' : j = mainIndex N M hM prog hprog
    · rw [hj']
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hM prog hprog).1,
        (ziskSystem_formal_main N M hM prog hprog).2.1, Main.pushes, MEMORY_BUS_ID,
        MAIN_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hj) (absurd · hj')
        (absurd · hj'') inst).1
  -- Main and MemAlignByte pull, Mem pulls nothing, and the other AIRs have no ledger
  have hpull : ∀ j, j ≠ mainIndex N M hM prog hprog → j ≠ memAlignByteIndex N M hM prog hprog →
      ∀ inst, ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPulls MEMORY_BUS_ID inst =
        [] := by
    intro j hj hj'' inst
    by_cases hj' : j = memIndex N M hM prog hprog
    · rw [hj']
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hM prog hprog).1,
        (ziskSystem_formal_mem N M hM prog hprog).2.2, Mem.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hj') (absurd · hj)
        (absurd · hj'') inst).2
  have hm : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID =
      fun inst => (Mem.accesses M inst).map fun x => accessMsg (toBytes x) := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hM prog hprog).1,
      (ziskSystem_formal_mem N M hM prog hprog).2.1, Mem.pushes]
  have hn : ((ziskSystem (p := p) N M hM prog hprog).formal
      (mainIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID =
      fun inst => Main.msgs N inst := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hM prog hprog).1,
      (ziskSystem_formal_main N M hM prog hprog).2.2, Main.pulls, MEMORY_BUS_ID,
      MAIN_CONTINUATION_BUS_ID]
  have hbp : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignByteIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID =
      MemAlignByte.pushes MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_memAlignByte N M hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hM prog hprog).2.1]
  have hbl : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignByteIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID =
      MemAlignByte.pulls MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_memAlignByte N M hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hM prog hprog).2.2]
  have h := (ziskSystem_matched accepts (bus := MEMORY_BUS_ID) (by simp)).1
  have e1 := System.Witness.pushed_perm_pair w publics MEMORY_BUS_ID _ hmemB hpush
  have e2 := System.Witness.pulled_perm_pair w publics MEMORY_BUS_ID _ hmainB hpull
  rw [pushesOn_eq_nil hglobal, hm, hbp, List.nil_append] at e1
  rw [pullsOn_eq_nil hglobal, hn, hbl, List.nil_append] at e2
  rw [List.map_flatMap]
  exact (e2.symm.trans h.symm).trans e1

/-- The byte ops of an accepted proof: every MemAlignByte instance is a list of valid byte ops, and
together they push and pull what all MemAlignByte instances push and pull. -/
theorem ziskSystem_byteOps
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs := by
  have spec := ((ziskSystem (p := p) N M hM prog hprog).soundness
    (ziskSystem_ordered N M hM prog hprog) publics w accepts).2.1
    (memAlignByteIndex N M hM prog hprog)
  -- instance by instance
  suffices ∀ L : List (Instance (ZMod p)), (∀ inst ∈ L, MemAlignByteSpec inst) →
      ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
        L.flatMap (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
        L.flatMap (MemAlignByte.pulls MEMORY_BUS_ID) =
          O.flatMap ByteOp.wordMsgs from this _ spec
  intro L hL
  induction L with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons inst L ih =>
    obtain ⟨O, hO, h1, h2⟩ := ih fun i hi => hL i (by simp [hi])
    obtain ⟨O', hO', h1', h2'⟩ := hL inst (by simp)
    refine ⟨O' ++ O, fun op hop => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hop with h | h
      · exact hO' op h
      · exact hO op h
    · simp [h1, h1']
    · simp [h2, h2']

/-- `8 ≠ 1` in the field. -/
theorem eight_ne_one : (8 : ZMod p) ≠ 1 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  intro h
  have := natCast_inj (p := p) (m := 8) (n := 1) (by omega) (by omega) (by simpa using h)
  omega

/-- **The memory bus, split by width.** Given the byte ops `O` of the proof: Main's accesses of
one byte are, up to order, the accesses of `O`; and Main's other accesses with the words `O` reads
and writes are, up to order, the accesses Mem holds. -/
theorem ziskSystem_memSplit
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {O : List (ByteOp p)}
    (hpush : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg)
    (hpull : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs) :
    ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.byteMsgs N)).Perm
        (O.map ByteOp.msg) ∧
    (((w.instances (mainIndex N M hM prog hprog)).flatMap fun inst =>
        (List.range N).flatMap fun j => ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map
          fun y => accessMsgW y.1 y.2) ++ O.flatMap ByteOp.wordMsgs).Perm
      (((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
        fun x => accessMsg (toBytes x)) := by
  have h := ziskSystem_memMsgPerm accepts
  rw [hpush, hpull] at h
  have w8 (x : MemAccess (ZMod p × ZMod p)) : msgWidth (accessMsg x) = some 8 := rfl
  have wb (op : ByteOp p) : msgWidth op.msg = some 1 := rfl
  have ww (op : ByteOp p) : ∀ m ∈ op.wordMsgs, msgWidth m = some 8 := by
    intro m hm
    simp only [ByteOp.wordMsgs, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rfl
    · split_ifs at hm <;> simp at hm; subst hm; rfl
  have h81 : (some (8 : ZMod p)) ≠ some 1 := by simpa using eight_ne_one
  have fB1 : ((O.flatMap ByteOp.wordMsgs).filter fun m => msgWidth m = some 1) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by
      obtain ⟨op, -, hm⟩ := List.mem_flatMap.1 hm
      simp [ww op m hm, h81]
  have fB2 : ((O.flatMap ByteOp.wordMsgs).filter fun m => msgWidth m ≠ some 1) =
      O.flatMap ByteOp.wordMsgs :=
    List.filter_eq_self.2 fun m hm => by
      obtain ⟨op, -, hm⟩ := List.mem_flatMap.1 hm
      simp [ww op m hm, h81]
  have fM1 : ((((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
      fun x => accessMsg (toBytes x)).filter fun m => msgWidth m = some 1) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
      simp [w8, h81]
  have fM2 : ((((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
      fun x => accessMsg (toBytes x)).filter fun m => msgWidth m ≠ some 1) =
      (((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
        fun x => accessMsg (toBytes x)) :=
    List.filter_eq_self.2 fun m hm => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
      simp [w8, h81]
  have fP1 : ((O.map ByteOp.msg).filter fun m => msgWidth m = some 1) = O.map ByteOp.msg :=
    List.filter_eq_self.2 fun m hm => by
      obtain ⟨op, -, rfl⟩ := List.mem_map.1 hm
      simp [wb]
  have fP2 : ((O.map ByteOp.msg).filter fun m => msgWidth m ≠ some 1) = [] :=
    List.filter_eq_nil_iff.2 fun m hm => by
      obtain ⟨op, -, rfl⟩ := List.mem_map.1 hm
      simp [wb]
  have fA1 : (((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.msgs N)).filter
      fun m => msgWidth m = some 1) = (w.instances (mainIndex N M hM prog hprog)).flatMap
        (Main.byteMsgs N) := by
    rw [List.filter_flatMap]
    exact List.flatMap_congr fun inst _ => (Main.msgs_split N inst).1
  have fA2 : (((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.msgs N)).filter
      fun m => msgWidth m ≠ some 1) = (w.instances (mainIndex N M hM prog hprog)).flatMap
        fun inst => (List.range N).flatMap fun j =>
          ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map
            fun y => accessMsgW y.1 y.2 := by
    rw [List.filter_flatMap]
    exact List.flatMap_congr fun inst _ => (Main.msgs_split N inst).2
  constructor
  · have := h.filter fun m => msgWidth m = some 1
    rwa [List.filter_append, List.filter_append, fA1, fB1, fM1, fP1, List.append_nil,
      List.nil_append] at this
  · have := h.filter fun m => msgWidth m ≠ some 1
    rwa [List.filter_append, List.filter_append, fA2, fB2, fM2, fP2, List.append_nil] at this

/-- **Main's accesses are of one byte or of a word.** Every access Main makes that is not of one
byte matches one Mem pushes, of 8 bytes. -/
theorem ziskSystem_mainWidths
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N M hM prog hprog), ∀ j < N,
      ∀ y ∈ Main.rowAccessesW N inst j, y.2 = 8 ∨ y.2 = 1 := by
  intro inst hinst j hj y hy
  by_cases h1 : y.2 = 1
  · exact .inr h1
  left
  obtain ⟨O, -, hpush, hpull⟩ := ziskSystem_byteOps accepts
  have hmem : accessMsgW y.1 y.2 ∈ ((w.instances (mainIndex N M hM prog hprog)).flatMap fun inst =>
      (List.range N).flatMap fun j => ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map
        fun y => accessMsgW y.1 y.2) ++ O.flatMap ByteOp.wordMsgs :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨inst, hinst, List.mem_flatMap.2
      ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using h1⟩, rfl⟩⟩⟩)
  obtain ⟨z, -, e⟩ := List.mem_map.1 ((ziskSystem_memSplit accepts hpush hpull).2.subset hmem)
  have := congrArg (·[3]?) e
  simpa [accessMsg, accessMsgW] using this.symm

/-- Main's messages that are not of one byte are those of its word accesses. -/
theorem ziskSystem_mainWordMsgs
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ((w.instances (mainIndex N M hM prog hprog)).flatMap fun inst =>
        (List.range N).flatMap fun j => ((Main.rowAccessesW N inst j).filter fun y => y.2 ≠ 1).map
          fun y => accessMsgW y.1 y.2) =
      ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.wordAccs N)).map accessMsg := by
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro inst hinst
  rw [Main.wordAccs, List.map_flatMap]
  apply List.flatMap_congr
  intro j hj
  rw [List.map_map]
  apply List.map_congr_left
  intro y hy
  obtain ⟨hy, h1⟩ := List.mem_filter.1 hy
  have := ziskSystem_mainWidths accepts inst hinst j (List.mem_range.1 hj) y hy
  simp only [decide_eq_true_eq] at h1
  rcases this with h | h
  · simp [h]
  · exact absurd h h1

/-- Main's accesses are at steps below `2³⁸`, for `0 < N ≤ MAX_STEPS` rows per instance. -/
theorem ziskSystem_mainAccess_bounds (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (mainIndex N M hM prog hprog), ∀ x ∈ Main.accesses N inst,
      x.step < 2 ^ 38 := by
  intro inst hinst x hx
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
  have hj := List.mem_range.1 hj
  have spec := ziskSystem_main_spec accepts inst hinst
  -- the step: `1 + 4 * STEP + k`, with `STEP` below `MAX_STEPS`
  have hseg := steps_le_max hN hN_max (spec.segment hN)
  have hmax : MAX_STEPS = 2 ^ 36 := rfl
  have hjN : (inst.airval 1).val * N + j < 2 ^ 36 := by omega
  simp only [Main.rowAccesses, Main.rowAccessesW, List.map_append, List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> split_ifs at hx <;> simp at hx <;> subst hx <;>
    simp only [Main.memStepVal] <;> omega

/-- Every byte op is one Main pulls: its step is a step of Main's accesses, below `2³⁸`. -/
theorem ziskSystem_opStep (hp : 2 ^ 40 < p) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {O : List (ByteOp p)}
    (hbytes : ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.byteMsgs N)).Perm
      (O.map ByteOp.msg)) :
    ∀ op ∈ O, op.step.val < 2 ^ 38 := by
  intro op hop
  obtain ⟨inst, hinst, hm⟩ := List.mem_flatMap.1 (hbytes.symm.subset (List.mem_map_of_mem hop))
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
  have hy' := (List.mem_filter.1 hy).1
  have hs := ziskSystem_mainAccess_bounds hN hN_max accepts inst hinst y.1
    (List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨y, hy', rfl⟩⟩)
  have := congrArg (·[2]?) e
  simp only [accessMsgW, ByteOp.msg] at this
  simp at this
  rw [← this, val_natCast_of_lt (by omega)]
  exact hs

/-- **What bounds Mem's accesses.** The selected rows of Mem have word addresses below `2²⁹`, by
its region checks, with fewer than `(p - 2³⁴) / 2³⁸` rows per instance (`Mem.addr_le`); and steps
below `2³⁹`, as every access Mem holds is one Main makes, at a step of the run, or a byte op's, at
its step or the one after. -/
theorem ziskSystem_mem_accessBounds (hp40 : 2 ^ 40 < p) (hpM : M * 2 ^ 38 + 2 ^ 34 < p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w) :
    ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M, inst.witness 6 i = 1 →
      Mem.addrVal inst i < 2 ^ 29 ∧ Mem.stepVal inst i < 2 ^ 39 := by
  have hp := (Fact.out : 2 ^ 36 < p)
  intro inst hinst i hi hs
  obtain ⟨hb, hr⟩ := ziskSystem_mem_bounds accepts inst hinst
  -- the address, by the region checks
  have ha := Mem.addr_le hpM hM (accepts.1 _ inst hinst) hb hr i hi
  refine ⟨by omega, ?_⟩
  -- its message is that of an access of Main, or of a byte op
  obtain ⟨O, -, hpush, hpull⟩ := ziskSystem_byteOps accepts
  obtain ⟨hbytes, hwords⟩ := ziskSystem_memSplit accepts hpush hpull
  have hw' : O.flatMap ByteOp.wordMsgs = (O.flatMap ByteOp.wordAccs).map accessMsg := by
    rw [List.map_flatMap]; exact List.flatMap_congr fun op _ => (ByteOp.wordAccs_msgs op).symm
  rw [ziskSystem_mainWordMsgs accepts, hw', ← List.map_append] at hwords
  have hmem : accessMsg (toBytes (Mem.access inst i)) ∈
      ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
        fun x => accessMsg (toBytes x) :=
    List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨inst, hinst,
      List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simp [hs]⟩, rfl⟩⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (hwords.symm.subset hmem)
  have es := congrArg (·[2]?) e
  simp only [accessMsg, toBytes, Mem.access] at es
  simp at es
  have hs' : Mem.stepVal inst i < p := ZMod.val_lt _
  -- its step: below `2³⁸` for Main, at most `2³⁸` for a byte op
  have hy : y.step < 2 ^ 39 := by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨jnst, hjnst, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, hj, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := ziskSystem_mainAccess_bounds hN hN_max accepts jnst hjnst z.1
        (List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨z, (List.mem_filter.1 hz).1, rfl⟩⟩)
      omega
    · obtain ⟨op, hop, hy⟩ := List.mem_flatMap.1 hy
      have hst := ziskSystem_opStep hp40 hN hN_max accepts hbytes op hop
      simp only [ByteOp.wordAccs, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp only; omega
      · split_ifs at hy <;> simp at hy
        subst hy
        simp only
        have : (op.step + 1).val ≤ op.step.val + 1 := by
          rw [ZMod.val_add]
          refine (Nat.mod_le _ _).trans ?_
          have : Fact (1 < p) := ⟨by omega⟩
          rw [ZMod.val_one]
        omega
  have e2 : y.step = Mem.stepVal inst i := natCast_inj (by omega) hs' es
  omega

/-- **The memory bus.** In an accepted proof, with `0 < N ≤ MAX_STEPS` rows per Main instance and
over a field `p > 2⁴⁰`, the accesses of Main that are not of one byte, with the words the byte ops
`O` read and write, are those Mem holds, at the byte addresses of their words, up to order. -/
theorem ziskSystem_memPerm (hp40 : 2 ^ 40 < p) (hpM : M * 2 ^ 38 + 2 ^ 34 < p) (hN : 0 < N)
    (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {O : List (ByteOp p)}
    (hpush : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg)
    (hpull : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs) :
    ((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.wordAccs N) ++
        O.flatMap ByteOp.wordAccs).Perm
      (((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map toBytes) := by
  -- read back, the accesses themselves
  have back (l : List (MemAccess (ZMod p × ZMod p))) (hl : ∀ x ∈ l, x.addr < p ∧ x.step < p) :
      (l.map accessMsg).map msgAccess = l := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    apply List.map_congr_left
    intro x hx
    exact msgAccess_accessMsg (hl x hx).1 (hl x hx).2
  obtain ⟨-, hwords⟩ := ziskSystem_memSplit accepts hpush hpull
  have hw' : O.flatMap ByteOp.wordMsgs = (O.flatMap ByteOp.wordAccs).map accessMsg := by
    rw [List.map_flatMap]; exact List.flatMap_congr fun op _ => (ByteOp.wordAccs_msgs op).symm
  rw [ziskSystem_mainWordMsgs accepts, hw', ← List.map_append,
    show (fun x => accessMsg (toBytes x)) = (accessMsg (p := p)) ∘ toBytes from rfl,
    ← List.map_map] at hwords
  have := hwords.map msgAccess
  rwa [back, back] at this
  · -- Mem's word addresses are below `2²⁹`, so their byte addresses below `2³²`
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨inst, hinst, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hi, hs⟩ := List.mem_filter.1 hi
    obtain ⟨ha, hst⟩ := ziskSystem_mem_accessBounds hp40 hpM hN hN_max accepts inst hinst i
      (List.mem_range.1 hi) (by simpa using hs)
    simp only [toBytes, Mem.access]
    exact ⟨by omega, by omega⟩
  · -- Main's are field values with steps below `2³⁸`, and the byte ops' field values
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨inst, hinst, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy' := (List.mem_filter.1 hy).1
      have hs := ziskSystem_mainAccess_bounds hN hN_max accepts inst hinst y.1
        (List.mem_flatMap.2 ⟨j, hj, List.mem_map.2 ⟨y, hy', rfl⟩⟩)
      refine ⟨?_, by omega⟩
      simp only [Main.rowAccessesW, List.mem_append] at hy'
      rcases hy' with (hy' | hy') | hy' <;> split_ifs at hy' <;> simp at hy' <;> subst hy' <;>
        exact ZMod.val_lt _
    · obtain ⟨op, -, hx⟩ := List.mem_flatMap.1 hx
      simp only [ByteOp.wordAccs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
      · split_ifs at hx <;> simp at hx
        subst hx
        exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

/-- **The words are aligned.** Every word access of Main and of the byte ops is one Mem holds, at
the byte address of its word: a multiple of 8, below `2³²`. -/
theorem ziskSystem_wordAccess_aligned (hp40 : 2 ^ 40 < p) (hpM : M * 2 ^ 38 + 2 ^ 34 < p)
    (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {O : List (ByteOp p)}
    (hpush : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg)
    (hpull : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs) :
    ∀ x ∈ (w.instances (mainIndex N M hM prog hprog)).flatMap (Main.wordAccs N) ++
        O.flatMap ByteOp.wordAccs, x.addr % 8 = 0 ∧ x.addr < 2 ^ 32 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1
    ((ziskSystem_memPerm hp40 hpM hN hN_max accepts hpush hpull).subset hx)
  obtain ⟨jnst, hjnst, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hi, hs⟩ := List.mem_filter.1 hi
  obtain ⟨ha, -⟩ := ziskSystem_mem_accessBounds hp40 hpM hN hN_max accepts jnst hjnst i
    (List.mem_range.1 hi) (by simpa using hs)
  simp only [toBytes, Mem.access]
  omega

/-- **The memory bus, word by word.** The word accesses of Main and of the byte ops, at the words
that hold them, are those Mem holds, up to order. -/
theorem ziskSystem_memPermWords (hp40 : 2 ^ 40 < p) (hpM : M * 2 ^ 38 + 2 ^ 34 < p) (hN : 0 < N)
    (hN_max : N ≤ MAX_STEPS)
    (accepts : (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w)
    {O : List (ByteOp p)}
    (hpush : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg)
    (hpull : (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
      (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs) :
    (((w.instances (mainIndex N M hM prog hprog)).flatMap (Main.wordAccs N) ++
        O.flatMap ByteOp.wordAccs).map toWords).Perm
      ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)) := by
  have := (ziskSystem_memPerm hp40 hpM hN hN_max accepts hpush hpull).map toWords
  rwa [List.map_map, show toWords ∘ toBytes = (id : MemAccess (ZMod p × ZMod p) → _) from
    funext toWords_toBytes, List.map_id] at this

end

end Zisk
