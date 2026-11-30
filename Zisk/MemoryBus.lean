import Mathlib.Algebra.BigOperators.Fin
import Zisk.Segments
import Zisk.Airs.Mem.Relays

/-!
# The Memory Bus

Main assumes its loads and stores on the memory bus; the memories prove their accesses there, Mem
the RAM's log and InputData the reads of the inputs; MemAlignByte and MemAlign relay: each of their
ops proves one access and assumes the words it reads and writes. The bus carries no predicate: it
is a counted bus, and System Soundness gives that the messages pushed there are the messages pulled
(`ziskSystem_memMsgPerm`).

So the bus resolves (`ziskSystem_resolve`, by `PilLean.resolve`): each access of Main is a tree of
ops whose leaves are messages the memories push, each used once, and the other messages they push
are reads of ops that only feed each other, which cannot write (`PilLean.closed_pulls_no_store`).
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
lemma msgAccess_accessMsg {x : MemAccess (ZMod p × ZMod p)} (ha : x.addr < p) (hs : x.step < p) :
    msgAccess (accessMsg x) = x := by
  have hp := (Fact.out : 2 ^ 36 < p)
  have h12 : (MEMORY_LOAD_OP : ZMod p) ≠ MEMORY_STORE_OP := fun h => by
    have := natCast_inj (p := p) (by simp [MEMORY_LOAD_OP]; omega)
      (by simp [MEMORY_STORE_OP]; omega) h
    simp [MEMORY_LOAD_OP, MEMORY_STORE_OP] at this
  obtain ⟨wr, a, s, v0, v1⟩ := x
  cases wr <;> simp_all [msgAccess, accessMsg, Nat.mod_eq_of_lt]

/-! ## The Whole System -/

section
variable {N M : ℕ} {hM : 0 < M} {prog : Program} {hprog : prog.Valid p} {publics : ℕ → ZMod p}
  {w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)}

/-- The messages Main assumes on the memory bus. -/
abbrev mainMsgs (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (mainIndex N M hM prog hprog)).flatMap (Main.msgs N)

/-- The accesses the memories prove. -/
abbrev memAccesses (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)) :
    List (MemAccess (ZMod p × ZMod p)) :=
  (w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M) ++
    (w.instances (inputDataIndex N M hM prog hprog)).flatMap (InputData.accesses M)

/-- The messages the memories prove on the memory bus. -/
abbrev memMsgs (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (memAccesses w).map (fun x => accessMsg (toBytes x)) ++
    (w.instances (romDataIndex N M hM prog hprog)).flatMap (RomData.msgs M)

/-- What the ROM pulls from the memory bus. -/
abbrev romPulls (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p)) :
    List (Array (ZMod p)) :=
  (w.instances (romIndex N M hM prog hprog)).flatMap fun _ => prog.dataMsgs

/-- What the relays push on the memory bus: MemAlignByte's, then MemAlign's. -/
abbrev relayPushes (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (publics : ℕ → ZMod p) : List (Array (ZMod p)) :=
  (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap (MemAlignByte.pushes MEMORY_BUS_ID) ++
    (w.instances (memAlignIndex N M hM prog hprog)).flatMap (MemAlign.pushes MEMORY_BUS_ID publics)

/-- What the relays pull from the memory bus: MemAlignByte's, then MemAlign's. -/
abbrev relayPulls (w : (ziskSystem (p := p) N M hM prog hprog).system.Witness (ZMod p))
    (publics : ℕ → ZMod p) : List (Array (ZMod p)) :=
  (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap (MemAlignByte.pulls MEMORY_BUS_ID) ++
    (w.instances (memAlignIndex N M hM prog hprog)).flatMap (MemAlign.pulls MEMORY_BUS_ID publics)

/-- **The memory bus, as messages.** What Main, the ROM and the relays pull is what the memories
and the relays push, up to order, and fewer than `p` messages. This is System Soundness on a counted
bus: by their ledgers, Mem, InputData and RomData push their accesses, Main pulls its own, the ROM
the words of the program's data, the relays push their accesses and pull their words, and nothing
else is on the bus. -/
theorem ziskSystem_memMsgPerm
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    (mainMsgs w ++ romPulls w ++ relayPulls w publics).Perm (memMsgs w ++ relayPushes w publics) ∧
      (mainMsgs w ++ romPulls w ++ relayPulls w publics).length < p := by
  -- no global term is on the memory bus
  have hglobal : ∀ x ∈ (ziskSystem (p := p) N M hM prog hprog).system.globalInteractions publics,
      x.busId ≠ MEMORY_BUS_ID := by
    intro x hx
    simp only [System.globalInteractions, FormalSystem.system, ziskSystem, List.map_append,
      List.mem_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;>
      simp [BusTerm.eval, Main.initialState, Main.finalState, Mem.memoryStart,
        InputData.inputStart, RomData.romDataStart, publicOutputTerm, MEMORY_BUS_ID,
        MAIN_CONTINUATION_BUS_ID, MEMORY_CONTINUATION_BUS_ID, ROM_DATA_CONTINUATION_BUS_ID,
        OPERATION_BUS_ID]
  -- the AIRs that push and pull on the memory bus
  set pushers := [memIndex N M hM prog hprog, inputDataIndex N M hM prog hprog,
    romDataIndex N M hM prog hprog, memAlignByteIndex N M hM prog hprog,
    memAlignIndex N M hM prog hprog] with hpushers
  set pullers := [mainIndex N M hM prog hprog, romIndex N M hM prog hprog,
    memAlignByteIndex N M hM prog hprog, memAlignIndex N M hM prog hprog] with hpullers
  have hpushN : pushers.Nodup := by
    simp [hpushers, memIndex, inputDataIndex, romDataIndex, memAlignByteIndex, memAlignIndex]
  have hpullN : pullers.Nodup := by
    simp [hpullers, mainIndex, romIndex, memAlignByteIndex, memAlignIndex]
  have hpush : ∀ j, j ∉ pushers → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPushes MEMORY_BUS_ID publics inst =
        [] := by
    intro j hj inst
    simp only [hpushers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hj
    by_cases hm : j = mainIndex N M hM prog hprog
    · rw [hm]
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_main N M hM prog hprog).1,
        (ziskSystem_formal_main N M hM prog hprog).2.1, Main.pushes, MEMORY_BUS_ID,
        MAIN_CONTINUATION_BUS_ID]
    by_cases hr : j = romIndex N M hM prog hprog
    · rw [hr]
      simp [FormalAir.ledgerPushes, (ziskSystem_formal_rom N M hM prog hprog).1,
        (ziskSystem_formal_rom N M hM prog hprog).2.1]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · h1) (absurd · hm)
        (absurd · h4) (absurd · h5) (absurd · h2) (absurd · hr) (absurd · h3) publics inst).1
  have hpull : ∀ j, j ∉ pullers → ∀ inst,
      ((ziskSystem (p := p) N M hM prog hprog).formal j).ledgerPulls MEMORY_BUS_ID publics inst =
        [] := by
    intro j hj inst
    simp only [hpullers, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨h1, h2, h3, h4⟩ := hj
    by_cases hm : j = memIndex N M hM prog hprog
    · rw [hm]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_mem N M hM prog hprog).1,
        (ziskSystem_formal_mem N M hM prog hprog).2.2, Mem.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    by_cases hi : j = inputDataIndex N M hM prog hprog
    · rw [hi]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_inputData N M hM prog hprog).1,
        (ziskSystem_formal_inputData N M hM prog hprog).2.2, InputData.pulls, MEMORY_BUS_ID,
        MEMORY_CONTINUATION_BUS_ID]
    by_cases hd : j = romDataIndex N M hM prog hprog
    · rw [hd]
      simp [FormalAir.ledgerPulls, (ziskSystem_formal_romData N M hM prog hprog).1,
        (ziskSystem_formal_romData N M hM prog hprog).2.2, RomData.pulls, MEMORY_BUS_ID,
        ROM_DATA_CONTINUATION_BUS_ID]
    · exact (ziskSystem_ledger_eq_nil N M hM prog hprog j (absurd · hm) (absurd · h1)
        (absurd · h3) (absurd · h4) (absurd · hi) (absurd · h2) (absurd · hd) publics inst).2
  -- what each of them pushes and pulls there
  have hm : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => (Mem.accesses M inst).map fun x => accessMsg (toBytes x) := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_mem N M hM prog hprog).1,
      (ziskSystem_formal_mem N M hM prog hprog).2.1, Mem.pushes]
  have hin : ((ziskSystem (p := p) N M hM prog hprog).formal
      (inputDataIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => (InputData.accesses M inst).map fun x => accessMsg (toBytes x) := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_inputData N M hM prog hprog).1,
      (ziskSystem_formal_inputData N M hM prog hprog).2.1, InputData.pushes]
  have hrd : ((ziskSystem (p := p) N M hM prog hprog).formal
      (romDataIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      fun inst => RomData.msgs M inst := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_romData N M hM prog hprog).1,
      (ziskSystem_formal_romData N M hM prog hprog).2.1, RomData.pushes]
  have hn : ((ziskSystem (p := p) N M hM prog hprog).formal
      (mainIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      Main.msgs N := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_main N M hM prog hprog).1,
      (ziskSystem_formal_main N M hM prog hprog).2.2, Main.pulls, MEMORY_BUS_ID,
      MAIN_CONTINUATION_BUS_ID]
  have hr : ((ziskSystem (p := p) N M hM prog hprog).formal
      (romIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      fun _ => prog.dataMsgs := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_rom N M hM prog hprog).1,
      (ziskSystem_formal_rom N M hM prog hprog).2.2]
  have hbp : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignByteIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      MemAlignByte.pushes MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_memAlignByte N M hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hM prog hprog).2.1]
  have hbl : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignByteIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      MemAlignByte.pulls MEMORY_BUS_ID := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_memAlignByte N M hM prog hprog).1,
      (ziskSystem_formal_memAlignByte N M hM prog hprog).2.2]
  have hap : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignIndex N M hM prog hprog)).ledgerPushes MEMORY_BUS_ID publics =
      MemAlign.pushes MEMORY_BUS_ID publics := by
    funext inst
    simp [FormalAir.ledgerPushes, (ziskSystem_formal_memAlign N M hM prog hprog).1,
      (ziskSystem_formal_memAlign N M hM prog hprog).2.1]
  have hal : ((ziskSystem (p := p) N M hM prog hprog).formal
      (memAlignIndex N M hM prog hprog)).ledgerPulls MEMORY_BUS_ID publics =
      MemAlign.pulls MEMORY_BUS_ID publics := by
    funext inst
    simp [FormalAir.ledgerPulls, (ziskSystem_formal_memAlign N M hM prog hprog).1,
      (ziskSystem_formal_memAlign N M hM prog hprog).2.2]
  obtain ⟨h, hlen⟩ := ziskSystem_matched accepts (bus := MEMORY_BUS_ID) (by simp)
  have e1 := System.Witness.pushed_perm_list w publics MEMORY_BUS_ID _ pushers hpushN hpush
  have e2 := System.Witness.pulled_perm_list w publics MEMORY_BUS_ID _ pullers hpullN hpull
  rw [pushesOn_eq_nil hglobal, List.nil_append] at e1
  rw [pullsOn_eq_nil hglobal, List.nil_append] at e2
  simp only [hpushers, hpullers, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e1 e2
  rw [hm, hin, hrd, hbp, hap] at e1
  rw [hn, hr, hbl, hal] at e2
  refine ⟨?_, ?_⟩
  · have e := (e2.symm.trans h.symm).trans e1
    simp only [mainMsgs, romPulls, memMsgs, memAccesses, relayPulls, relayPushes, List.map_append,
      List.map_flatMap, List.append_assoc] at e ⊢
    exact e
  · rw [e2.length_eq] at hlen
    simp only [mainMsgs, romPulls, relayPulls, List.length_append] at hlen ⊢
    omega

/-- **The ops of an accepted proof.** The byte ops of MemAlignByte and the accesses of MemAlign,
each meaning what it says, push and pull, up to order, what the relays push and pull. -/
theorem ziskSystem_ops
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ O : List (MemOp p), (∀ o ∈ O, o.Valid) ∧ (relayPushes w publics).Perm (O.map MemOp.push) ∧
      (relayPulls w publics).Perm (O.flatMap MemOp.pulls) := by
  have sound := (ziskSystem (p := p) N M hM prog hprog).soundness publics w accepts
  -- MemAlignByte's byte ops, instance by instance
  obtain ⟨Ob, hOb, hb1, hb2⟩ : ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
      (w.instances (memAlignByteIndex N M hM prog hprog)).flatMap
        (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs := by
    have spec := sound.2.1 (memAlignByteIndex N M hM prog hprog)
    suffices ∀ L : List (Instance (ZMod p)), (∀ inst ∈ L, MemAlignByteSpec inst) →
        ∃ O : List (ByteOp p), (∀ op ∈ O, op.Valid) ∧
          L.flatMap (MemAlignByte.pushes MEMORY_BUS_ID) = O.map ByteOp.msg ∧
          L.flatMap (MemAlignByte.pulls MEMORY_BUS_ID) = O.flatMap ByteOp.wordMsgs from this _ spec
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, rfl, rfl⟩
    | cons inst L ih =>
      obtain ⟨O, hO, h1, h2⟩ := ih fun i hi => hL i (by simp [hi])
      obtain ⟨O', hO', h1', h2'⟩ := hL inst (by simp)
      refine ⟨O' ++ O, fun op hop => ?_, by simp [h1, h1'], by simp [h2, h2']⟩
      rcases List.mem_append.1 hop with h | h
      · exact hO' op h
      · exact hO op h
  -- MemAlign's accesses, instance by instance
  obtain ⟨Oa, hOa, ha1, ha2⟩ : ∃ O : List (AlignOp p), (∀ op ∈ O, op.Valid) ∧
      ((w.instances (memAlignIndex N M hM prog hprog)).flatMap
        (MemAlign.pushes MEMORY_BUS_ID publics)).Perm (O.map AlignOp.msg) ∧
      ((w.instances (memAlignIndex N M hM prog hprog)).flatMap
        (MemAlign.pulls MEMORY_BUS_ID publics)).Perm (O.flatMap AlignOp.wordMsgs) := by
    have spec := sound.2.1 (memAlignIndex N M hM prog hprog)
    suffices ∀ L : List (Instance (ZMod p)), (∀ inst ∈ L, MemAlignSpec publics inst) →
        ∃ O : List (AlignOp p), (∀ op ∈ O, op.Valid) ∧
          (L.flatMap (MemAlign.pushes MEMORY_BUS_ID publics)).Perm (O.map AlignOp.msg) ∧
          (L.flatMap (MemAlign.pulls MEMORY_BUS_ID publics)).Perm (O.flatMap AlignOp.wordMsgs) from
      this _ spec
    intro L hL
    induction L with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons inst L ih =>
      obtain ⟨O, hO, h1, h2⟩ := ih fun i hi => hL i (by simp [hi])
      obtain ⟨O', hO', h1', h2'⟩ := hL inst (by simp)
      refine ⟨O' ++ O, fun op hop => ?_, by simpa using h1'.append h1,
        by simpa using h2'.append h2⟩
      rcases List.mem_append.1 hop with h | h
      · exact hO' op h
      · exact hO op h
  refine ⟨Ob.map .byte ++ Oa.map .align, fun o ho => ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨op, hop, rfl⟩ | ⟨op, hop, rfl⟩
    · exact hOb op hop
    · exact hOa op hop
  · simp only [relayPushes]
    rw [hb1]
    simpa [List.map_append, List.map_map, Function.comp_def, MemOp.push] using
      (List.Perm.refl (Ob.map ByteOp.msg)).append ha1
  · simp only [relayPulls]
    rw [hb2]
    simpa [List.flatMap_append, List.flatMap_map, MemOp.pulls] using
      (List.Perm.refl (Ob.flatMap ByteOp.wordMsgs)).append ha2

/-- **The memory bus, resolved.** Each access Main assumes, and each word of the program's data the
ROM pulls, is resolved by a tree of ops down to messages the memories push (`T`); those, with some
others `G`, are the memories' messages, up to order; and none of the others is a write: they are
reads of ops that only feed each other. -/
theorem ziskSystem_resolve
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∃ T : List (Array (ZMod p) × List (Array (ZMod p))), ∃ G : List (Array (ZMod p)),
      (T.map Prod.fst).Perm (mainMsgs w ++ romPulls w) ∧ (∀ x ∈ T, Tree x.1 x.2) ∧
      (memMsgs w).Perm (T.flatMap Prod.snd ++ G) ∧
      ∀ g ∈ G, g[0]! ≠ (MEMORY_STORE_OP : ZMod p) := by
  classical
  obtain ⟨h, hlen⟩ := ziskSystem_memMsgPerm accepts
  obtain ⟨O, hO, hpush, hpull⟩ := ziskSystem_ops accepts
  have h' : (mainMsgs w ++ romPulls w ++ O.flatMap MemOp.pulls).Perm
      (memMsgs w ++ O.map MemOp.push) :=
    ((List.Perm.append_left _ hpull.symm).trans h).trans (List.Perm.append_left _ hpush)
  obtain ⟨T, G, O', hT, hres, hMem, hsub, hcl, hG⟩ :=
    resolve MemOp.push MemOp.pulls MemOp.Valid (memMsgs w) O.length O le_rfl
      (mainMsgs w ++ romPulls w) hO h'
  refine ⟨T, G, hT, hres, hMem, fun g hg hs => ?_⟩
  -- the ops that only feed each other: fewer than `p`, as each pulls something
  have hOlen : ∀ L : List (MemOp p), L.length ≤ (L.flatMap MemOp.pulls).length := by
    intro L
    induction L with
    | nil => simp
    | cons o L ih =>
      have := List.length_pos_of_ne_nil (MemOp.pulls_ne_nil o)
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have hlenO : O'.length < p := by
    have h1 := hsub.length_le
    have h2 := hOlen O
    have h3 := hpull.length_eq
    have h4 : (relayPulls w publics).length ≤
        (mainMsgs w ++ romPulls w ++ relayPulls w publics).length := by
      simp only [List.length_append]; omega
    omega
  -- an op that pulls a write pushes a write, one step before
  have hp2 : 2 < p := by have := (Fact.out : 2 ^ 36 < p); omega
  have hst : ∀ o ∈ O', ∀ q ∈ MemOp.pulls o, q[0]! = (MEMORY_STORE_OP : ZMod p) →
      (MemOp.push o)[0]! = (MEMORY_STORE_OP : ZMod p) ∧ q[2]! = (MemOp.push o)[2]! + 1 := by
    intro o _ q hq hs
    cases o with
    | align op =>
      simp only [MemOp.pulls, MemOp.push, AlignOp.wordMsgs] at hq ⊢
      rw [(AlignOp.msg_get op).1, (AlignOp.msg_get op).2.2.1]
      split_ifs at hq with h2 hw hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl | rfl | rfl <;>
        simp_all [AlignOp.opCode, (load_ne_store hp2)]
    | byte op =>
      simp only [MemOp.pulls, MemOp.push, ByteOp.wordMsgs] at hq ⊢
      rw [(ByteOp.msg_get op).1, (ByteOp.msg_get op).2.2.1]
      split_ifs at hq with hw <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl <;>
        simp_all [ByteOp.opCode, ByteOp.wordMsg, (load_ne_store hp2)]
  exact closed_pulls_no_store MemOp.push MemOp.pulls (fun q => q[0]! = (MEMORY_STORE_OP : ZMod p))
    (fun q => q[2]!) O' hlenO hcl hst g (hG g hg) hs

/-- **The memories' messages are word accesses.** Each is a load or a store of 8 bytes at a byte
address `8 n` with `n < 2²⁹`. -/
theorem ziskSystem_memLeaf (hpM : M * 2 ^ 38 + 2 ^ 34 < p)
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    ∀ ℓ ∈ (memAccesses w).map (fun x => accessMsg (toBytes x)), LeafMsg ℓ ∧
      ∃ x : MemAccess (ZMod p × ZMod p),
      x.addr < 2 ^ 29 ∧ ℓ = accessMsg (toBytes x) ∧ x ∈ memAccesses w := by
  have hb := internal_addrs
  have hi := input_internal_addrs
  intro ℓ hℓ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hℓ
  have ha : x.addr < 2 ^ 29 := by
    rcases List.mem_append.1 hx with hx' | hx'
    · obtain ⟨inst, hinst, hx'⟩ := List.mem_flatMap.1 hx'
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hx'
      obtain ⟨hi', -⟩ := List.mem_filter.1 hi'
      obtain ⟨hb', hr, -⟩ := ziskSystem_mem_bounds accepts inst hinst
      have := Mem.addr_le hpM hM (accepts.1 _ inst hinst) hb' hr i (List.mem_range.1 hi')
      simp only [Mem.access]; omega
    · have := ((ziskSystem_inputs N M hM prog hprog (by nlinarith) publics w accepts).1 x hx').2.2
      omega
  refine ⟨⟨by simp [accessMsg], ?_, by simp [accessMsg], x.addr, ha, by simp [accessMsg, toBytes]⟩,
    x, ha, rfl, hx⟩
  simp only [accessMsg]
  split_ifs <;> simp

/-- **No two writes among the memories' messages share an address and a step**, by the clock of
Mem's log, with `M · 2³⁹ + 2⁴⁰ < p`. -/
theorem ziskSystem_memKeys (hpM : M * 2 ^ 39 + 2 ^ 40 < p)
    (accepts :
      (ziskSystem (p := p) N M hM prog hprog).system.Accepts publics w prog.romCommitment) :
    WriteKeys (memMsgs w) := by
  have hp34 : M * 2 ^ 38 + 2 ^ 34 < p :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num)) hpM
  have hb := internal_addrs
  have haddr : ∀ inst ∈ w.instances (memIndex N M hM prog hprog), ∀ i < M,
      inst.witness 6 i = 1 → Mem.addrVal inst i < 2 ^ 32 := by
    intro inst hinst i hi _
    obtain ⟨hb', hr, -⟩ := ziskSystem_mem_bounds accepts inst hinst
    have := Mem.addr_le hp34 hM (accepts.1 _ inst hinst) hb' hr i hi
    omega
  have hclock := ziskSystem_memClock N M hM prog hprog hpM publics w accepts haddr
  -- the accesses, their addresses below `2³²`
  have hbound : ∀ x ∈ (w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M),
      x.addr < 2 ^ 32 := by
    intro x hx
    obtain ⟨inst, hinst, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨hi, hs⟩ := List.mem_filter.1 hi
    exact haddr inst hinst i (List.mem_range.1 hi) (by simpa using hs)
  have e : (w.instances (memIndex N M hM prog hprog)).flatMap (Mem.entries M) =
      ((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map Mem.entry := by
    rw [List.map_flatMap]; rfl
  rw [e, List.pairwise_map] at hclock
  have hp := (Fact.out : 2 ^ 36 < p)
  -- Mem's messages have distinct keys
  have hram : ((((w.instances (memIndex N M hM prog hprog)).flatMap (Mem.accesses M)).map
      fun x => accessMsg (toBytes x)).map leafKey).Nodup := by
    rw [List.Nodup, List.map_map, List.pairwise_map]
    refine hclock.imp_of_mem fun {x y} hx hy hxy hk => ?_
    have hxa := hbound x hx
    have hya := hbound y hy
    simp only [Function.comp_apply, leafKey, accessMsg, toBytes, Prod.mk.injEq] at hk
    simp only [Array.getElem!_eq_getD, Array.getD] at hk
    simp at hk
    obtain ⟨ha, hs⟩ := hk
    have ha' : x.addr = y.addr := by
      rcases ha with ha | h8
      · exact natCast_inj (p := p) (by omega) (by omega) ha
      · exfalso
        have := natCast_inj (p := p) (m := 8) (n := 0) (by omega) (by omega) (by simpa using h8)
        omega
    exact hxy ha' hs
  -- InputData's are reads
  have hin : ((((w.instances (inputDataIndex N M hM prog hprog)).flatMap
      (InputData.accesses M)).map fun x => accessMsg (toBytes x)).filter
        fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ hℓ hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hℓ
    obtain ⟨inst, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    simp only [accessMsg, toBytes, InputData.access, Bool.false_eq_true, ↓reduceIte] at hs
    exact load_ne_store (p := p) (by omega) (by simpa using hs)
  -- RomData's are initializations and loads
  have hrd : (((w.instances (romDataIndex N M hM prog hprog)).flatMap (RomData.msgs M)).filter
      fun ℓ => ℓ[0]! = (MEMORY_STORE_OP : ZMod p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ℓ hℓ hs
    obtain ⟨inst, hinst, hℓ⟩ := List.mem_flatMap.1 hℓ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hℓ
    have hi' := List.mem_range.1 (List.mem_filter.1 hi).1
    have hb := RomData.eval_bool (accepts.1 _ inst hinst) (x := RomData.addrChange)
      (by simp [romDataAir]) hi'
    simp only [RomData.addrChange,
      Air.eval_witness_cur _ _ (show i < (romDataAir M).N from hi')] at hb
    have hs' : inst.witness 0 i * 3 + 1 = ((2 : ℕ) : ZMod p) := by
      simpa [RomData.rowMsg, MEMORY_STORE_OP] using hs
    rcases hb with h | h <;> rw [h] at hs' <;> norm_num at hs'
    · have := natCast_inj (p := p) (m := 1) (n := 2) (by omega) (by omega) (by exact_mod_cast hs')
      omega
    · have := natCast_inj (p := p) (m := 4) (n := 2) (by omega) (by omega) (by exact_mod_cast hs')
      omega
  unfold WriteKeys
  rw [memMsgs, memAccesses, List.map_append, List.filter_append, List.filter_append, hin, hrd,
    List.append_nil, List.append_nil]
  exact hram.sublist ((List.filter_sublist).map _)

end

end Zisk
