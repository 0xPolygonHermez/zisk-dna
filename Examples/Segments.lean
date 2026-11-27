import PilLean.Arguments.Chain
import PilLean.Security.BusTerm
import PilLean.Security.System
import PilLean.Std.Direct
import PilLean.Utils.ZMod

/-!
# Segments

A run split into segments, chained by counting.

```pil
airtemplate Segment(const int N = 1) {
    airval segment, is_last, start, end;

    is_last * (1 - is_last) === 0;
    end === start + 4;                    // the segment's work: four steps
    is_last * (end - total) === 0;        // the last segment ends at the public `total`

    direct_update_assumes(CONT_ID, [segment, start]);
    direct_update_proves(CONT_ID, [segment + 1, end], sel: 1 - is_last);
}

direct_global_update_proves(CONT_ID, [0, 0]);   // segment 0 starts at 0
```

Each instance is one segment of a run that counts steps: it starts at `start`, does four steps,
and ends at `end`. It pulls "segment `k` starts at `start`", and, unless it is the last, pushes
"segment `k + 1` starts at `end`". The global term pushes the start of segment 0.

A predicate cannot chain the segments. Read as facts, "segment 1 starts at 4" could be pulled by
two segments numbered 1, and each would see a true message; or by none, and the run could stop
early. What makes it one chain is counting: the bus is counted (`Channel.counted`), the AIR
declares what an instance pushes and pulls there (`segmentFormal`), and System Soundness gives
that every message is pushed as many times as it is pulled. From that, `chain_of_counts_mod` gives
segments numbered `0, …, n - 1`, one each, each starting where the one before ended, and only the
last one is the last. So in every accepted witness there are `n > 0` segments and `total = 4n`
(`segments_correct`).

The segment numbers are field elements, and are not range-checked: counted modulo `p`, segment
`p - 1` would push the start of segment 0. That cannot close a cycle, as a balanced bus has fewer
than `p` interactions, so there are fewer than `p` segments. ZisK's Mem relies on this; its Main
range-checks its segment numbers instead.
-/

namespace Examples.Segments

open PilLean

open PilLean.Std

open PilLean.Utils

/-- The bus ID of the continuation bus. -/
def CONT_BUS_ID : ℕ := 1

/-- The public input that the run must end at. -/
def TOTAL : ℕ := 0

variable {p : ℕ} [Fact p.Prime]

/-- The continuation bus: messages `[k, b]`, "segment `k` starts at `b`", with no predicate. -/
def contChannel : Channel (ZMod p) := Channel.counted "continuation" 2

namespace Segment

/-! Air values: `segment` (0), `is_last` (1), `start` (2), `end` (3). -/

def segment : Expr := .airval 0
def isLast : Expr := .airval 1
def start : Expr := .airval 2
def fin : Expr := .airval 3
def total : Expr := .pub TOTAL

/-- `is_last * (1 - is_last) === 0` -/
def lastBool : Expr := isLast * (1 - isLast)

/-- `end === start + 4` -/
def work : Expr := fin - (start + 4)

/-- `is_last * (end - total) === 0` -/
def ends : Expr := isLast * (fin - total)

/-- `direct_update_assumes(CONT_ID, [segment, start])` -/
def pullStart : BusTerm := directUpdateAssumes CONT_BUS_ID [segment, start]

/-- `direct_update_proves(CONT_ID, [segment + 1, end], sel: 1 - is_last)` -/
def pushNext : BusTerm := directUpdateProves CONT_BUS_ID [segment + 1, fin] (1 - isLast)

end Segment

open Segment in
/-- One segment of the run. -/
def segmentAir : Air where
  name := "Segment"
  N := 1
  witness := []
  airvals := ["segment", "is_last", "start", "end"]
  constraints := [lastBool, work, ends]
  busTerms := [pullStart, pushNext]

/-- `direct_global_update_proves(CONT_ID, [0, 0])`: segment 0 starts at 0. -/
def startTerm : BusTerm := { kind := .proves, busId := CONT_BUS_ID, msg := [0, 0] }

/-! ## The Segment, Sound and Counted -/

/-- Segment is sound for any rank: its only bus is counted, and asks nothing of a push. -/
theorem segmentAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h : channels CONT_BUS_ID = contChannel.toRaw) :
    segmentAir.Soundness channels rank fun _ _ => True := by
  intro _ _ _ _
  refine ⟨fun x hx _ => ?_, fun _ => trivial⟩
  obtain ⟨t, ht, ⟨-, i, -, rfl⟩ | ⟨-, rfl⟩⟩ := Air.mem_interactions_terms hx <;>
    simp only [segmentAir, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl <;> exact BusTerm.counted_requirements h

/-- What an instance pushes on the continuation bus: the start of the next segment, unless it is
the last. -/
def pushes (inst : Instance (ZMod p)) : List (Array (ZMod p)) :=
  if inst.airval 1 = 1 then [] else [#[inst.airval 0 + 1, inst.airval 3]]

/-- What an instance pulls from the continuation bus: its own start. -/
def pulls (inst : Instance (ZMod p)) : List (Array (ZMod p)) := [#[inst.airval 0, inst.airval 2]]

/-- The constraints of an instance, on its air values. -/
lemma segmentAir_constraints {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}
    (hc : segmentAir.ConstraintsHold publics inst) :
    (inst.airval 1 = 0 ∨ inst.airval 1 = 1) ∧ inst.airval 3 = inst.airval 2 + 4 ∧
      (inst.airval 1 = 1 → inst.airval 3 = publics TOTAL) := by
  open Segment in
  have h1 := hc lastBool (by simp [segmentAir]) 0 (by simp [segmentAir])
  have h2 := hc work (by simp [segmentAir]) 0 (by simp [segmentAir])
  have h3 := hc ends (by simp [segmentAir]) 0 (by simp [segmentAir])
  simp [lastBool, work, ends, isLast, start, fin, total, Air.env, sub_eq_zero] at h1 h2 h3
  refine ⟨h1.imp_right Eq.symm, h2, fun hl => ?_⟩
  simpa [hl] using h3

/-- On the continuation bus, an instance has multiplicities `0`, `1` and `-1` only, pushes
`pushes` and pulls `pulls`. -/
lemma segmentAir_ledger (hp : 2 < p) (publics : ℕ → ZMod p) (inst : Instance (ZMod p))
    (hc : segmentAir.ConstraintsHold publics inst) :
    UnitMultsOn CONT_BUS_ID (segmentAir.interactions publics inst) ∧
    (pushesOn CONT_BUS_ID (segmentAir.interactions publics inst)).Perm (pushes inst) ∧
    (pullsOn CONT_BUS_ID (segmentAir.interactions publics inst)).Perm (pulls inst) := by
  have h1 : (1 : ZMod p) ≠ -1 := one_ne_neg_one hp
  have h0 : (0 : ZMod p) ≠ -1 := by simp
  -- the instance pulls its start and pushes the next one with multiplicity `1 - is_last`
  have e : segmentAir.interactions publics inst =
      [⟨CONT_BUS_ID, -1 * 1, #[inst.airval 0, inst.airval 2]⟩,
        ⟨CONT_BUS_ID, 1 * (1 - inst.airval 1), #[inst.airval 0 + 1, inst.airval 3]⟩] := by
    simp [Air.interactions, Air.rowInteractions, Air.instanceInteractions, Air.rowTerms,
      Air.instanceTerms, segmentAir, Segment.pullStart, Segment.pushNext, BusTerm.eval,
      BusKind.sign, Segment.segment, Segment.start, Segment.fin, Segment.isLast, Air.env]
  rw [e]
  rcases (segmentAir_constraints hc).1 with hl | hl <;>
    simp [UnitMultsOn, pushesOn, pullsOn, pushes, pulls, hl, h1, h1.symm, h0]

/-! ## The System -/

/-- The channels: every bus is the continuation bus. -/
abbrev channels : Channels (ZMod p) := fun _ => contChannel.toRaw

/-- Segment, with its ledger on the continuation bus. -/
def segmentFormal (hp : 2 < p) : FormalAir (ZMod p) channels where
  air := segmentAir
  soundness rank _ := segmentAir_soundness _ rank rfl
  ledger := {
    buses := [CONT_BUS_ID]
    pushes _ _ := pushes
    pulls _ _ := pulls
    holds := by
      intro bus hbus publics inst hc _ _
      simp only [List.mem_singleton] at hbus
      subst hbus
      exact segmentAir_ledger hp publics inst hc }

/-- The system: the segments, and the global start of segment 0. -/
def segmentsSystem (hp : 2 < p) : FormalSystem (ZMod p) where
  channels := channels
  rank := fun _ _ => 0
  airs := [segmentFormal hp]
  ranked := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    trivial
  arity := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    intro t ht
    simp [segmentFormal, segmentAir, Segment.pullStart, Segment.pushNext] at ht
    rcases ht with rfl | rfl <;> rfl
  normal _ := inferInstanceAs (Channel.toRaw _).Normal
  globalTerms := [startTerm]
  globalArity := by
    simp [startTerm, contChannel, Channel.counted, Channel.toRaw]
  globalRequirements := by
    intro _ t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact BusTerm.counted_requirements rfl
  counted := by
    intro a ha _ _ _
    simp only [List.mem_singleton] at ha
    subst ha
    simp_all [segmentFormal]
  globalUnitMults := by
    intro _ _ _ x hx _
    simp [startTerm, BusTerm.eval, BusKind.sign] at hx
    subst hx
    simp

/-! ## The Run -/

/-- In every accepted witness, the segments form one chain from 0: there are `n > 0` of them,
and the run ends at `total = 4n`. -/
theorem segments_correct (hp : 2 < p) (publics : ℕ → ZMod p)
    (w : (segmentsSystem hp).system.Witness (ZMod p))
    (accepts : (segmentsSystem hp).system.Accepts publics w) :
    ∃ n, 0 < n ∧ (w.instances ⟨0, by simp [FormalSystem.system, segmentsSystem]⟩).length = n ∧
      publics TOTAL = ((4 * n : ℕ) : ZMod p) := by
  set L := w.instances ⟨0, by simp [FormalSystem.system, segmentsSystem]⟩ with hL
  have h1 : (1 : ZMod p) ≠ -1 := one_ne_neg_one hp
  -- every segment's constraints
  have hc : ∀ inst ∈ L, (inst.airval 1 = 0 ∨ inst.airval 1 = 1) ∧
      inst.airval 3 = inst.airval 2 + 4 ∧ (inst.airval 1 = 1 → inst.airval 3 = publics TOTAL) :=
    fun inst h => segmentAir_constraints (accepts.1 _ inst h)
  -- System Soundness, on the continuation bus: by the ledger, the global start and the segments'
  -- pushes are, up to order, the segments' pulls
  have matched := ((segmentsSystem hp).soundness publics w accepts).2.2 CONT_BUS_ID
    (by simp [FormalSystem.countedBuses, segmentsSystem, segmentFormal])
  have hpush : ((segmentsSystem hp).formal ⟨0, by simp [FormalSystem.system, segmentsSystem]⟩
      ).ledgerPushes CONT_BUS_ID publics = pushes := by
    funext inst
    simp [FormalSystem.formal, FormalAir.ledgerPushes, segmentsSystem, segmentFormal]
  have hpull : ((segmentsSystem hp).formal ⟨0, by simp [FormalSystem.system, segmentsSystem]⟩
      ).ledgerPulls CONT_BUS_ID publics = pulls := by
    funext inst
    simp [FormalSystem.formal, FormalAir.ledgerPulls, segmentsSystem, segmentFormal]
  -- the system has one AIR
  have hone : ∀ j : Fin (segmentsSystem hp).system.airs.length,
      j = ⟨0, by simp [FormalSystem.system, segmentsSystem]⟩ := fun j => Fin.ext (by
    have := j.2
    simp [FormalSystem.system, segmentsSystem] at this
    omega)
  rw [System.Witness.pushed_eq_single _ _ _ _ _ fun j hj => absurd (hone j) hj,
    System.Witness.pulled_eq_single _ _ _ _ _ fun j hj => absurd (hone j) hj] at matched
  beta_reduce at matched
  rw [hpush, hpull] at matched
  -- the global term pushes the start of segment 0, and pulls nothing
  have hg : (segmentsSystem hp).system.globalInteractions publics =
      [⟨CONT_BUS_ID, 1 * 1, #[0, 0]⟩] := by
    simp [System.globalInteractions, FormalSystem.system, segmentsSystem, startTerm, BusTerm.eval,
      BusKind.sign]
  have ep : (pushes : Instance (ZMod p) → _) = fun i =>
      if i.airval 1 = 1 then [] else [#[i.airval 0 + 1, i.airval 3]] := rfl
  have el : L.flatMap pulls = L.map fun i => #[i.airval 0, i.airval 2] := by
    rw [List.map_eq_flatMap]
    rfl
  rw [hg, ep, ← hL, el] at matched
  simp only [pushesOn, pullsOn, List.filter_cons, List.filter_nil, one_mul, h1, and_self,
    decide_true, ite_true, decide_false, and_false, ite_false, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.length_map, ZMod.ringChar_zmod_n,
    Bool.false_eq_true] at matched
  obtain ⟨perm, hlen⟩ := matched
  -- read as counts
  have hcount : ∀ m : Array (ZMod p),
      (if #[((0 : ℕ) : ZMod p), 0] = m then 1 else 0) +
          L.countP (fun i => decide (i.airval 1 = 1) = false ∧ #[i.airval 0 + 1, i.airval 3] = m) =
        L.countP (fun i => #[i.airval 0, i.airval 2] = m) := by
    intro m
    have h := perm.count_eq m
    rw [List.count_cons, count_flatMap_ite, count_map_eq_countP] at h
    simp only [beq_iff_eq, Nat.cast_zero] at h ⊢
    omega
  -- so the segments form one chain from 0, numbered modulo `p`
  have hp0 : 0 < p := by omega
  obtain ⟨n, hn0, hlt, hex, huniq, h0, hlink, hlast⟩ := chain_of_counts_mod L (p - 1)
    (fun i => (i.airval 0).val) (fun i => decide (i.airval 1 = 1)) (fun i => i.airval 2)
    (fun i => i.airval 3) (fun k b => #[(k : ZMod p), b]) (fun i => #[i.airval 0, i.airval 2])
    (fun i => #[i.airval 0 + 1, i.airval 3]) 0
    (fun i _ => by have := (i.airval 0).val_lt; omega)
    (by rcases hlen with h | h <;> omega)
    (fun k hk k' hk' b b' h => by
      simp only [Array.mk.injEq, List.cons.injEq, and_true] at h
      exact ⟨natCast_inj (by omega) (by omega) h.1, h.2⟩)
    (fun b => by simp [Nat.sub_add_cancel hp0])
    (fun i _ => by simp)
    (fun i _ => by simp)
    hcount
  -- there are `n` segments
  obtain ⟨order, hperm, hmap⟩ := exists_perm_of_segments L _ n hlt hex huniq
  have hlenL : L.length = n := by
    rw [hperm.length_eq, ← List.length_map (f := fun i => (i.airval 0).val), hmap,
      List.length_range]
  -- segment `k` starts at `4k`
  have hstart : ∀ k, ∀ i ∈ L, (i.airval 0).val = k → i.airval 2 = ((4 * k : ℕ) : ZMod p) := by
    intro k
    induction k with
    | zero => intro i hi hk; simpa using h0 i hi hk
    | succ k ih =>
      intro i hi hk
      -- the segment before it
      obtain ⟨j, hj, hjk⟩ := hex k (by have := hlt i hi; omega)
      obtain ⟨-, e⟩ := hlink j hj i hi (by omega)
      rw [e, (hc j hj).2.1, ih j hj hjk]
      push_cast
      ring
  -- the last one, `n - 1`, ends at `total` and at `4n`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi, him⟩ := hex m (by omega)
  have hl : i.airval 1 = 1 := by simpa using (hlast i hi).2 (by omega)
  refine ⟨m + 1, hn0, hlenL, ?_⟩
  rw [← (hc i hi).2.2 hl, (hc i hi).2.1, hstart m i hi him]
  push_cast
  ring

end Examples.Segments
