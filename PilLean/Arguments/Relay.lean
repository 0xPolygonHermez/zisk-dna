import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

/-!
# Relays on a counted bus

Some AIRs on a counted bus *relay*: each of their ops pushes one message and pulls others, the
messages it is made of. MemAlign is one: it pushes an access and pulls the words it reads and
writes. On a balanced bus, the messages pulled by the *roots* (an AIR that only pulls, like Main)
and by the relays are those pushed by the *leaves* (an AIR that only pushes, like Mem) and by the
relays.

A relay's push can be pulled by another relay, so ops can feed each other, and even in a loop.
Still, each message a root pulls is the root of a finite tree (`Resolves`): a leaf message, or the
push of an op whose pulls are trees in turn. The trees of the roots' messages use some of the leaf
messages, each once, and the rest are pulled by ops that only feed each other (`resolve`): a
*closed* set of ops, every push of which one of them pulls.

A closed set of ops cannot store, when storing moves forward in time (`closed_no_store`): if an
op that pulls a store pushes a store one step earlier, a store pushed in a closed set is pulled by
an op of it whose push is a store one step earlier, and so on, so the set holds stores at `n + 1`
steps one apart, with fewer than `n + 1` ops. Steps are counted in `ZMod p`, so this needs fewer
than `p` ops, which a balanced bus gives.
-/

namespace PilLean

variable {Msg Op : Type} [DecidableEq Msg]

/-- `Resolves push pulls ok m L`: the message `m` is resolved down to the leaf messages `L`. Either
`m` is a leaf message itself, or it is the push of an op satisfying `ok` whose pulls, in order, are
resolved down to lists whose concatenation is `L`. -/
inductive Resolves (push : Op → Msg) (pulls : Op → List Msg) (ok : Op → Prop) :
    Msg → List Msg → Prop
  /-- Any message is resolved down to itself. -/
  | leaf (m : Msg) : Resolves push pulls ok m [m]
  /-- The push of an op satisfying `ok` is resolved down to the concatenation of the lists its pulls
  are resolved down to. -/
  | node (o : Op) (ho : ok o) (C : List (Msg × List Msg)) (hC : C.map Prod.fst = pulls o)
      (hres : ∀ x ∈ C, Resolves push pulls ok x.1 x.2) :
      Resolves push pulls ok (push o) (C.flatMap Prod.snd)

/-- If a list's images are, up to order, `A` then `B`, it splits, up to order, into a part whose
images are `A` up to order and a part whose images are exactly `B`. -/
theorem exists_split_of_map_perm {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) :
    ∀ (B : List β) (T : List α) (A : List β), (T.map f).Perm (A ++ B) →
      ∃ Ta Tb, T.Perm (Ta ++ Tb) ∧ (Ta.map f).Perm A ∧ Tb.map f = B := by
  intro B
  induction B with
  | nil => intro T A h; exact ⟨T, [], by simp, by simpa using h, rfl⟩
  | cons b B ih =>
    intro T A h
    -- an element of `T` with image `b`
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.symm.subset (show b ∈ A ++ b :: B by simp))
    have hT := List.perm_cons_erase hx
    have h' : ((T.erase x).map f).Perm (A ++ B) := by
      have := (hT.map f).symm.trans (h.trans List.perm_middle)
      exact (List.perm_cons _).1 this
    obtain ⟨Ta, Tb, h1, h2, h3⟩ := ih (T.erase x) A h'
    exact ⟨Ta, x :: Tb, hT.trans ((h1.cons x).trans List.perm_middle.symm), h2, by simp [h3]⟩

/-- **Resolving the bus.** Let the roots pull `D`, the leaves push `Mem`, and ops `O`, all
satisfying `ok`, push their `push` and pull their `pulls`. If what is pulled is what is pushed, up
to order, each message of `D` is resolved down to leaf messages (`T`), and the leaf messages of
all of them, with some others `G`, are `Mem` up to order. The others are pulled by a closed
sublist `O'` of the ops: each push of `O'` is pulled by an op of `O'`. -/
theorem resolve [DecidableEq Op] (push : Op → Msg) (pulls : Op → List Msg) (ok : Op → Prop) (Mem : List Msg) :
    ∀ (n : ℕ) (O : List Op), O.length ≤ n → ∀ D : List Msg, (∀ o ∈ O, ok o) →
      (D ++ O.flatMap pulls).Perm (Mem ++ O.map push) →
      ∃ T : List (Msg × List Msg), ∃ G : List Msg, ∃ O' : List Op,
        (T.map Prod.fst).Perm D ∧ (∀ x ∈ T, Resolves push pulls ok x.1 x.2) ∧
        Mem.Perm (T.flatMap Prod.snd ++ G) ∧ O'.Sublist O ∧
        (∀ o ∈ O', push o ∈ O'.flatMap pulls) ∧ ∀ g ∈ G, g ∈ O'.flatMap pulls := by
  intro n
  induction n with
  | zero =>
    intro O hO D _ h
    obtain rfl : O = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [List.flatMap_nil, List.append_nil, List.map_nil] at h
    refine ⟨D.map fun m => (m, [m]), [], [], by simp [Function.comp_def], ?_, ?_,
      List.nil_sublist _, by simp,
      by simp⟩
    · intro x hx
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      exact .leaf m
    · simpa [List.flatMap_map] using h.symm
  | succ n ih =>
    intro O hO D hok h
    by_cases hD : ∃ o ∈ O, push o ∈ D
    · -- an op whose push a root pulls: the root pulls its pulls instead
      obtain ⟨o, ho, hoD⟩ := hD
      have hOe := List.perm_cons_erase ho
      have hDe := List.perm_cons_erase hoD
      have h' : (D.erase (push o) ++ pulls o ++ (O.erase o).flatMap pulls).Perm
          (Mem ++ (O.erase o).map push) := by
        have e1 : (D ++ O.flatMap pulls).Perm
            (push o :: (D.erase (push o) ++ pulls o ++ (O.erase o).flatMap pulls)) := by
          refine (List.Perm.append hDe (hOe.flatMap_right pulls)).trans ?_
          simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
          exact List.Perm.cons _ (List.Perm.refl _)
        have e2 : (Mem ++ O.map push).Perm (push o :: (Mem ++ (O.erase o).map push)) := by
          refine (List.Perm.append_left Mem (hOe.map push)).trans ?_
          simp [List.perm_middle]
        exact (List.perm_cons _).1 (e1.symm.trans (h.trans e2))
      have hlen : (O.erase o).length ≤ n := by
        rw [List.length_erase_of_mem ho]; omega
      obtain ⟨T, G, O', hT, hres, hMem, hsub, hcl, hG⟩ := ih (O.erase o) hlen _
        (fun o' ho' => hok o' (List.mem_of_mem_erase ho')) h'
      obtain ⟨Ta, Tb, hab, ha, hb⟩ := exists_split_of_map_perm Prod.fst (pulls o) T _ hT
      refine ⟨(push o, Tb.flatMap Prod.snd) :: Ta, G, O', ?_, ?_, ?_,
        hsub.trans (List.erase_sublist ..), hcl, hG⟩
      · exact (ha.cons _).trans hDe.symm
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact .node o (hok o ho) Tb hb fun y hy => hres y (hab.symm.subset (by simp [hy]))
        · exact hres x (hab.symm.subset (by simp [hx]))
      · refine hMem.trans (List.Perm.append_right G ?_)
        refine (hab.flatMap_right Prod.snd).trans ?_
        simpa using List.perm_append_comm
    · -- no root pulls a push: the roots pull leaf messages, and the ops feed each other
      push Not at hD
      have hc := fun m => List.Perm.count_eq h m
      simp only [List.count_append] at hc
      have hsub : ∀ m ∈ D, List.count m D ≤ List.count m Mem := by
        intro m hm
        have : List.count m (O.map push) = 0 :=
          List.count_eq_zero.2 fun hm' => by
            obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm'
            exact hD o ho hm
        have := hc m
        omega
      set G := Mem.diff D
      have hG : Mem.Perm (D ++ G) := (List.subperm_append_diff_self_of_count_le hsub).symm
      refine ⟨D.map fun m => (m, [m]), G, O, by simp [Function.comp_def], ?_, ?_,
        List.Sublist.refl _, ?_, ?_⟩
      · intro x hx
        obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
        exact .leaf m
      · simpa [List.flatMap_map] using hG
      · intro o ho
        have h1 : 0 < List.count (push o) (O.map push) :=
          List.count_pos_iff.2 (List.mem_map_of_mem ho)
        have h0 : List.count (push o) D = 0 := List.count_eq_zero.2 (hD o ho)
        have := hc (push o)
        exact List.count_pos_iff.1 (by omega)
      · intro g hg
        have h1 := (hG.count_eq g).symm
        rw [List.count_append] at h1
        have h2 : 0 < List.count g G := List.count_pos_iff.2 hg
        have := hc g
        exact List.count_pos_iff.1 (by omega)

omit [DecidableEq Msg] in
/-- **A closed set of ops cannot store.** Suppose an op that pulls a store pushes a store, one
step before the one it pulls; steps are in `ZMod p`, and there are fewer than `p` ops. Then in a
closed set of ops, where each push is pulled by one of the ops, no op pushes a store. -/
theorem closed_no_store {p : ℕ} (push : Op → Msg) (pulls : Op → List Msg) (store : Msg → Prop)
    (step : Msg → ZMod p) (O : List Op) (hlen : O.length < p)
    (hcl : ∀ o ∈ O, push o ∈ O.flatMap pulls)
    (hst : ∀ o ∈ O, ∀ q ∈ pulls o, store q → store (push o) ∧ step q = step (push o) + 1) :
    ∀ o ∈ O, ¬ store (push o) := by
  classical
  intro o0 ho0 hs0
  -- going back one step at a time, a store pushed `k` steps before `o0`'s
  have back : ∀ k : ℕ, ∃ o ∈ O, store (push o) ∧ step (push o) = step (push o0) - k := by
    intro k
    induction k with
    | zero => exact ⟨o0, ho0, hs0, by simp⟩
    | succ k ih =>
      obtain ⟨o, ho, hs, he⟩ := ih
      obtain ⟨o', ho', hq⟩ := List.mem_flatMap.1 (hcl o ho)
      obtain ⟨hs', he'⟩ := hst o' ho' (push o) hq hs
      refine ⟨o', ho', hs', ?_⟩
      rw [he] at he'
      push_cast
      rw [sub_add_eq_sub_sub, he', add_sub_cancel_right]
  -- `O.length + 1` distinct steps among fewer pushes
  have hsub : (Finset.range (O.length + 1)).image (fun k : ℕ => step (push o0) - k) ⊆
      (O.map fun o => step (push o)).toFinset := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨o, ho, -, he⟩ := back k
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨o, ho, he⟩)
  have hinj : Set.InjOn (fun k : ℕ => step (push o0) - k) (Finset.range (O.length + 1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have : (a : ZMod p) = b := by simpa using hab
    rw [ZMod.natCast_eq_natCast_iff'] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  have h2 := List.toFinset_card_le (O.map fun o => step (push o))
  rw [List.length_map] at h2
  omega

omit [DecidableEq Msg] in
/-- In a closed set of ops that cannot store, as in `closed_no_store`, no op pulls a store. -/
theorem closed_pulls_no_store {p : ℕ} (push : Op → Msg) (pulls : Op → List Msg)
    (store : Msg → Prop) (step : Msg → ZMod p) (O : List Op) (hlen : O.length < p)
    (hcl : ∀ o ∈ O, push o ∈ O.flatMap pulls)
    (hst : ∀ o ∈ O, ∀ q ∈ pulls o, store q → store (push o) ∧ step q = step (push o) + 1) :
    ∀ q ∈ O.flatMap pulls, ¬ store q := by
  intro q hq hs
  obtain ⟨o, ho, hq⟩ := List.mem_flatMap.1 hq
  exact closed_no_store push pulls store step O hlen hcl hst o ho (hst o ho q hq hs).1

end PilLean
