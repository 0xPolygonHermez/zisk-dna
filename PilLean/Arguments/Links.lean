import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Pairwise

/-!
# Chains of Links

How ZisK's Main proves its registers, as an argument on lists. Every access to a register is a
*link*: it pulls the point "at my step, the register holds what I leave" and pushes the point "at my
previous access's step, the register held what I found". The previous access's step is a witness
the prover picks, but a range check makes it strictly earlier. A start pulls the register's initial
point, and a stop pushes its final one.

If every point is pushed exactly as many times as it is pulled, the links form one chain from the
start to the stop, in order of their steps, each finding what the one before it left
(`chain_of_links`). That is a register: every access sees the last value written. No link can
point past the access before it, since that access's point would then be pulled with no push; and
no group of links can close on itself, since around a cycle the steps would have to strictly
increase and come back.
-/

namespace PilLean

/-- An access in a chain of links: the access at `step`, whose previous access was at `prev`; it
found `before` there and leaves `after`. -/
structure Link (V : Type) where
  /-- The step of the access. -/
  step : ℕ
  /-- The step of the previous access, as the access claims it. -/
  prev : ℕ
  /-- The value the access found. -/
  before : V
  /-- The value the access leaves. -/
  after : V
deriving DecidableEq

namespace Link

variable {V : Type}

/-- What a link pulls: its own step, with the value it leaves. -/
def pull (l : Link V) : ℕ × V := (l.step, l.after)

/-- What a link pushes: its previous access's step, with the value it found. -/
def push (l : Link V) : ℕ × V := (l.prev, l.before)

end Link

/-- `links` is a chain from `start` to `stop`, in this order: the first link pushes `start`, each
other pushes what the one before it pulls, and `stop` is what the last pulls (or `start`, if there
is no link). -/
def LinkChain {V : Type} : ℕ × V → List (Link V) → ℕ × V → Prop
  | start, [], stop => start = stop
  | start, l :: rest, stop => l.push = start ∧ LinkChain l.pull rest stop

/-- A nonempty list of links has one of least step. -/
lemma exists_min_step {V : Type} :
    ∀ {l : List (Link V)}, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, m.step ≤ x.step
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_step (l := b :: l) (by simp)
    by_cases hab : a.step ≤ m.step
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hmin x hx; omega
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hmin x hx

/-- **Chains of links.** If every link points to a strictly earlier step, and the points pulled —
the start's and every link's own — are the points pushed — the stop's and every link's previous —
up to order, then the links, in some order, are a chain from the start to the stop. -/
theorem chain_of_links {V : Type} [DecidableEq V] :
    ∀ (n : ℕ) (start stop : ℕ × V) (links : List (Link V)), links.length = n →
      (∀ l ∈ links, l.prev < l.step) →
      (start :: links.map Link.pull).Perm (stop :: links.map Link.push) →
      ∃ sorted : List (Link V), sorted.Perm links ∧ LinkChain start sorted stop
  | 0, start, stop, links, hn, _, hbal => by
    obtain rfl : links = [] := List.length_eq_zero_iff.1 hn
    exact ⟨[], List.Perm.refl _, (List.singleton_perm_singleton.1 hbal)⟩
  | n + 1, start, stop, links, hn, hlt, hbal => by
    have hne : links ≠ [] := by rintro rfl; simp at hn
    -- the earliest link points to the start: no link's own point is that early
    obtain ⟨m, hm, hmin⟩ := exists_min_step hne
    have hpush : m.push = start := by
      have h := hbal.symm.subset (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Link.push) hm))
      rcases List.mem_cons.1 h with h | h
      · exact h
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 h
        have := congrArg Prod.fst e
        simp only [Link.pull, Link.push] at this
        have := hmin j hj
        have := hlt m hm
        omega
    -- remove it: the rest is a chain from its point
    have hp := List.perm_cons_erase hm
    have hbal' : (m.pull :: (links.erase m).map Link.pull).Perm
        (stop :: (links.erase m).map Link.push) := by
      have h1 : (start :: m.pull :: (links.erase m).map Link.pull).Perm
          (start :: stop :: (links.erase m).map Link.push) := by
        have e1 := (hp.map Link.pull).cons start
        have e2 := (hp.map Link.push).cons stop
        simp only [List.map_cons, hpush] at e1 e2
        exact (e1.symm.trans hbal).trans (e2.trans (List.Perm.swap start stop _))
      exact h1.cons_inv
    obtain ⟨sorted, hs, hc⟩ := chain_of_links n m.pull stop (links.erase m)
      (by rw [List.length_erase_of_mem hm, hn]; rfl)
      (fun l hl => hlt l (List.mem_of_mem_erase hl)) hbal'
    exact ⟨m :: sorted, (hs.cons m).trans hp.symm, hpush, hc⟩

/-! ## What a Chain Holds over Time -/

section
variable {V : Type}

/-- Along a chain whose links point back, steps increase: every link comes after the start, and
after the links before it. -/
lemma LinkChain.steps : ∀ {start stop : ℕ × V} {c : List (Link V)}, LinkChain start c stop →
    (∀ l ∈ c, l.prev < l.step) →
    (∀ l ∈ c, start.1 < l.step) ∧ c.Pairwise fun l l' => l.step < l'.step
  | _, _, [], _, _ => by simp
  | start, stop, l :: rest, h, hlt => by
    obtain ⟨hpush, hrest⟩ := h
    obtain ⟨h1, h2⟩ := LinkChain.steps hrest fun l' hl' => hlt l' (List.mem_cons_of_mem _ hl')
    have hl : start.1 < l.step := by
      have := hlt l (List.mem_cons_self ..)
      rw [← hpush]
      exact this
    refine ⟨fun l' hl' => ?_, List.pairwise_cons.2 ⟨fun l' hl' => h1 l' hl', h2⟩⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact hl
    · exact Nat.lt_trans hl (h1 l' hl')

/-- A link of a chain finds what the links before it leave: the last one's point, or the start. -/
lemma LinkChain.push_eq : ∀ {start stop : ℕ × V} (pre : List (Link V)) {l : Link V}
    {post : List (Link V)}, LinkChain start (pre ++ l :: post) stop →
    l.push = (pre.getLast?.map Link.pull).getD start
  | _, _, [], _, _, h => h.1
  | _, _, a :: pre, _, _, h => by
    rw [LinkChain.push_eq pre h.2]
    cases pre with
    | nil => rfl
    | cons b pre =>
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil b pre)]
      rfl

/-- What a chain of links holds at time `s`: what the last link before `s` leaves, or `v₀` if there
is none. -/
def valAt (v₀ : V) (c : List (Link V)) (s : ℕ) : V :=
  ((c.filter (·.step < s)).getLast?.map Link.after).getD v₀

/-- In a chain whose steps increase, the links before a link are those of lower step. -/
lemma filter_step_lt {pre post : List (Link V)} {l : Link V}
    (hs : (pre ++ l :: post).Pairwise fun l l' => l.step < l'.step) :
    (pre ++ l :: post).filter (·.step < l.step) = pre ∧
      (pre ++ l :: post).filter (·.step < l.step + 1) = pre ++ [l] := by
  rw [List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨-, ⟨hl, -⟩, hcross⟩ := hs
  have hpre : ∀ a ∈ pre, a.step < l.step := fun a ha => hcross a ha l (List.mem_cons_self ..)
  have hpost : ∀ b ∈ post, l.step < b.step := hl
  have e1 : pre.filter (·.step < l.step) = pre :=
    List.filter_eq_self.2 fun a ha => by simpa using hpre a ha
  have e2 : post.filter (·.step < l.step) = [] :=
    List.filter_eq_nil_iff.2 fun b hb => by simpa using Nat.le_of_lt (hpost b hb)
  have e3 : pre.filter (·.step < l.step + 1) = pre :=
    List.filter_eq_self.2 fun a ha => by have := hpre a ha; simp; omega
  have e4 : post.filter (·.step < l.step + 1) = [] :=
    List.filter_eq_nil_iff.2 fun b hb => by have := hpost b hb; simp; omega
  refine ⟨?_, ?_⟩ <;> simp [List.filter_append, e1, e2, e3, e4]

/-- **What a link finds.** In a chain from `start` whose links point back, each link finds what
the chain holds at its step. -/
theorem LinkChain.before_eq {start stop : ℕ × V} {c : List (Link V)} (h : LinkChain start c stop)
    (hlt : ∀ l ∈ c, l.prev < l.step) {l : Link V} (hl : l ∈ c) :
    l.before = valAt start.2 c l.step := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
  have e := LinkChain.push_eq pre h
  rw [valAt, (filter_step_lt (h.steps hlt).2).1]
  have e2 := congrArg Prod.snd e
  simp only [Link.push] at e2
  rw [e2]
  cases pre.getLast? <;> rfl

/-- **What a link leaves.** In a chain whose links point back, right after a link's step the chain
holds what the link leaves. -/
theorem LinkChain.after_eq {start stop : ℕ × V} {c : List (Link V)} (h : LinkChain start c stop)
    (hlt : ∀ l ∈ c, l.prev < l.step) {l : Link V} (hl : l ∈ c) (v₀ : V) :
    valAt v₀ c (l.step + 1) = l.after := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
  rw [valAt, (filter_step_lt (h.steps hlt).2).2]
  simp

/-- Without a link between `s` and `s'`, a chain holds the same at both. -/
lemma valAt_eq_of_none (v₀ : V) (c : List (Link V)) {s s' : ℕ} (hss : s ≤ s')
    (hnone : ∀ l ∈ c, ¬ (s ≤ l.step ∧ l.step < s')) : valAt v₀ c s' = valAt v₀ c s := by
  unfold valAt
  congr 3
  apply List.filter_congr
  intro l hl
  have := hnone l hl
  simp only [decide_eq_decide]
  constructor <;> intro h <;> omega

/-- **Registers from links.** Links of several registers, each keyed by its register: every register
of `regs` starts with `v₀` at step 0 and ends at one stop. If every link points back, and the points
pulled — the starts and every link's own — are the points pushed — the stops and every link's
previous — up to order, then there are values `val R s` of each register `R` at each time `s`: `v₀`
at time 1, unchanged where there is no link of the register, and around each link, what it finds
just before its step and what it leaves just after. -/
theorem keyed_chains [DecidableEq V] (regs : List ℕ) (hregs : regs.Nodup) (v₀ : V)
    (L : List (ℕ × Link V)) (stops : List (ℕ × (ℕ × V))) (hkeys : ∀ x ∈ L, x.1 ∈ regs)
    (hstops : stops.map Prod.fst = regs) (hlt : ∀ x ∈ L, x.2.prev < x.2.step)
    (hbal : (regs.map (fun R => (R, ((0 : ℕ), v₀))) ++ L.map fun x => (x.1, x.2.pull)).Perm
      (L.map (fun x => (x.1, x.2.push)) ++ stops)) :
    ∃ val : ℕ → ℕ → V, (∀ R, val R 1 = v₀) ∧
      (∀ x ∈ L, x.2.before = val x.1 x.2.step) ∧
      (∀ x ∈ L, val x.1 (x.2.step + 1) = x.2.after) ∧
      (∀ R s s', s ≤ s' → (∀ x ∈ L, x.1 = R → ¬ (s ≤ x.2.step ∧ x.2.step < s')) →
        val R s' = val R s) := by
  -- the links of one register, and its chain
  have chain : ∀ R ∈ regs, ∃ c : List (Link V),
      c.Perm ((L.filter (·.1 = R)).map Prod.snd) ∧ ∃ stop, LinkChain ((0 : ℕ), v₀) c stop := by
    intro R hR
    -- its start, pulled once, and its stop, pushed once
    have hinit : (regs.map fun R' => (R', ((0 : ℕ), v₀))).filter (·.1 = R) = [(R, (0, v₀))] := by
      rw [List.filter_map]
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hR
      have hnd := List.nodup_append.1 hregs
      have hpre : R ∉ pre := fun h => hnd.2.2 R h R (List.mem_cons_self ..) rfl
      have hpost : R ∉ post := (List.nodup_cons.1 hnd.2.1).1
      simp only [List.filter_append, List.filter_cons, Function.comp_def, decide_true,
        ite_true, List.map_append, List.map_cons]
      rw [List.filter_eq_nil_iff.2 fun a ha => by simp; rintro rfl; exact hpre ha,
        List.filter_eq_nil_iff.2 fun a ha => by simp; rintro rfl; exact hpost ha]
      rfl
    obtain ⟨st, hst⟩ : ∃ st, stops.filter (·.1 = R) = [(R, st)] := by
      have hm : R ∈ stops.map Prod.fst := hstops ▸ hR
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
      refine ⟨x.2, ?_⟩
      have hnd : (stops.map Prod.fst).Nodup := hstops ▸ hregs
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
      simp only [List.map_append, List.map_cons] at hnd
      have hnd' := List.nodup_append.1 hnd
      have hpre : ∀ y ∈ pre, y.1 ≠ x.1 := fun y hy e =>
        hnd'.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_cons_self ..) e
      have hpost : ∀ y ∈ post, y.1 ≠ x.1 := fun y hy e =>
        (List.nodup_cons.1 hnd'.2.1).1 (e ▸ List.mem_map_of_mem hy)
      rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.2 (by simpa using hpre),
        List.filter_eq_nil_iff.2 (by simpa using hpost)]
      simp
    -- the balance of its points
    have hb := (hbal.filter fun y => y.1 = R).map Prod.snd
    simp only [List.filter_append, List.map_append, hinit, List.filter_map, List.map_map,
      Function.comp_def, hst] at hb
    have e1 : (L.filter fun x => (x.1, x.2.pull).1 = R).map (fun x => (x.1, x.2.pull).2) =
        ((L.filter (·.1 = R)).map Prod.snd).map Link.pull := by
      simp [List.map_map, Function.comp_def]
    have e2 : (L.filter fun x => (x.1, x.2.push).1 = R).map (fun x => (x.1, x.2.push).2) =
        ((L.filter (·.1 = R)).map Prod.snd).map Link.push := by
      simp [List.map_map, Function.comp_def]
    simp only [List.map_cons, List.map_nil, List.singleton_append] at hb
    rw [e1, e2] at hb
    obtain ⟨c, hc, hchain⟩ := chain_of_links _ ((0 : ℕ), v₀) st _ rfl
      (fun l hl => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        exact hlt x (List.mem_filter.1 hx).1)
      (hb.trans List.perm_append_comm)
    exact ⟨c, hc, st, hchain⟩
  choose! c hc stop hchain using chain
  -- the links of each chain point back, and are the links of its register
  have hltc : ∀ R ∈ regs, ∀ l ∈ c R, l.prev < l.step := fun R hR l hl => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hc R hR).subset hl)
    exact hlt x (List.mem_filter.1 hx).1
  have hmem : ∀ x ∈ L, x.2 ∈ c x.1 := fun x hx =>
    (hc _ (hkeys x hx)).symm.subset (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp⟩, rfl⟩)
  -- the values: each register's chain, over time
  refine ⟨fun R s => if R ∈ regs then valAt v₀ (c R) s else v₀, ?_, ?_, ?_, ?_⟩
  · -- at time 1, no link yet: every link comes after the start, at step 0
    intro R
    dsimp only
    split_ifs with hR
    · have hpos := ((hchain R hR).steps (hltc R hR)).1
      rw [valAt, List.filter_eq_nil_iff.2 fun l hl => by have := hpos l hl; simp; omega]
      rfl
    · rfl
  · intro x hx
    dsimp only
    rw [ite_eq_left (hkeys x hx)]
    exact (hchain _ (hkeys x hx)).before_eq (hltc _ (hkeys x hx)) (hmem x hx)
  · intro x hx
    dsimp only
    rw [ite_eq_left (hkeys x hx)]
    exact (hchain _ (hkeys x hx)).after_eq (hltc _ (hkeys x hx)) (hmem x hx) v₀
  · intro R s s' hss hnone
    dsimp only
    split_ifs with hR
    · refine valAt_eq_of_none v₀ (c R) hss fun l hl => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hc R hR).subset hl)
      obtain ⟨hx, hxR⟩ := List.mem_filter.1 hx
      exact hnone x hx (by simpa using hxR)
    · rfl

end

end PilLean
