import PilLean.Security.Air

/-!
# Bus terms on a channel

What a bus term gives and asks for, on a bus whose channel is given by a predicate
(`Channel.toRaw`), on one row:

* a pull with selector 0 or 1 adds no requirement (`BusTerm.assumes_requirements`);
* a pull with selector 1 is guaranteed the predicate on its message (`BusTerm.assumes_guarantees`);
* a push meets its requirement if the predicate holds where its multiplicity is not 0
  (`BusTerm.proves_requirements`);
* on a channel that only counts, nothing is required (`BusTerm.counted_requirements`).
-/

namespace PilLean

variable {F : Type} [CommRing F]

namespace BusTerm

variable {channels : Channels F} {c : Channel F} {t : BusTerm} {env : Env F} {i : ℕ}
  {publics : ℕ → F}

/-- The message of a bus term on a row, as a vector of its channel's arity. -/
def msgOn (t : BusTerm) (env : Env F) (i : ℕ) {n : ℕ} (h : t.msg.length = n) : Vector F n :=
  ⟨(t.msg.map (·.eval env i)).toArray, by simpa using h⟩

/-- Entry `k` of the message is expression `k` of the bus term, evaluated. -/
@[simp] theorem msgOn_getElem (t : BusTerm) (env : Env F) (i : ℕ) {n : ℕ} (h : t.msg.length = n)
    (k : ℕ) (hk : k < n) : (t.msgOn env i h)[k] = (t.msg[k]'(by omega)).eval env i := by
  simp [msgOn]

/-- A pull whose selector is 0 or 1 adds no requirement: its multiplicity is `0` or `-1`. -/
theorem assumes_requirements (h : channels t.busId = c.toRaw) (hk : t.kind = .assumes)
    (hsel : t.mult.eval env i = 0 ∨ t.mult.eval env i = 1) :
    (t.eval env i).Requirements (channels t.busId) publics := by
  rw [h]
  intro _ hne h0
  simp only [BusTerm.eval, hk, BusKind.sign] at hne h0
  rcases hsel with hs | hs <;> simp_all

/-- A pull whose selector is 1 is guaranteed its channel's predicate on its message. -/
theorem assumes_guarantees (h : channels t.busId = c.toRaw) (hk : t.kind = .assumes)
    (hsel : t.mult.eval env i = 1) (hsize : t.msg.length = c.arity)
    (g : (t.eval env i).Guarantees (channels t.busId) publics) :
    c.Predicate publics (t.msgOn env i hsize) := by
  rw [h] at g
  exact g (by simpa [Interaction.SameSize, Channel.toRaw] using hsize)
    (by simp [BusTerm.eval, hk, BusKind.sign, hsel])

/-- A push meets its requirement if its channel's predicate holds on its message wherever its
multiplicity is not 0. -/
theorem proves_requirements (h : channels t.busId = c.toRaw) (hk : t.kind = .proves)
    (hsize : t.msg.length = c.arity)
    (hp : t.mult.eval env i ≠ 0 → c.Predicate publics (t.msgOn env i hsize)) :
    (t.eval env i).Requirements (channels t.busId) publics := by
  rw [h]
  intro _ _ h0
  exact hp (by simpa [BusTerm.eval, hk, BusKind.sign] using h0)

/-- On a channel that only counts, whose predicate is `True`, an interaction adds no
requirement. -/
theorem counted_requirements {name : String} {n : ℕ}
    (h : channels t.busId = (Channel.counted name n).toRaw) :
    (t.eval env i).Requirements (channels t.busId) publics := by
  rw [h]
  intro _ _ _
  trivial

end BusTerm

end PilLean
