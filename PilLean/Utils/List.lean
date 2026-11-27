import Mathlib.Data.List.FinRange

/-!
# Flat Maps over Indices

How a list built from one list per index, `(List.finRange n).flatMap f`, reduces when all but one,
two or three of the lists are empty. A system's witness lists its instances AIR by AIR, and on a
bus that few AIRs use, these give what the whole witness pushes or pulls there.
-/

namespace PilLean.Utils

/-- Joining one list per index, all empty but the one at `k`, gives that one. -/
lemma flatMap_finRange_of_eq_nil {α : Type} {n : ℕ} (f : Fin n → List α) (k : Fin n)
    (h : ∀ j, j ≠ k → f j = []) : (List.finRange n).flatMap f = f k := by
  obtain ⟨s, t, hst⟩ := List.mem_iff_append.1 (List.mem_finRange k)
  have nd := List.nodup_finRange n
  rw [hst] at nd ⊢
  rw [List.perm_middle.nodup_iff, List.nodup_cons] at nd
  have hne : ∀ j ∈ s ++ t, f j = [] := fun j hj => h j fun e => nd.1 (e ▸ hj)
  rw [List.flatMap_append, List.flatMap_cons,
    List.flatMap_eq_nil_iff.2 fun j hj => hne j (List.mem_append_left _ hj),
    List.flatMap_eq_nil_iff.2 fun j hj => hne j (List.mem_append_right _ hj)]
  simp

/-- A flat map of two lists at each place is, up to order, the two flat maps. -/
lemma flatMap_append_perm {α β : Type} (l : List β) (g h : β → List α) :
    (l.flatMap fun j => g j ++ h j).Perm (l.flatMap g ++ l.flatMap h) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left (g a) ?_
    refine (List.Perm.append_left (h a) ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- A flat map that is empty but at two places is, up to order, those two lists. -/
lemma flatMap_finRange_perm_pair {α : Type} {n : ℕ} (f : Fin n → List α) {k k' : Fin n}
    (hkk : k ≠ k') (h : ∀ j, j ≠ k → j ≠ k' → f j = []) :
    ((List.finRange n).flatMap f).Perm (f k ++ f k') := by
  have e : (List.finRange n).flatMap f = (List.finRange n).flatMap fun j =>
      (if j = k' then [] else f j) ++ (if j = k' then f k' else []) := by
    congr 1; funext j; split_ifs with hj <;> simp [hj]
  rw [e]
  refine (flatMap_append_perm _ _ _).trans ?_
  rw [flatMap_finRange_of_eq_nil _ k fun j hj => by
      split_ifs with hj'
      · rfl
      · exact h j hj hj',
    flatMap_finRange_of_eq_nil _ k' fun j hj => by simp [hj]]
  simp [hkk]

/-- A flat map that is empty but at three places is, up to order, those three lists. -/
lemma flatMap_finRange_perm_triple {α : Type} {n : ℕ} (f : Fin n → List α) {k k' k'' : Fin n}
    (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k' ≠ k'')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → f j = []) :
    ((List.finRange n).flatMap f).Perm (f k ++ (f k' ++ f k'')) := by
  have e : (List.finRange n).flatMap f = (List.finRange n).flatMap fun j =>
      (if j = k'' then [] else f j) ++ (if j = k'' then f k'' else []) := by
    congr 1; funext j; split_ifs with hj <;> simp [hj]
  rw [e]
  refine (flatMap_append_perm _ _ _).trans ?_
  rw [flatMap_finRange_of_eq_nil (fun j => if j = k'' then f k'' else []) k'' fun j hj => by
    simp [hj]]
  have hp := flatMap_finRange_perm_pair (fun j => if j = k'' then [] else f j) h1
    fun j hj hj' => by
      split_ifs with hj''
      · rfl
      · exact h j hj hj' hj''
  simp only [h2, h3, ite_false] at hp
  simpa [List.append_assoc] using hp.append_right (f k'')

/-- If only `k`, `k'`, `k''` and `k'''` map to non-empty lists, the flattening over every index is,
up to order, their four lists. -/
lemma flatMap_finRange_perm_quad {α : Type} {n : ℕ} (f : Fin n → List α)
    {k k' k'' k''' : Fin n} (h1 : k ≠ k') (h2 : k ≠ k'') (h3 : k ≠ k''') (h4 : k' ≠ k'')
    (h5 : k' ≠ k''') (h6 : k'' ≠ k''')
    (h : ∀ j, j ≠ k → j ≠ k' → j ≠ k'' → j ≠ k''' → f j = []) :
    ((List.finRange n).flatMap f).Perm (f k ++ (f k' ++ (f k'' ++ f k'''))) := by
  have e : (List.finRange n).flatMap f = (List.finRange n).flatMap fun j =>
      (if j = k''' then [] else f j) ++ (if j = k''' then f k''' else []) := by
    congr 1; funext j; split_ifs with hj <;> simp [hj]
  rw [e]
  refine (flatMap_append_perm _ _ _).trans ?_
  rw [flatMap_finRange_of_eq_nil (fun j => if j = k''' then f k''' else []) k''' fun j hj => by
    simp [hj]]
  have hp := flatMap_finRange_perm_triple (fun j => if j = k''' then [] else f j) h1 h2 h4
    fun j hj hj' hj'' => by
      split_ifs with hj'''
      · rfl
      · exact h j hj hj' hj'' hj'''
  simp only [h3, h5, h6, ite_false] at hp
  simpa [List.append_assoc] using hp.append_right (f k''')

/-- If only the indices in `ks`, without repetition, map to non-empty lists, the flattening over
every index is, up to order, the flattening over `ks`. -/
lemma flatMap_finRange_perm_list {α : Type} {n : ℕ} (f : Fin n → List α) (ks : List (Fin n))
    (hks : ks.Nodup) (h : ∀ j, j ∉ ks → f j = []) :
    ((List.finRange n).flatMap f).Perm (ks.flatMap f) := by
  have hp : (List.finRange n).Perm (ks ++ (List.finRange n).filter (· ∉ ks)) := by
    have h1 := List.filter_append_perm (· ∈ ks) (List.finRange n)
    refine h1.symm.trans (List.Perm.append_right _ ?_)
    · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hks).2 fun x => ?_
      simp
  refine (hp.flatMap_right f).trans ?_
  rw [List.flatMap_append, show ((List.finRange n).filter (· ∉ ks)).flatMap f = [] from
    List.flatMap_eq_nil_iff.2 fun j hj => h j (by simpa using hj), List.append_nil]

/-- The list of a member is a sublist of the flattening. -/
lemma sublist_flatMap_of_mem {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

end PilLean.Utils
