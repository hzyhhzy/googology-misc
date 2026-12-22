import GM.ClosedCut

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM18 GraphMinor.GM20
namespace Cells
variable {A B : Part} {W : Set ℕ} {L : Set Part}
def touched (x : LargeCore p) (W : Set ℕ) : Set (Option x.index) :=
  {i | ∃ a, x.socket i a ∈ W}

theorem two (x : LargeCore p) (v : ℕ) : (touched x {v}).ncard ≤ 2 := by
  by_cases h : (touched x {v}).Nonempty
  · obtain ⟨i,a,h⟩ := h
    let j := (x.graph.mate (i,a)).1
    have sub : touched x {v} ⊆ {i} ∪ {j} := by
      rintro k ⟨b,g⟩
      rcases socket_eq.mp ((show x.socket k b = v from g).trans (Eq.symm h)) with t|t
      · exact Or.inl (congrArg Prod.fst t)
      exact Or.inr (congrArg Prod.fst t)
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans (by simp))
  rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
  exact Nat.zero_le _

theorem touched_bound (x : LargeCore p) (w : W.Finite) : (touched x W).ncard ≤ 2*W.ncard := by
  induction W, w using Set.Finite.induction_on with
  | empty => simp [touched]
  | @insert v M hv fin ih =>
    have sub : touched x (insert v M) ⊆ touched x {v} ∪ touched x M := by
      rintro i ⟨a,h|h⟩
      · exact Or.inl ⟨a,h⟩
      exact Or.inr ⟨a,h⟩
    rw [Set.ncard_insert_of_notMem hv fin,mul_add,mul_one,add_comm]
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (two x v) ih))

theorem separate (d : IsRootedLocation ((plain x).G.slash W) L) (u : A ∈ L)
    (v : B ∈ L) {i : Option x.index} (a : i ∈ partOf x A) (b : i ∈ partOf x B) : A = B := by
  by_contra z
  exact ((d.le_complement u v z).edgeSet_subset a).2 b

def dirty (x : LargeCore p) (W : Set ℕ) (L : Set Part) := {A ∈ L | ¬clean x W A}

theorem dirty_count (d : IsRootedLocation ((plain x).G.slash W) L) (w : W.Finite) :
    (dirty x W L).ncard ≤ 2*W.ncard := by
  have g (A) (h : A ∈ dirty x W L) : ∃ i ∈ partOf x A, i ∈ touched x W := by
    by_contra p
    exact h.2 fun i u a v => p ⟨i,u,a,v⟩
  let f := fun A => if h : A ∈ dirty x W L then (g A h).choose else none
  have ok (A) (h : A ∈ dirty x W L) : f A ∈ partOf x A ∧ f A ∈ touched x W := by
    rw [show f A = (g A h).choose from dite_eq_left h]
    exact (g A h).choose_spec
  refine (Set.ncard_le_ncard_of_injOn f (fun _ h => (ok _ h).2) ?_).trans (touched_bound x w)
  intro A u B v e
  exact separate d u.1 v.1 (ok A u).1 (e.symm ▸ (ok B v).1)

#print axioms two
#print axioms dirty_count

end Cells

end
end SCG.GMT
