import GM.Touched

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
theorem pair {v} (u : v ∈ ((plain x).G.slash W).vertexSet) :
    ∃ i j : Option x.index, i ≠ j ∧ ((plain x).G.slash W).Inc (key i) v ∧
      ((plain x).G.slash W).Inc (key j) v := by
  obtain ⟨⟨i,a,rfl⟩,w⟩ := u
  let t : Dart (Option x.index) := (i,a)
  have f : pin x (x.graph.mate t) ∉ W := by rw [pin_flip]; exact w
  exact ⟨i,(x.graph.mate t).1,(x.full t).symm,hit (t := t) w,
    by change ((plain x).G.slash W).Inc _ (pin x t);rw [← pin_flip x t];exact hit f⟩

theorem spans (c : IsComplemented ((plain x).G.slash W) A)
    (h : (partOf x A)ᶜ.Subsingleton) : A.vertexSet = ((plain x).G.slash W).vertexSet := by
  refine Set.Subset.antisymm c.le.vertexSet_subset ?_
  intro v u
  obtain ⟨i,j,q,a,b⟩ := pair u
  by_contra z
  have m (k : Option x.index) (e : ((plain x).G.slash W).Inc (key k) v) :
      k ∉ partOf x A := by
    intro n
    apply z
    apply A.vertex_mem_of_inc (e := key k)
    change v ∈ A.toHypergraph.ends (key k)
    rw [← c.le.ends_eq _ n]
    exact e
  exact q (h (m i a) (m j b))

theorem exact_roots (c : IsComplemented ((plain x).G.slash W) A)
    (h : (partOf x A).Subsingleton) : A.vertexSet = A.rootSet := by
  refine Set.Subset.antisymm ?_ fun _ u => A.roots_subset _ u
  intro v u
  obtain ⟨i,j,q,a,b⟩ := pair (x := x) (W := W) (c.le.vertexSet_subset u)
  by_cases e : i ∈ partOf x A
  · exact c.inc_diff_mem u ⟨(plate x).edge j,fun g => q (h e g)⟩ b
  exact c.inc_diff_mem u ⟨(plate x).edge i,e⟩ a

theorem singleton_cell {k : ℕ} {𝒯 : PairSet}
    (d : IsRootedLocation ((plain x).G.slash W) L)
    (g : GM10.IsTangle ((plain x).G.slash W).toHypergraph k 𝒯)
    (e : GM20.IsLinkedTo ((plain x).G.slash W) 𝒯 L)
    (m : A ∈ L) (n : clean x W A) (r : A.roots.length ≤ 3) :
    A.edgeSet.Subsingleton ∧ A.vertexSet = A.rootSet := by
  have c := d.isComplemented m
  rcases atom_or_big c n r with h|h
  · exact ⟨one_edge c h, exact_roots c h⟩
  exact (g.axiom3 (e.1 ⟨A,m,rfl⟩) (spans c h)).elim

#print axioms singleton_cell

end Cells

end
end SCG.GMT
