import GM.Surfaces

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
def partOf (x : LargeCore p) (A : Part) : Set (Option x.index) :=
  {i | key i ∈ A.edgeSet}

def clean (x : LargeCore p) (W : Set ℕ) (A : Part) :=
  ∀ i ∈ partOf x A, ∀ k, x.socket i k ∉ W

def pin (x : LargeCore p) (t : Dart (Option x.index)) := x.socket t.1 t.2

theorem pin_flip (x : LargeCore p) (t : Dart (Option x.index)) :
    pin x (x.graph.mate t) = pin x t := socket_eq.mpr (Or.inr rfl)

theorem hit {t : Dart (Option x.index)} (u : pin x t ∉ W) :
    ((plain x).G.slash W).Inc (key t.1) (pin x t) := ⟨⟨t.1,t.2,rfl,rfl⟩,u⟩

theorem between_roots (c : IsComplemented ((plain x).G.slash W) A)
    (n : clean x W A) {t} (e : x.graph.Out (partOf x A) t) : pin x t ∈ A.rootSet := by
  have u : pin x t ∉ W := n _ e.1 _
  have inc : pin x t ∈ A.toHypergraph.ends (key t.1) := by
    rw [← c.le.ends_eq _ e.1]
    exact hit u
  have v : pin x t ∈ A.vertexSet := A.vertex_mem_of_inc inc
  have inc' : ((plain x).G.slash W).Inc (key (x.graph.mate t).1) (pin x t) := by
    have g : pin x (x.graph.mate t) ∉ W := by rwa [pin_flip]
    exact (pin_flip x t) ▸ hit g
  exact c.inc_diff_mem v ⟨(plate x).edge _,e.2⟩ inc'

theorem cut_width (c : IsComplemented ((plain x).G.slash W) A)
    (n : clean x W A) : x.graph.width (partOf x A) ≤ A.roots.length := by
  let f : x.graph.Crossing (partOf x A) → A.rootSet :=
    fun t => ⟨pin x t.val,between_roots c n t.property⟩
  have inj : Function.Injective f := by
    intro u v h
    have z : pin x u.val = pin x v.val := congrArg Subtype.val h
    rcases socket_eq.mp z with l|l
    · exact Subtype.ext l
    have w : u.val = x.graph.mate v.val := l
    exact (v.property.2 (w ▸ u.property.1)).elim
  have fin : A.rootSet.Finite := A.vertexSet_finite.subset (fun _ h => A.roots_subset _ h)
  let _ : Fintype A.rootSet := fin.fintype
  rw [← crossing_card,← RootedHypergraph.ncard_rootSet,Set.ncard_eq_toFinset_card A.rootSet fin,
    Set.Finite.card_toFinset]
  exact Fintype.card_le_of_injective f inj

theorem atom_or_big (c : IsComplemented ((plain x).G.slash W) A)
    (n : clean x W A) (r : A.roots.length ≤ 3) :
    (partOf x A).Subsingleton ∨ (partOf x A)ᶜ.Subsingleton :=
  x.cyclic _ ((cut_width c n).trans r)

theorem edge_of_part (c : IsComplemented ((plain x).G.slash W) A)
    {e} (h : e ∈ A.edgeSet) : ∃ i ∈ partOf x A, key i = e := by
  obtain ⟨i,rfl⟩ : ∃ i : Option x.index, key i = e := c.le.edgeSet_subset h
  exact ⟨i,h,rfl⟩

theorem one_edge (c : IsComplemented ((plain x).G.slash W) A)
    (a : (partOf x A).Subsingleton) : A.edgeSet.Subsingleton := by
  intro e u f v
  obtain ⟨i,h,rfl⟩ := edge_of_part c u
  obtain ⟨j,g,rfl⟩ := edge_of_part c v
  rw [a h g]

#print axioms atom_or_big
#print axioms one_edge

end Cells

end
end SCG.GMT
