import HardyGM.Basic
import GraphMinor.Surface.SurfaceGraph
import GraphMinor.Surface.Fan
import GraphMinor.GM15.Section3Disc

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

variable {X : Type} [TopologicalSpace X] [T2Space X]
    {V W D F : Set X} {E : Set (Set X)}

theorem marked_common_edge (g : IsGraph V E) (r : IsOArc F) (h : F ⊆ ⋃₀ E)
    (d : (F ∩ V).ncard ≤ 3) {x y : X} (hx : x ∈ F ∩ V) (hy : y ∈ F ∩ V) (ne : x ≠ y) :
    ∃ e ∈ E, x ∈ e ∧ y ∈ e := by
  by_contra! hne
  let A := {e ∈ E | x ∈ e}
  let B := {e ∈ E | x ∉ e}
  have closed : ∀ T ⊆ E, IsClosed (⋃₀ T) := by
    intro T t
    refine (g.fine.subset t).isClosed_sUnion (fun e u => ?_)
    obtain ⟨_,_,_,v,_⟩ := g.edge e (t u)
    exact v.isCompact.isClosed
  let Z := ⋃₀ A ∩ ⋃₀ B
  have z : Z ⊆ V := by
    rintro _ ⟨⟨u,⟨a,b⟩,c⟩,⟨v,⟨l,m⟩,n⟩⟩
    exact g.disj u a v l (fun t => m (t ▸ b)) ⟨c,n⟩
  have fx : x ∉ ⋃₀ B := by rintro ⟨_,⟨_,w⟩,p⟩;exact w p
  have fy : y ∉ ⋃₀ A := by rintro ⟨_,⟨p,q⟩,v⟩;exact hne _ p q v
  have a : F ⊆ ⋃₀ A ∪ ⋃₀ B := by
    intro u v
    obtain ⟨e,k,j⟩ := h v
    by_cases l : x ∈ e
    · exact Or.inl ⟨e,⟨k,l⟩,j⟩
    exact Or.inr ⟨e,⟨k,l⟩,j⟩
  have j : (Z ∩ F) ∪ {x,y} ⊆ F ∩ V := by
    rintro t (⟨w,u⟩|rfl|rfl)
    · exact ⟨u,z w⟩
    · exact hx
    exact hy
  have l : (Z ∩ F).Finite := (g.fin.subset z).inter_of_left _
  have k : Disjoint (Z ∩ F) {x,y} := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨p,q⟩,_⟩ (rfl|rfl)
    · exact fx q
    exact fy p
  have b := (ncard_le_ncard j (g.fin.inter_of_right _)).trans d
  rw [ncard_union_eq k l (finite_singleton _ |>.insert _),ncard_pair ne] at b
  have pre := GM15.IsOArc.isPreconnected_sdiff_of_ncard_le_one r l (by omega)
  obtain ⟨_,⟨_,n⟩,u⟩ := isPreconnected_closed_iff.mp pre (⋃₀ A) (⋃₀ B)
    (closed _ (sep_subset _ _)) (closed _ (sep_subset _ _))
    (sdiff_subset.trans a)
    ⟨x,⟨hx.1,fun u => fx u.2⟩,(a hx.1).resolve_right fx⟩
    ⟨y,⟨hy.1,fun u => fy u.1⟩,(a hy.1).resolve_left fy⟩
  exact n u

structure Rim (D V W : Set X) (E : Set (Set X)) : Prop where
  disc : IsClosedDisc D
  graph : IsGraph V E
  vertices : V ⊆ discBd D
  corners : W ⊆ V
  cover : ⋃₀ E = discBd D
  lonely : ∀ e ∈ E, (e ∩ W).Subsingleton
  two : ∃ a ∈ V, ∃ b ∈ V, a ≠ b

#print axioms marked_common_edge
end Rates.Polygon
end
end SCG.Hardy
