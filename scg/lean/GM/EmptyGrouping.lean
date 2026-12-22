import GM.VertexBound
import GM.Enlargement

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
namespace SmallBag
variable {α β Ω : Type} {j m n : ℕ} {P : Frame j} {Y : Family P Ω}
  {G H : Patchwork Ω α β} {c : Fin m ≃ G.G.vertexSet} {d : Fin m ≃ H.G.vertexSet}
  {e e' : β}
theorem empty_feasible (a : G.IsRemovable) :
    IsFeasibleGrouping G (emptySubgraph G.G.rootSet) := by
  refine ⟨emptySubgraph_isGrouping _,rfl,_,a.emptySubgraph_isRealization,?_⟩
  intro x hx y _ ne
  refine iff_of_false ?_ not_emptySubgraph_adj
  rintro ⟨D,h,u,v⟩
  obtain ⟨K,g,e⟩ := exists_isComponent_emptySubgraph_singleton (G.G.roots_subset _ hx)
  have k : x ∈ K.verts := by rw [e]; exact Set.mem_singleton _
  have t := h.eq_of_mem g u k
  rw [t,e] at v
  exact ne (Eq.symm v)

theorem heart_removable {X Y : PartialPatchwork Ω α β}
    {L : Set (RootedHypergraph α β)} {f : RootedHypergraph α β → β}
    (a : X.IsRemovable) (h : IsPlaceHeart X L f Y) : Y.IsRemovable := by
  intro e he
  unfold Patchwork.IsRemovableEdge
  rw [h.edgeSet_eq] at he
  rcases he with u|⟨A,v,rfl⟩
  · rw [h.ends_core u,h.Δ_core u]
    exact a _ (mem_rootedLocationCore_edgeSet_iff.mp u).1
  rw [h.ends_newEdge v,h.Δ_newEdge v]
  exact empty_feasible (a.restrict (h.isRootedLocation.isComplemented v).le)

theorem node [Infinite β] {ι : Type} {T : RootedTree ι}
    {τ : ι → RootedHypergraph α β}
    (td : IsTreeDecomposition G.G T τ) (a : G.IsRemovable)
    {t : ι} (v : t ∈ T.verts) (b : (τ t).vertexSet.ncard ≤ n)
    {C : Family P (PartialPatchwork Ω α β)} {s : P.Pt}
    (l : ∀ y ∈ T.children t,
      C.on s (toPartialPatchwork (G.restrict (GM04.cross τ (T.subtreeAt y) y)))) :
    (enlarge (small P n) (congruent C)).on s
      (toPartialPatchwork (G.restrict (GM04.cross τ (T.subtreeAt t) t))) := by
  let X := toPartialPatchwork (G.restrict (GM04.cross τ (T.subtreeAt t) t))
  let L := {A | ∃ y ∈ T.children t, A = GM04.cross τ (T.subtreeAt y) y}
  obtain ⟨u,g⟩ := isRootedLocation_children td v
  obtain ⟨f,Q,h,_⟩ := exists_fresh_isPlaceHeart X u
  have sub := td.cross_le (T.subtreeAt_subset_verts t) (T.self_mem_subtreeAt v)
  have rem : X.IsRemovable := a.restrict sub
  refine ⟨Q,⟨?_,heart_removable rem h⟩,L,u,⟨f,h⟩,?_⟩
  · have e : Q.G.vertexSet = (τ t).vertexSet := h.vertexSet_eq.trans (congrArg Hypergraph.vertexSet g)
    rw [e]
    exact b
  rintro _ ⟨y,m,rfl⟩
  have le := (u.isComplemented ⟨y,m,rfl⟩).le
  exact ⟨_,l y m,GM18.Patchwork.restrict_restrict_equiv (P := toPartialPatchwork G) sub le⟩

#print axioms node

end SmallBag

end
end SCG.GMT
