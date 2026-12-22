import GM.VertexTags

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
namespace SmallBag
variable {α β Ω : Type} {j m n : ℕ} {P : Frame j} {Y : Family P Ω}
  {G H : Patchwork Ω α β} {c : Fin m ≃ G.G.vertexSet} {d : Fin m ≃ H.G.vertexSet}
  {e e' : β}
variable [Preorder Ω]

/-- An injection on the *actual* edges can be extended off the ground
set by identity. This works for an empty alphabet of edge names too. -/
theorem match_edges (r : root G c = root H d) (rem : H.IsRemovable)
    (f : G.G.edgeSet → H.G.edgeSet) (inj : Function.Injective f)
    (comp : ∀ x, tag (G := G) c x.val = tag (G := H) d (f x).val ∧
      G.φ x.val ≤ H.φ (f x).val) : Simulated G H := by
  let u := coordMap c d
  let g := fun x => if a : x ∈ G.G.edgeSet then (f ⟨x,a⟩).val else x
  have gEq (x) (a : x ∈ G.G.edgeSet) : g x = (f ⟨x,a⟩).val := dite_eq_left a
  have b : Set.BijOn u G.G.vertexSet H.G.vertexSet := coordMap_bijOn c d
  have p : H.G.roots = G.G.roots.map u :=
    (map_coordMap_eq_of_pullList_eq c d
      (fun _ h => G.G.roots_subset _ h) (fun _ h => H.G.roots_subset _ h)
      (congrArg Subtype.val r)).symm
  have good (x) (a : x ∈ G.G.edgeSet) :
      tag (G := G) c x = tag (G := H) d (g x) ∧ G.φ x ≤ H.φ (g x) := by
    rw [gEq x a]
    exact comp ⟨x,a⟩
  have q (x) (a : x ∈ G.dom) :
      H.μ (g x) = (G.μ x).map u :=
    (map_ordered (good x (G.dom_subset a)).1 a).1
  refine ⟨fun v => {u v},g,rem.isRealizableExpansion_of_singleton ?_ (fun _ _ => ⟨_,rfl⟩)⟩
  exact {
    vertex_nonempty := fun _ _ => Set.singleton_nonempty _
    vertex_subset := fun _ h => Set.singleton_subset_iff.mpr (b.mapsTo h)
    edge_mem := fun x a => (gEq x a).symm ▸ (f ⟨x,a⟩).property
    vertex_disjoint := fun _ a _ l ne => Set.disjoint_singleton.mpr (fun eq =>
      ne (b.injOn a l eq))
    edge_injOn := by
      intro x a y l h
      rw [gEq x a,gEq y l] at h
      exact congrArg Subtype.val (inj (Subtype.ext h))
    mem_dom_iff := fun x a => dom (good x a).1
    ends_nonempty := by
      intro x a no v inc
      refine ⟨u v,rfl,?_⟩
      change u v ∈ H.G.ends (g x)
      rw [← ends (good x a).1 no]
      exact ⟨v,inc,rfl⟩
    μ_length := fun x a => by rw [q x a,List.length_map]
    μ_mem := fun x a i hi hj => by simp [q x a]
    roots_length := by rw [p,List.length_map]
    roots_mem := fun i hi hj => by simp [p]
    maps_Δ := fun x a => (map_ordered (good x (G.dom_subset a)).1 a).2
    φ_le := fun x a => (good x a).2
  }

#print axioms match_edges

end SmallBag

end
end SCG.GMT
