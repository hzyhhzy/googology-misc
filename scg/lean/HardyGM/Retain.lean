import HardyGM.WidthTags

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT SCG.GMT.SmallBag
namespace WidthCost
variable {α β Ω I : Type} [Preorder Ω] {w : Lane} {m : ℕ}

variable {G H : Patchwork Ω α β} {c : Fin m ≃ G.G.vertexSet} {d : Fin m ≃ H.G.vertexSet}

-- Adapted from GM/VertexEmbedding.lean, retaining the map of every edge.
theorem match_with (r : root G c = root H d) (rem : H.IsRemovable)
    (f : G.G.edgeSet → H.G.edgeSet) (inj : Function.Injective f)
    (comp : ∀ x, SmallBag.tag (G := G) c x.val = SmallBag.tag (G := H) d (f x).val ∧
      G.φ x.val ≤ H.φ (f x).val) :
    ∃ u g, IsRealizableExpansion G H u g ∧ ∀ x, g x.val = (f x).val := by
  let u := coordMap c d
  let g := fun x => if a : x ∈ G.G.edgeSet then (f ⟨x,a⟩).val else x
  have gEq (x) (a : x ∈ G.G.edgeSet) : g x = (f ⟨x,a⟩).val := dite_eq_left a
  have b : Set.BijOn u G.G.vertexSet H.G.vertexSet := coordMap_bijOn c d
  have p : H.G.roots = G.G.roots.map u :=
    (map_coordMap_eq_of_pullList_eq c d
      (fun _ h => G.G.roots_subset _ h) (fun _ h => H.G.roots_subset _ h)
      (congrArg Subtype.val r)).symm
  have good (x) (a : x ∈ G.G.edgeSet) :
      SmallBag.tag (G := G) c x = SmallBag.tag (G := H) d (g x) ∧ G.φ x ≤ H.φ (g x) := by
    rw [gEq x a]
    exact comp ⟨x,a⟩
  have q (x) (a : x ∈ G.dom) :
      H.μ (g x) = (G.μ x).map u :=
    (map_ordered (good x (G.dom_subset a)).1 a).1
  refine ⟨fun v => {u v},g,rem.isRealizableExpansion_of_singleton ?_ (fun _ _ => ⟨_,rfl⟩),
    fun x => gEq x.val x.property⟩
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


end WidthCost

#print axioms WidthCost.match_with

end
end SCG.Hardy
