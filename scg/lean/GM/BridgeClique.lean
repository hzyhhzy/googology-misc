import SCGDrumClique
import GM.Triple
import GraphMinor.GM20.Section10c

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open GM20 SCG.Graph
variable {m n : ℕ} {Ω : Type}

/-- Convert clique minors on an ambient vertex type to a minor on the
actual support. This also works for empty cliques and isolated vertices. -/
theorem supported_clique {α β : Type} {G : Hypergraph α β}
    {R : α → α → Prop} (adj : ∀ x y, G.skeleton.Adj x y → R x y)
    (h : HasCliqueMinor G m) :
    Nonempty (Minor (Clique (Fin m)) (fun u v : G.vertexSet => R u.val v.val)) := by
  obtain ⟨a,b,c,d⟩ := h
  have subset (i) : a i ⊆ Set.range (Subtype.val : G.vertexSet → α) :=
    fun x u => ⟨⟨_,(b i).2.1 u⟩,rfl⟩
  refine ⟨⟨fun i => Subtype.val ⁻¹' a i,?_,?_,?_⟩⟩
  · intro i
    have j := Joined.of_reach (a i) (b i).1 (b i).2.2 (fun _ _ h => h.2.2)
    exact j.pull Subtype.val_injective (subset i) (fun _ _ h => adj _ _ h.1)
  · intro i j z u v
    by_contra l
    exact Set.disjoint_left.mp (c _ _ l) u v
  · intro i j e
    obtain ⟨x,u,y,v,w⟩ := d _ _ e
    exact ⟨⟨x,(b i).2.1 u⟩,u,⟨y,(b j).2.1 v⟩,v,Or.inr (adj _ _ w)⟩

theorem Triple.clique {T : Triple n Ω} (h : HasCliqueMinor T.hyper m) :
    Nonempty (Minor (Clique (Fin m)) (fun u v : T.joints =>
      ∃ i k l, T.socket i k = u.val ∧ T.socket i l = v.val)) := by
  exact supported_clique (R := fun u v => ∃ i k l, T.socket i k = u ∧ T.socket i l = v)
    (fun _ _ e => (T.skeleton.mp e).2) h

#print axioms Triple.clique

end
end SCG.GMT
