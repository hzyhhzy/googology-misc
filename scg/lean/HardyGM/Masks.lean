import HardyGM.Fare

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Family P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


namespace Mask
variable {ι : Ω ↪o Φ} {Ξ : Type}
  (E : Expanded ι α β) (name : E.loc → Ξ)


abbrev newAt (e : β) := ∃ A ∈ E.loc, E.fresh A = e

def marked : Patchwork (DisjointUnionQuasiOrder Φ Ξ) α β where
  G := E.base.G
  dom := E.base.dom
  μ := E.base.μ
  Δ := E.base.Δ
  φ e := show Φ ⊕ Ξ from if h : newAt E e then .inr (name ⟨h.choose,h.choose_spec.1⟩)
    else .inl (E.whole.φ e)
  dom_subset := E.base.dom_subset
  μ_nodup := E.base.μ_nodup
  μ_set := E.base.μ_set
  Δ_verts := E.base.Δ_verts
  Δ_free := E.base.Δ_free

theorem partEdge {e : β} (m : e ∈ (rootedLocationCore E.part.G E.loc).edgeSet) :
    e ∈ E.whole.G.edgeSet := by
  rw [E.comp.G_eq]
  exact (mem_rootedLocationCore_edgeSet_iff.mp m).1

theorem oldLabel {e : β} (m : e ∈ (rootedLocationCore E.part.G E.loc).edgeSet) :
    (marked E name).φ e = Sum.inl (E.whole.φ e) := by
  have k : ¬newAt E e := by
    rintro ⟨A,h,rfl⟩
    exact E.heart.newEdge_notMem_core h m
  exact dite_eq_right k

theorem newLabel {A : RootedHypergraph α β} (m : A ∈ E.loc) :
    (marked E name).φ (E.fresh A) = Sum.inr (name ⟨A,m⟩) := by
  have t : newAt E (E.fresh A) := ⟨A,m,rfl⟩
  unfold marked
  dsimp
  rw [dite_eq_left t]
  exact congrArg Sum.inr (congrArg name (Subtype.ext
    (E.heart.injOn_newEdge t.choose_spec.1 m t.choose_spec.2)))

theorem complete [Preorder Ξ] :
    IsCompletion (ι.trans (DisjointUnionQuasiOrder.inlEmb Φ Ξ)) E.base (marked E name) := by
  refine ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro e m x h
  rw [E.heart.edgeSet_eq] at m
  rcases m with g|⟨A,u,rfl⟩
  · rw [oldLabel E name g]
    have a := (mem_rootedLocationCore_edgeSet_iff.mp g).1
    rw [E.heart.φ_core g] at h
    rw [E.comp.φ_eq a h]
    rfl
  rw [E.heart.φ_newEdge u] at h
  exact (WithBot.coe_ne_bot h.symm).elim

theorem member_sub {A : RootedHypergraph α β} (m : A ∈ E.loc) :
    A.toHypergraph ≤ E.whole.G.toHypergraph := by
  rw [E.comp.G_eq]
  exact (E.heart.isRootedLocation.isComplemented m).le

theorem main_size {n : ℕ}
    (u : E.whole.G.vertexSet.ncard ≤ n) (v : E.whole.G.edgeSet.ncard ≤ n) :
    E.base.G.vertexSet.ncard ≤ n ∧ E.base.G.edgeSet.ncard ≤ n+TreesOf.space n := by
  have l : E.loc ⊆ Pieces.all E.whole.G := fun _ h => member_sub E h
  have fin := Pieces.finite E.whole.G
  have v' := (Set.ncard_le_ncard l fin).trans ((Pieces.count _).trans (size_bound u v))
  have t := rootedLocationCore_le E.heart.isRootedLocation
  have r : (rootedLocationCore E.part.G E.loc).vertexSet ⊆ E.whole.G.vertexSet := by
    rw [E.comp.G_eq]
    exact t.vertexSet_subset
  rw [E.heart.edgeSet_eq,E.heart.vertexSet_eq]
  exact ⟨(Set.ncard_le_ncard r E.whole.G.vertexSet_finite).trans u,
    (Set.ncard_union_le ..).trans (Nat.add_le_add
      ((Set.ncard_le_ncard (fun _ h => partEdge E h) E.whole.G.edgeSet_finite).trans v)
      ((Set.ncard_image_le (fin.subset l)).trans v'))⟩

end Mask
end Costs
#print axioms Costs.Mask.main_size
#print axioms Costs.Mask.complete
end
end SCG.Hardy
