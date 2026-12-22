import SCGJoinedLift
import GraphMinor.GM04.Patchwork.Defs

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

variable {α β γ δ Ω : Type} {P : Patchwork Ω α β} {Q : Patchwork Ω γ δ}
  {f : α → Set γ} {g : β → δ} {u : α}

theorem joined_componentVerts (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) :
    Joined K.Adj (componentVerts K x) := by
  refine ⟨⟨_,self_mem_componentVerts _ _⟩,?_⟩
  rintro P step u ⟨hu,r⟩ p v ⟨hv,t⟩
  have aux (a b : K.verts) (w : K.coe.Reachable a b) (ha : K.coe.Reachable x a) (z : P a.val) :
      P b.val ∧ K.coe.Reachable x b := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at w
    induction w with
    | refl => exact ⟨z,ha⟩
    | @tail b c _ m ih =>
      have h := ih.2.trans m.reachable
      exact ⟨step b.val ⟨b.property,ih.2⟩ c.val ⟨c.property,h⟩ m ih.1,h⟩
  exact (aux _ _ (r.symm.trans t) r p).1

/-- In a realization, every adjacency comes from one active hyperedge. -/
theorem in_patch {K : (⊤ : SimpleGraph α).Subgraph} (k : P.IsRealization K)
    {u v : α} (a : K.Adj u v) : ∃ e ∈ P.G.edgeSet, P.G.Inc e u ∧ P.G.Inc e v := by
  obtain ⟨d,b,rfl⟩ := k
  obtain ⟨e,h,r⟩ := realizationOf_adj.mp a
  have z := ((P.Δ e).verts_eq (d e) (b e h)).trans (P.Δ_verts e h)
  exact ⟨e,h,z.le ((d e).edge_vert r),z.le ((d e).edge_vert ((d e).adj_symm r))⟩

/-- A realized branch can travel only through edges not selected
as the images of source edges. -/
theorem branch_joined [Preorder Ω] (a : IsRealizableExpansion P Q f g)
    (h : u ∈ P.G.vertexSet) {R : γ → γ → Prop}
    (k : ∀ e ∈ Q.G.edgeSet, e ∉ g '' P.G.edgeSet →
      ∀ v w, Q.G.Inc e v → Q.G.Inc e w → R v w) : Joined R (f u) := by
  obtain ⟨K,q,m⟩ := a.2
  obtain ⟨D,⟨x,rfl⟩,e⟩ := m _ h
  rw [← e,component_verts]
  apply (joined_componentVerts _ _).mono
  intro v _ w _ r
  obtain ⟨z,s,t,u⟩ := in_patch q r
  exact Or.inr (k z s.1 s.2 v w t.1 u.1)

#print axioms branch_joined

end
end SCG.GMT
