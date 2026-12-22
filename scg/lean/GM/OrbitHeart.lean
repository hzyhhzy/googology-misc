import GM.OrbitPrice
import GM.Enlargement

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
namespace Motion
variable {A : Motion Ω} {B : Motion Φ} {R S T : Patchwork Ω α β} {t u : β → Spin}

variable {L L' : Set (RootedHypergraph α β)} {n n' : RootedHypergraph α β → β}
  {X X' : Patchwork (DisjointUnionQuasiOrder Ω Φ) α β}
  {v : α → Set α} {g : β → β}

def original : DisjointUnionQuasiOrder Ω Φ → WithBot Ω := Sum.elim WithBot.some (fun _ => ⊥)

def strip (X : Patchwork (DisjointUnionQuasiOrder Ω Φ) α β) : PartialPatchwork Ω α β where
  G := X.G
  dom := X.dom
  μ := X.μ
  Δ := X.Δ
  φ e := original (X.φ e)
  dom_subset := X.dom_subset
  μ_nodup := X.μ_nodup
  μ_set := X.μ_set
  Δ_verts := X.Δ_verts
  Δ_free := X.Δ_free

section
omit [Preorder Ω] [Preorder Φ]

theorem real {x : DisjointUnionQuasiOrder Ω Φ} {y : Ω} (h : original x = ↑y) :
    x = Sum.inl y := by
  cases x with
  | inl a => exact congrArg Sum.inl (WithBot.coe_inj.mp h)
  | inr _ => exact (WithBot.coe_ne_bot h.symm).elim

theorem fake {x : DisjointUnionQuasiOrder Ω Φ} (h : original x = ⊥) :
    ∃ y, x = Sum.inr y := by
  cases x with
  | inl _ => exact (WithBot.coe_ne_bot h).elim
  | inr _ => exact ⟨_,rfl⟩

theorem rolled (h : IsPlaceHeart (toPartialPatchwork R) L n (strip X))
    (A : Motion Ω) (k : ∀ e ∈ (rootedLocationCore R.G L).edgeSet, t e = u e) :
    IsPlaceHeart (toPartialPatchwork (A.roll t R)) L n
      (strip ((A.plus Φ).roll u X)) where
  isRootedLocation := h.isRootedLocation
  injOn_newEdge := h.injOn_newEdge
  newEdge_notMem_core := h.newEdge_notMem_core
  vertexSet_eq := h.vertexSet_eq
  edgeSet_eq := h.edgeSet_eq
  roots_eq := h.roots_eq
  ends_core := h.ends_core
  ends_newEdge := h.ends_newEdge
  dom_eq := h.dom_eq
  μ_core e d := by
    change (A.plus Φ).word (u e) (X.φ e) (X.μ e) = A.word (t e) (R.φ e) (R.μ e)
    have z : X.φ e = Sum.inl (R.φ e) := real (h.φ_core d.1)
    rw [k e d.1,z,show X.μ e = R.μ e from h.μ_core d]
    rfl
  μ_newEdge H m := by
    obtain ⟨x,g⟩ := fake (x := X.φ (n H)) (h.φ_newEdge m)
    change (A.plus Φ).word _ (X.φ (n H)) _ = _
    rw [g]
    exact (ite_eq_right (show ¬ (A.plus Φ).active (Sum.inr x) from id)).trans (h.μ_newEdge m)
  Δ_core := h.Δ_core
  Δ_newEdge := h.Δ_newEdge
  φ_core e d := by
    have z : X.φ e = Sum.inl (R.φ e) := real (h.φ_core d)
    change original ((A.plus Φ).act (u e) (X.φ e)) = ↑(A.act (t e) (R.φ e))
    rw [z,k e d]
    rfl
  φ_newEdge H m := by
    obtain ⟨x,g⟩ := fake (x := X.φ (n H)) (h.φ_newEdge m)
    change original ((A.plus Φ).act _ (X.φ (n H))) = _
    rw [g]
    rfl

end

theorem expansion (h : IsRealizableExpansion X X' v g) :
    IsRealizableExpansion (strip X) (strip X') v g := by
  obtain ⟨a,k⟩ := h
  refine ⟨⟨a.vertex_nonempty,a.vertex_subset,a.edge_mem,a.vertex_disjoint,a.edge_injOn,
    a.mem_dom_iff,a.ends_nonempty,a.μ_length,a.μ_mem,a.roots_length,a.roots_mem,a.maps_Δ,?_⟩,k⟩
  intro e d
  change original (X.φ e) ≤ original (X'.φ (g e))
  generalize hb : X.φ e = x
  generalize hc : X'.φ (g e) = y
  have p := a.φ_le e d
  rw [hb,hc] at p
  cases p with
  | inl z => exact WithBot.coe_le_coe.mpr z
  | inr _ => exact le_rfl

#print axioms rolled
#print axioms expansion

end Motion

end
end SCG.GMT
