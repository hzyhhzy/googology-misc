import GM.MarkedSide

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
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

/-- A positional transfer for one edge of a piece. The old root lists
can be used for ordinary pieces, and rolled marches for singletons. -/
structure EdgeMatch (Q Q' : Patchwork Ω α β) (v : α → Set α) (f g : β) : Prop where
  label : Q.φ f ≤ Q'.φ g
  size : (Q.μ f).length = (Q'.μ g).length
  mem : ∀ (i : ℕ) (hi : i < (Q.μ f).length) (hi' : i < (Q'.μ g).length),
    (Q'.μ g)[i] ∈ v (Q.μ f)[i]
  maps : Set.MapsTo (marchMapSubgraph (Q.μ f) (Q'.μ g)) (Q.Δ f).groupings (Q'.Δ g).groupings

-- Adapted from GraphMinor/GM20/Section4e.lean (simulated_of_pieces).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem pieces_of_local {Ω₁ : Type} [Preorder Ω₁] (B : Motion Ω) (C : Motion Ω₁) (u t : β → Spin) {N : ℕ} {Q Q' : Patchwork Ω α β}
    {S S' : Patchwork Ω₁ α β} {A A' : β → RootedHypergraph α β} (hP : Pieces N Q S A)
    (hP' : Pieces N Q' S' A') {ηv : α → Set α} {ηe : β → β} (hη : IsRealizableExpansion (C.roll t S) S' ηv ηe)
    (hmap : ∀ e ∈ S.G.edgeSet, ∃ g : β → β, InjOn g (A e).edgeSet ∧
      MapsTo g (A e).edgeSet (A' (ηe e)).edgeSet ∧ ∀ f ∈ (A e).edgeSet,
        EdgeMatch (B.roll u Q) Q' ηv f (g f)) :
    Simulated (B.roll u Q) Q' := by
  classical
  obtain ⟨hex, H, hH, hcomp⟩ := hη
  choose! G hinj hmaps hgood using hmap
  have hcov : ∀ f ∈ Q.G.edgeSet, ∃ e ∈ S.G.edgeSet, f ∈ (A e).edgeSet := fun f hf ↦ hP.exists_mem hf
  choose! pc hpcE hpcA using hcov
  have hcov' : ∀ f ∈ Q'.G.edgeSet, ∃ e ∈ S'.G.edgeSet, f ∈ (A' e).edgeSet :=
    fun f hf ↦ hP'.exists_mem hf
  choose! pc' hpcE' hpcA' using hcov'
  have hVS : S.G.vertexSet = Q.G.vertexSet := hP.vertexSet_eq
  have hVS' : S'.G.vertexSet = Q'.G.vertexSet := hP'.vertexSet_eq
  have hunique' : ∀ {e f}, e ∈ S'.G.edgeSet → f ∈ (A' e).edgeSet → pc' f = e := fun {e f} he hf ↦
    hP'.eq_of_mem (hpcE' f ((hP'.le _ he).edgeSet_subset hf)) he
      (hpcA' f ((hP'.le _ he).edgeSet_subset hf)) hf
  let ηe₂ : β → β := fun f ↦ G (pc f) f
  have himg : ∀ f ∈ Q.G.edgeSet, ηe₂ f ∈ (A' (ηe (pc f))).edgeSet := by
    intro f hf
    exact hmaps _ (hpcE f hf) (hpcA f hf)
  have good : ∀ f ∈ Q.G.edgeSet, EdgeMatch (B.roll u Q) Q' ηv f (ηe₂ f) :=
    fun f hf => hgood _ (hpcE f hf) f (hpcA f hf)
  have hexp : IsExpansion (B.roll u Q) Q' ηv ηe₂ := by
    refine
    { vertex_nonempty := fun v hv ↦ hex.vertex_nonempty v (hVS ▸ hv)
      vertex_subset := fun v hv ↦ hVS' ▸ hex.vertex_subset v (hVS ▸ hv)
      edge_mem := fun f hf ↦ (hP'.le _ (hex.edge_mem _ (hpcE f hf))).edgeSet_subset (himg f hf)
      vertex_disjoint := fun v₁ h₁ v₂ h₂ hne ↦ hex.vertex_disjoint v₁ (hVS ▸ h₁) v₂ (hVS ▸ h₂) hne
      edge_injOn := ?_
      mem_dom_iff := fun f hf ↦ ?_
      ends_nonempty := fun f hf hd ↦ absurd (hP.dom_Q ▸ hf) hd
      μ_length := fun f hf ↦ (good f (Q.dom_subset hf)).size
      μ_mem := fun f hf ↦ (good f (Q.dom_subset hf)).mem
      roots_length := (congrArg List.length hP.roots_eq.symm).trans (hex.roots_length.trans (congrArg List.length hP'.roots_eq))
      roots_mem := ?_
      maps_Δ := fun f hf ↦ (good f (Q.dom_subset hf)).maps
      φ_le := fun f hf ↦ (good f hf).label }
    · intro f₁ h₁ f₂ h₂ heq
      have he₁ := hpcE f₁ h₁
      have he₂ := hpcE f₂ h₂
      have h₃ := himg f₁ h₁
      rw [show ηe₂ f₁ = ηe₂ f₂ from heq] at h₃
      have hee : ηe (pc f₁) = ηe (pc f₂) :=
        hP'.eq_of_mem (hex.edge_mem _ he₁) (hex.edge_mem _ he₂) h₃ (himg f₂ h₂)
      have hpp : pc f₁ = pc f₂ := hex.edge_injOn he₁ he₂ hee
      have heq' : G (pc f₂) f₁ = G (pc f₂) f₂ := by
        have : G (pc f₁) f₁ = G (pc f₂) f₂ := heq
        rwa [hpp] at this
      exact hinj _ he₂ (hpp ▸ hpcA f₁ h₁) (hpcA f₂ h₂) heq'
    · have h₁ : ηe₂ f ∈ Q'.G.edgeSet :=
        (hP'.le _ (hex.edge_mem _ (hpcE f hf))).edgeSet_subset (himg f hf)
      change f ∈ Q.dom ↔ _
      rw [hP.dom_Q, hP'.dom_Q]
      exact iff_of_true hf h₁
    · intro i hi hi'
      change i < Q.G.roots.length at hi
      change Q'.G.roots[i] ∈ ηv Q.G.roots[i]
      simp only [← hP.roots_eq, ← hP'.roots_eq] at hi hi' ⊢
      exact hex.roots_mem i hi hi'
  obtain ⟨δ, hδ, hHeq⟩ := id hH
  have hfree : ∀ e' ∈ S'.G.edgeSet, e' ∉ ηe '' S.G.edgeSet → _ := fun e' he' hne ↦
    hP'.exists_choice he' (hδ e' ⟨he', hne⟩)
  choose! D hD₁ hD₂ hD₃ using hfree
  let d₂ : β → (⊤ : SimpleGraph α).Subgraph := fun f' ↦
    if pc' f' ∈ ηe '' S.G.edgeSet then emptySubgraph (Q'.G.ends f') else D (pc' f') f'
  have hd₂in : ∀ {f'}, pc' f' ∈ ηe '' S.G.edgeSet → d₂ f' = emptySubgraph (Q'.G.ends f') :=
    fun hi ↦ ite_eq_left hi
  have hd₂out : ∀ {f'}, pc' f' ∉ ηe '' S.G.edgeSet → d₂ f' = D (pc' f') f' := fun hi ↦ ite_eq_right hi
  let F : Set β := ηe₂ '' Q.G.edgeSet
  let H₂ := realizationOf (Q'.deleteEdges F).G.toHypergraph d₂
  have hH₂ : (Q'.deleteEdges F).IsRealization H₂ := by
    refine ⟨d₂, fun f' hf' ↦ ?_, rfl⟩
    have hE : f' ∈ Q'.G.edgeSet := hf'.1
    change d₂ f' ∈ Q'.Δ f'
    by_cases hi : pc' f' ∈ ηe '' S.G.edgeSet
    · rw [hd₂in hi]
      exact hP'.emptySubgraph_mem (hpcE' _ hE) (hpcA' _ hE)
    · rw [hd₂out hi]
      exact hD₁ _ (hpcE' _ hE) hi _ (hpcA' _ hE)
  have hvH : H.verts = Q'.G.vertexSet := hH.verts_eq.trans hVS'
  have hvH₂ : H₂.verts = Q'.G.vertexSet := hH₂.verts_eq
  have claimA : ∀ a b, H₂.Adj a b → sameComponent H a b := by
    intro a b hab
    obtain ⟨f', hf', hadj⟩ := realizationOf_adj.mp hab
    have hE : f' ∈ Q'.G.edgeSet := hf'.1
    by_cases hi : pc' f' ∈ ηe '' S.G.edgeSet
    · rw [hd₂in hi] at hadj
      exact absurd hadj not_emptySubgraph_adj
    · rw [hd₂out hi] at hadj
      have h₁ := hD₂ _ (hpcE' _ hE) hi a b f' (hpcA' _ hE) hadj
      apply sameComponent_of_adj
      rw [hHeq]
      exact realizationOf_adj.mpr ⟨pc' f', ⟨hpcE' _ hE, hi⟩, h₁⟩
  have claimB : ∀ a b, H.Adj a b → sameComponent H₂ a b := by
    intro a b hab
    rw [hHeq] at hab
    obtain ⟨e', he', hadj⟩ := realizationOf_adj.mp hab
    have he₁ : e' ∈ S'.G.edgeSet := he'.1
    have he₂ : e' ∉ ηe '' S.G.edgeSet := he'.2
    refine sameComponent.mono ⟨?_, ?_⟩ (hD₃ e' he₁ he₂ a b hadj)
    · rw [realizationOf_verts, hvH₂]
      · exact (hP'.le e' he₁).vertexSet_subset
      · intro f hf
        have hE := (hP'.le e' he₁).edgeSet_subset hf
        rw [(Q'.Δ f).verts_eq _ (hD₁ e' he₁ he₂ f hf), Q'.Δ_verts f hE,
          (hP'.le e' he₁).ends_eq f hf]
    · intro x y hxy
      obtain ⟨f', hf', hadj'⟩ := realizationOf_adj.mp hxy
      have hE := (hP'.le e' he₁).edgeSet_subset hf'
      have hpc : pc' f' = e' := hunique' he₁ hf'
      have hnot : f' ∉ F := by
        rintro ⟨f, hf, rfl⟩
        have hee := hP'.eq_of_mem he₁ (hex.edge_mem _ (hpcE f hf)) hf' (himg f hf)
        exact he₂ ⟨pc f, hpcE f hf, hee.symm⟩
      refine realizationOf_adj.mpr ⟨f', ⟨hE, hnot⟩, ?_⟩
      rw [hd₂out (by rwa [hpc]), hpc]
      exact hadj'
  refine ⟨ηv, ηe₂, hexp, H₂, hH₂, fun v hv ↦ ?_⟩
  have hv' : v ∈ S.G.vertexSet := hVS ▸ hv
  obtain ⟨D₀, hD₀, hDv⟩ := hcomp v hv'
  have hsub : ηv v ⊆ H₂.verts := by
    rw [hvH₂, ← hVS']
    exact hex.vertex_subset v hv'
  rw [exists_isComponent_verts_eq_iff (hex.vertex_nonempty v hv') hsub]
  refine ⟨fun a ha b hab ↦ ?_, fun a ha b hb ↦ ?_⟩
  · obtain ⟨D₁, hD₁', ha', hb'⟩ := sameComponent_iff_connectedIn.mp (claimA a b hab)
    have heq := hD₁'.eq_of_mem hD₀ ha' (hDv ▸ ha)
    rw [← hDv, ← heq]
    exact hb'
  · refine sameComponent_of_forall_adj (by rw [hvH, hvH₂]) claimB
      (sameComponent_iff_connectedIn.mpr ⟨D₀, hD₀, hDv ▸ ha, hDv ▸ hb⟩)

#print axioms pieces_of_local

end Marked

end Halls

end
end SCG.GMT
