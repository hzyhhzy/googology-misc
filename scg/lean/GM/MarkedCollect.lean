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

-- Adapted from GraphMinor/GM20/Section5j.lean (theorem_5_5_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem replace [Infinite β] {𝓕 : Set (Form α β)} (h𝓕 : Rated 𝓕) {θ : ℕ}
    (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (Form α β), Rated 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsRootless P → P.IsRemovable →
        IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Stamped P Hot ℒ Q) →
        (∀ C ∈ ℒ, ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
          (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ 𝓕', Stamped P Hot ℒ' Q := by
  let 𝓗 := {W ∈ 𝓕 | IsActive W.base}
  have b : Rated 𝓗 := h𝓕.mono fun _ h => h.1
  refine ⟨_,b.trimmed (fun _ h => h.2) θ (θ^2),?_⟩
  intro P Hot Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 _ hWG hWθ hr hrm hS hheart hside
  obtain ⟨Q, hQ, e, hQe, hm⟩ := hheart
  have hD := sideData_of_tangle hTB h𝒯 hWG hr hS hside
  have hfinM := finite_inM (lam := lam) (W := W) (θ := θ) h𝒯
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  have hcard := theorem_5_2_card (θ := θ) hTB h𝒯 hWfin hWG
  obtain ⟨Q',e',F,hQ',old,f,n,i,c,cut,z⟩ := side_heart hD hQe hfinM
  let B : Form α β := ⟨Q', Q.marks ∩ (Q'.G.edgeSet \ F),fun _ h => h.2.1⟩
  refine ⟨_, hD.isFine, hD.isRootedLocation, isolates_sideSet hTB h𝒯 hθ hS hD, B, ?_,e',hQ',?_⟩
  · let Z := Q'.G.vertexSet ∩ separatorSet lam P.G.toHypergraph 𝒯 W θ
    obtain ⟨fin,bound⟩ := separatorSet_finite_ncard (lam := lam) (W := W) (θ := θ) hTB h𝒯 hWG
    have small : Z.ncard ≤ θ ^ 2 := by
      apply (Set.ncard_le_ncard inter_subset_right fin).trans
      rw [sq]
      exact bound.trans (Nat.mul_le_mul hWθ (Nat.sub_le _ _))
    refine ⟨Q,⟨hQ,heart_isActive hS.fine hQe⟩,F,Z,
      ⟨?_,heart_isRemovable hrm hD.isFine hQ',f.trans Q'.dom_subset,inter_subset_left,i,
        ?_,?_,c,rfl⟩,n.trans (hcard.trans hWθ),small⟩
    · change Q'.G.roots = []
      rw [hQ'.roots_eq]
      cases h : P.G.roots with
      | nil => rfl
      | cons a l =>
        have : a ∈ P.G.rootSet := by change a ∈ P.G.roots; simp [h]
        exact absurd this (show a ∉ P.G.rootSet from by rw [show P.G.rootSet = ∅ from hr]; simp)
    · intro g hg ha v hv hi
      obtain ⟨p,hp,hv'⟩ := cut g hg ha v hv hi
      exact ⟨hv,mem_separatorSet_iff.mpr ⟨_,_,hp,hv'⟩⟩
    · intro g hg v hv
      obtain ⟨p,hp,hv'⟩ := z g hg v hv
      exact ⟨Q'.G.vertex_mem_of_inc hv,mem_separatorSet_iff.mpr ⟨_,_,hp,hv'⟩⟩
  · intro g hg
    obtain ⟨C,hC,hC',eq₁,eq₂⟩ := old _ hg.2
    obtain ⟨D,hD',eq,j⟩ := hm _ hg.1
    cases hQe.injOn_newEdge hC hD' (eq₁.trans eq.symm)
    exact ⟨C,hC',eq₂,j⟩

#print axioms replace

end Marked

end Halls

end
end SCG.GMT
