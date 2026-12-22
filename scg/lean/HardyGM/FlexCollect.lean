import HardyGM.FlexHearts

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

-- Adapted from GraphMinor/GM20/Section5j.lean (theorem_5_5_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Modified here to retain the exact class of output hearts.
theorem collect_at [Infinite β] {𝓕 : Set (Form α β)} {θ : ℕ}
    (hθ : 1 ≤ θ) :
    ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsRootless P → P.IsRemovable →
        IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Marked.Stamped P Hot ℒ Q) →
        (∀ C ∈ ℒ, ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
          (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ Marked.trimmed {W ∈ 𝓕 | IsActive W.base} θ (θ^2), Marked.Stamped P Hot ℒ' Q := by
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

#print axioms collect_at

end Flex
end
end SCG.Hardy
