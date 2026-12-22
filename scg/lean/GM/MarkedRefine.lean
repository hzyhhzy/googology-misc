import GM.MarkedSeparators
import GM.MarkedCollect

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

-- Adapted from GraphMinor/GM20/Section5j.lean (theorem_5_6_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem refinement [Infinite β] {𝓕 : Set (Form α β)} (h𝓕 : Rated 𝓕) {θ : ℕ}
    (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (Form α β), Rated 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → Sparse P.G Hot → IsRootless P → P.IsRemovable → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Stamped P Hot ℒ Q) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ 𝓕', Stamped P Hot ℒ' Q := by
  obtain ⟨𝓕₁, h₁, H₁⟩ := separators h𝓕 hθ
  obtain ⟨𝓕₂, h₂, H₂⟩ := divide h₁ θ
  obtain ⟨𝓕₃, h₃, H₃⟩ := replace h₂ hθ
  refine ⟨𝓕₃, h₃, ?_⟩
  intro P Hot Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ sp hr hrem hfine hiso hheart
  obtain ⟨ℒ₁, W', hW', hS₁, hh₁, hM₁⟩ := H₁ P Hot Λ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hfine hiso hheart
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  have a := hW'.trans hWG
  have b := (Set.ncard_le_ncard hW' hWfin).trans hWθ
  obtain ⟨ℒ₂, hS₂, hh₂, hM₂⟩ := H₂ P Hot Λ lam 𝒯 θ₀ W' ℒ₁ hTB h𝒯 hθ₀ a b sp hrem hS₁ hh₁ hM₁
  exact H₃ P Hot Λ lam 𝒯 θ₀ W' ℒ₂ hTB h𝒯 hθ₀ a b hr hrem hS₂ hh₂ hM₂

#print axioms refinement

end Marked

end Halls

end
end SCG.GMT
