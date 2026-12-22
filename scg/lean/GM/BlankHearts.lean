import GM.HallRefine
import GM.HallLift
import GraphMinor.GM20.Section5k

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

open GraphMinor.GM10 Hypergraph
variable {𝓕 𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)}
-- Adapted from GraphMinor/GM20/Section5k.lean (theorem_5_7_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

/-- The final fine heart has an unassigned label at each edge. -/
def blank (P : Frame j) (Ω : Type) (𝓕 : Set (UnlabeledPatchwork α β)) :
    Family P (PartialPatchwork Ω α β) where
  on _ R := ∃ Q ∈ 𝓕, IsCompletionOf Q R
  grow _ h := h

theorem compatible {X : UnlabeledPatchwork α β} {R : PartialPatchwork Ω α β}
    {M : Patchwork Φ α β} {a : Ω ↪o Φ}
    (c : IsCompletionOf X R) (e : IsCompletion a R M) : IsCompletionOf X M := by
  refine ⟨e.G_eq.trans c.G_eq,e.dom_eq.trans c.dom_eq,fun d h => ?_,fun d h => ?_⟩
  · have t : d ∈ R.dom := c.dom_eq ▸ h
    exact (e.μ_eq t).trans (c.μ_eq h)
  have t : d ∈ R.G.edgeSet := by rw [c.G_eq]; exact h
  exact (e.Δ_eq t).trans (c.Δ_eq h)

theorem blank_static (h : Steady b0 𝓕) :
    GM18.WellBehaved (support (blank P Ω 𝓕)) := by
  intro Φ _ a w G m
  refine h.static Φ w G ?_
  intro i
  obtain ⟨R,⟨_,Q,v,c⟩,e⟩ := m i
  exact ⟨Q,v,compatible c e⟩

theorem blank_price (h : Steady b0 𝓕) :
    Guarded True b0 (blank P Ω 𝓕) := by
  intro j Q f Φ _ a Z z w
  have := w trivial
  refine h.pay z id (fun _ _ m => m.1) ?_
  rintro s M ⟨_,R,⟨Q,v,c⟩,e⟩
  exact ⟨Q,v,compatible c e⟩

theorem to_blank {J : Type} [LinearOrder J]
    {lam : Hypergraph α β × Hypergraph α β → J} {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    {L : Set (RootedHypergraph α β)} {A : UnlabeledPatchwork α β}
    (f : IsFine H.G L) (l : IsRootedLocation H.G L)
    (i : Isolates H.G.toHypergraph lam θ 𝒯 (rootedLocationToLocation H.G L))
    (m : A ∈ 𝓕) (e : HasPatchworkHeart (H.relabel fun _ => ()) L A) :
    ∃ L X, IsOmegaPlace (toPartialPatchwork H) L ∧ HasPlaceHeart (toPartialPatchwork H) L X ∧
      (blank P Ω 𝓕).on s X ∧ Isolates H.G.toHypergraph lam θ 𝒯 (rootedLocationToLocation H.G L) := by
  obtain ⟨d,h⟩ := e
  exact ⟨L,A.relabel (fun _ => ⊥),⟨fun _ _ => WithBot.coe_ne_bot,l⟩,
    ⟨d,placeHeart_of_patchworkHeart f h⟩,⟨A,m,isCompletionOf_relabel _ _⟩,i⟩

#print axioms blank_price
#print axioms to_blank

end Halls

end
end SCG.GMT
