import GM.Total
import GM.GlobalLayers

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper
namespace Grove
variable {I : Type} {ι : I → Type} {r j k : ℕ}
  {T : ∀ i, RootedTree (ι i)} {rank : ∀ i, ι i → ℕ}
open GraphMinor.GM18
variable {α β Ω : Type} [Preorder Ω] {P : Frame j}
  {D : Family P I} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β}
variable [Infinite β] [∀ i, Fintype (ι i)] {C : Family P (PartialPatchwork Ω α β)}
  {Y : Family P Ω} {S : ∀ i, SimpleGraph (ι i)} {σ : ∀ i, ι i → Hypergraph α β}


open Set

omit [Infinite β] in
theorem wb_of_nodes {A : Type} {V : A → Patchwork Ω α β} (w : WellQuasiOrderedLE Ω)
    {X : Set A} (h : X.PartiallyWellOrderedOn (sim V)) :
    WellBehaved (toPartialPatchwork '' (V '' X)) := by
  refine (wellBehaved_image_toPartialPatchwork_iff w _).2 ?_
  intro x v
  choose f p e using v
  obtain ⟨i,j,g,c⟩ := partiallyWellOrderedOn_iff_exists_lt.mp h f p
  exact ⟨i,j,g,by rw [← e i,← e j]; exact c⟩

-- Adapted from GraphMinor/GM18/Section6Part2.lean (lemma_6_6_claim_2).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem local_nodes (w : WellQuasiOrderedLE Ω) {𝒞 : Set (PartialPatchwork Ω α β)} (c : WellBehaved 𝒞)
    (root : ∀ i, IsRootless (H i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ i v X, IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → X ∈ 𝒞)
    (allT : ∀ i, (T i).verts = Finset.univ)
    (eqS : ∀ i, arborescenceUnderlying (T i) = S i)
    (dec : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (eqσ : ∀ i v, (τ i v).toHypergraph = σ i v) :
    (strata T τ).LocalWqo (sim (piece H T τ)) := by
  intro X h
  have tips := wellBehaved_equivClosure (wb_of_nodes w h)
  have a := theorem_6_3_proof (wellBehaved_rootingClosure c) tips
  have m : toPartialPatchwork '' (piece H T τ '' X) ⊆
      enlargementClass (rootingClosure 𝒞) (equivClosure
        (toPartialPatchwork '' (piece H T τ '' {y | ∃ x ∈ X, (strata T τ).edge x y}))) := by
    rintro _ ⟨_,⟨⟨i,v⟩,e,rfl⟩,rfl⟩
    obtain ⟨Q,g,L,d,t,u⟩ := lemma_6_6_claim_1 (root i) (proper i) (allT i) (eqS i)
      (dec i) (eqσ i) (pieces i) v
    refine ⟨Q,g,L,d,t,?_⟩
    intro A b
    obtain ⟨y,l,k⟩ := u A b
    exact ⟨_,⟨_,⟨⟨i,y⟩,⟨⟨i,v⟩,e,Child.atTree l⟩,rfl⟩,rfl⟩,k⟩
  rw [partiallyWellOrderedOn_iff_exists_lt]
  intro f p
  exact (wellBehaved_image_toPartialPatchwork_iff w _).1 (a.mono m)
    (fun n => piece H T τ (f n)) (fun n => ⟨_,p n,rfl⟩)

theorem all_nodes (w : WellQuasiOrderedLE Ω) {𝒞 : Set (PartialPatchwork Ω α β)} (c : WellBehaved 𝒞)
    (root : ∀ i, IsRootless (H i))
    (proper : ∀ i, IsProper (H i).G.toHypergraph (S i) (σ i))
    (pieces : ∀ i v X, IsPiece (toPartialPatchwork (H i)) (S i) (σ i) v X → X ∈ 𝒞)
    (allT : ∀ i, (T i).verts = Finset.univ)
    (eqS : ∀ i, arborescenceUnderlying (T i) = S i)
    (dec : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))
    (eqσ : ∀ i v, (τ i v).toHypergraph = σ i v)
    (bd : ∀ i, ∀ u ∈ (T i).edges, (τ i u).roots.length ≤ k) :
    WellQuasiOrdered (sim (piece H T τ)) := by
  have b : ∀ i, ∀ u ∈ (T i).edges, order T τ i u ≤ k := by
    intro i u e
    rw [order,(dec i).isTreeDecomposition.edgeOrder_eq_length_roots e]
    exact bd i u e
  exact Layers.global_wqo (R := sim (piece H T τ))
    (gap (R := sim (piece H T τ)) (fun x y => Simulated.trans x y) (linked dec))
    (local_nodes w c root proper pieces allT eqS dec eqσ)
    (fun x => height_le b x.1 x.2)

#print axioms all_nodes

end Grove

end
end SCG.GMT
