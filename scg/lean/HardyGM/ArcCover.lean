import HardyGM.ArcRealize

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}


variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

omit [T2Space Y] in
/-- An upper bound for the cuffs of any component, from a connected cover
of the boundary of the whole cut surface. -/
theorem cuff_cover {I : Type} [Finite I] (hY : IsSurface Y) (y : Y) (A : I → Set Y)
    (h : ∀ i, IsPreconnected (A i)) (k : ∀ i, A i ⊆ bd Y)
    (t : ∀ z ∈ bd Y, ∃ i, z ∈ A i) : numCuffs (connectedComponent y) ≤ Nat.card I := by
  have : LocallyConnectedSpace Y := hY.locallyConnected
  let W := connectedComponent y
  have hw : IsOpen W := isOpen_connectedComponent
  have ex : ∀ D : cuffs W, ∃ x : W, x ∈ bd W ∧ D.val = connectedComponentIn (bd W) x := by
    intro D
    obtain ⟨x,hx,e⟩ := D.property
    exact ⟨x,hx,e.symm⟩
  choose x hx e using ex
  choose f hf using fun D => t _ ((mem_bd_sub hw).mp (hx D))
  change (cuffs W).ncard ≤ _
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective f ?_
  intro D E p
  have b : (x E).val ∈ A (f D) := p.symm ▸ hf E
  have r : A (f D) ⊆ W := by
    unfold W
    rw [connectedComponent_eq (x D).property]
    exact (h _).subset_connectedComponent (hf D)
  let B := (Subtype.val : W → Y) ⁻¹' A (f D)
  have c : IsPreconnected B := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    unfold B
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact r)]
    exact h _
  have s : B ⊆ bd W := fun v l => (mem_bd_sub hw).mpr (k _ l)
  exact Subtype.ext ((e D).trans ((connectedComponentIn_eq
    (c.subset_connectedComponentIn (show x D ∈ B from hf D) s (show x E ∈ B from b))).trans
      (e E).symm))

theorem cut_map_bd (hY : IsSurface Y) (hψ : IsCutMap ψ F) (hF : IsClosed F) (x : Y) :
    x ∈ bd Y ↔ ψ x ∈ bd S ∪ F := by
  have : CompactSpace Y := hY.1
  constructor
  · intro u
    by_cases e : ψ x ∈ F
    · exact Or.inr e
    exact Or.inl (bd_of_bd_cutMap hψ hF u e)
  intro h
  by_contra hn
  have i : IsInteriorPoint x := by
    by_contra ne
    exact hn ne
  have o : ψ x ∉ F := fun e => hn (hψ.2.2.2.2 e)
  exact (h.resolve_right o) (isInteriorPoint_image hψ hF i o)

end Rates.Features
#print axioms Rates.Features.cuff_cover

end
end SCG.Hardy
