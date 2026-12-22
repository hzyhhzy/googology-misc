import HardyGM.Unique

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

/-- A surface cut along the feature and *all* cuffs maps onto any admissible cut
    of the same feature. Neither the choice of cut nor its sheet structure enters
    into the size estimate. -/
theorem factor (hZ : IsSurface Z) (hY : IsSurface Y) (hφ : Continuous φ) (hf : Surjective φ)
    (hi : φ ⁻¹' F ⊆ bd Z) (hb : φ '' bd Z ⊆ bd S ∪ F)
    (hψ : IsCutMap ψ F) (hF : IsClosed F) :
    ∃ T : Z → Y, Continuous T ∧ Surjective T ∧ ψ ∘ T = φ := by
  let : CompactSpace Z := hZ.1
  let : CompactSpace Y := hY.1
  have hcl : IsClosed (extension φ ψ) := isClosed_closure
  have hp : ∀ z, ∃ y, (z,y) ∈ extension φ ψ := by
    have hs : (bd Z)ᶜ ⊆ Prod.fst '' extension φ ψ := by
      intro z hz
      obtain ⟨y,hy⟩ := hψ.2.1 (φ z)
      exact ⟨(z,y), subset_closure ⟨hz,hy.symm⟩, rfl⟩
    intro z
    obtain ⟨⟨w,y⟩,hw,e⟩ := closure_minimal hs
      (continuous_fst.isClosedMap _ hcl) (dense_interior hZ z)
    change w = z at e
    exact ⟨y,e ▸ hw⟩
  choose T hT using hp
  have ct : Continuous T := by
    refine continuous_iff_isClosed.mpr fun A hA => ?_
    have heq : T ⁻¹' A = Prod.fst '' (extension φ ψ ∩ Prod.snd ⁻¹' A) := by
      ext z
      constructor
      · exact fun hz => ⟨(z,T z),⟨hT z,hz⟩,rfl⟩
      · rintro ⟨⟨w,y⟩, ⟨hr,hy⟩, he⟩
        change w = z at he
        change T z ∈ A
        rw [← he, extension_unique hZ hφ hi hψ hF (hT w) hr]
        exact hy
    rw [heq]
    exact continuous_fst.isClosedMap _ (hcl.inter (hA.preimage continuous_snd))
  have he : ψ ∘ T = φ := funext fun z => (extension_eq hφ hψ.1 (hT z)).symm
  refine ⟨T, ct, ?_, he⟩
  have hs : (bd Y)ᶜ ⊆ range T := by
    intro y hy
    obtain ⟨z,hz⟩ := hf (ψ y)
    have hn : ψ y ∉ F := fun h => hy (hψ.2.2.2.2 h)
    have hu : IsInteriorPoint (ψ y) := isInteriorPoint_image hψ hF (not_not.mp hy) hn
    have hz' : z ∈ (bd Z)ᶜ := fun h =>
      (hb ⟨z,h,hz⟩).elim (fun h' => h' hu) hn
    exact ⟨z, extension_unique hZ hφ hi hψ hF (hT z)
      (subset_closure ⟨hz',hz⟩)⟩
  exact fun y => closure_minimal hs (isCompact_range ct).isClosed (dense_interior hY y)

end Rates.Features
end
end SCG.Hardy
