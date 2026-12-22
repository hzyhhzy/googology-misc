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
omit [T2Space Z] in
theorem doubled_bd (u : F = ⋃ i ∈ {i | inner i}, range (b i))
    (v : IsLineFamily b inner) (h : AbstractCut b inner φ ξ η) :
    φ ⁻¹' F ⊆ bd Z ∧ φ '' bd Z ⊆ bd S ∪ F := by
  constructor
  · intro z hz
    change φ z ∈ F at hz
    rw [u] at hz
    obtain ⟨i, -, t, ht⟩ := mem_iUnion₂.mp hz
    have he : φ z = φ (ξ i t) := by rw [h.hξ i _ t.2, extI_coe, ht]
    rcases fib_bd h he with e | e
    · exact e ▸ h.bdξ i _ t.2
    · exact e.1
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,t,ht,he⟩ := h.cover z hz
    have hz' : φ z = extI (b i) t := he.elim
      (fun e => e.symm ▸ h.hξ i t ht) (fun e => e.symm ▸ h.hη i t ht)
    rw [hz']
    by_cases h' : inner i
    · right
      rw [u, extI_of_mem _ ht]
      exact mem_biUnion (show i ∈ {j | inner j} from h') (mem_range_self _)
    · exact .inl (v.onBd i h' _ ht)

omit [T2Space Z] in
theorem both_sides (u : F = ⋃ i ∈ {i | inner i}, range (b i))
    (v : IsLineFamily b inner) (h : AbstractCut b inner φ ξ η) (z : Z) :
    z ∈ bd Z ↔ φ z ∈ bd S ∪ F := by
  obtain ⟨s,t⟩ := doubled_bd u v h
  refine ⟨fun hz => t (mem_image_of_mem _ hz),?_⟩
  rintro (l|l)
  · obtain ⟨i,r,hr⟩ := v.cover _ l
    have he : φ z = φ (ξ i r) := by rw [h.hξ i _ r.2,extI_coe,hr]
    rcases fib_bd h he with e|e
    · exact e ▸ h.bdξ i _ r.2
    exact e.1
  exact s l

end Rates.Features
#print axioms Rates.Features.both_sides

end
end SCG.Hardy
