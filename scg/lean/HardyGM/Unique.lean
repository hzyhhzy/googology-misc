import HardyGM.Local

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

/-- The common graph over the interiors, completed by all its boundary limits. -/
def extension (φ : Z → S) (ψ : Y → S) : Set (Z × Y) :=
  closure {p | p.1 ∈ (bd Z)ᶜ ∧ φ p.1 = ψ p.2}

omit [T2Space Y] [T2Space Z] in
theorem extension_eq (hφ : Continuous φ) (hψ : Continuous ψ) {z : Z} {y : Y}
    (h : (z,y) ∈ extension φ ψ) : φ z = ψ y :=
  show (z,y) ∈ {p : Z × Y | φ p.1 = ψ p.2} from
    closure_minimal (s := {p : Z × Y | p.1 ∈ (bd Z)ᶜ ∧ φ p.1 = ψ p.2}) (fun _ hp => hp.2)
      (isClosed_eq (hφ.comp continuous_fst) (hψ.comp continuous_snd)) h

omit [T2Space Z] in
theorem extension_unique (hZ : IsSurface Z) [CompactSpace Y] (hφ : Continuous φ)
    (hi : φ ⁻¹' F ⊆ bd Z) (hψ : IsCutMap ψ F) (hF : IsClosed F)
    {z : Z} {y y' : Y} (hy : (z,y) ∈ extension φ ψ) (hy' : (z,y') ∈ extension φ ψ) :
    y = y' := by
  by_contra hn
  let T := (ψ ⁻¹' {φ z}) \ {y}
  have ht : IsClosed T := ((hψ.2.2.2.1 _).subset sdiff_subset).isClosed
  obtain ⟨U,V,hu,hv,h1,h2,hd⟩ := normal_separation (isClosed_singleton (x := y))
    ht (disjoint_singleton_left.mpr fun h => h.2 rfl)
  have hu' : y ∈ U := h1 rfl
  have hv' : y' ∈ V := h2 ⟨(extension_eq hφ hψ.1 hy').symm, Ne.symm hn⟩
  let N := (ψ '' (U ∪ V)ᶜ)ᶜ
  have hN : IsOpen N := (hψ.1.isClosedMap _ (hu.union hv).isClosed_compl).isOpen_compl
  have hx : φ z ∈ N := by
    rintro ⟨w,hw,he⟩
    by_cases h : w = y
    · exact hw (.inl (h ▸ hu'))
    · exact hw (.inr (h2 ⟨he,h⟩))
  obtain ⟨W, hw, hs, hc⟩ := interior_basis hZ z ((hN.preimage hφ).mem_nhds hx)
  let A := φ '' (W ∩ (bd Z)ᶜ)
  have ha : A ⊆ Fᶜ := by
    rintro _ ⟨w, hw', rfl⟩ hf
    exact hw'.2 (hi hf)
  have pc : IsPreconnected (ψ ⁻¹' A) :=
    isPreconnected_preimage_of_isCutMap hψ hF ha (hc.2.image φ hφ.continuousOn)
  have hs' : ψ ⁻¹' A ⊆ U ∪ V := by
    rintro w ⟨a,ha',he⟩
    by_contra hh
    exact hs ha'.1 ⟨w,hh,he.symm⟩
  obtain ⟨p, hp, hr⟩ := mem_closure_iff_nhds.mp hy _ (prod_mem_nhds hw (hu.mem_nhds hu'))
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.mp hy' _ (prod_mem_nhds hw (hv.mem_nhds hv'))
  obtain ⟨_, -, hm, hm'⟩ := pc U V hu hv hs'
    ⟨p.2, ⟨p.1, ⟨hp.1,hr.1⟩, hr.2⟩, hp.2⟩
    ⟨q.2, ⟨q.1, ⟨hq.1,hq'.1⟩, hq'.2⟩, hq.2⟩
  exact disjoint_left.mp hd hm hm'

end Rates.Features
end
end SCG.Hardy
