import HardyGM.Codes
import GraphMinor.GM19.CutFragment

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
/-- Even at a boundary point, open neighbourhoods can be shrunk to ones with
    connected nonempty interior relative to the surface. -/
theorem interior_basis (hS : IsSurface S) (x : S) {N : Set S} (hN : N ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ N ∧ IsConnected (W ∩ (bd S)ᶜ) := by
  obtain ⟨U, O, j, k, hU, hO, hx, hj, hk, hm, hk', hl, hr⟩ := (hS.2.2 x).exists_chart
  have hh : N ∈ 𝓝 (k (j x)) := by rwa [hl hx]
  obtain ⟨r, hrp, hrb⟩ := mem_nhdsWithin_iff.mp
    ((hk _ (hm hx)).preimage_mem_nhdsWithin hh)
  obtain ⟨d, hdp, hdb⟩ := Metric.isOpen_iff.mp hO (j x) (hm hx).1
  set a := min d r
  have ha : 0 < a := lt_min hdp hrp
  have hsb : ball (j x) a ⊆ O := (ball_subset_ball (min_le_left d r)).trans hdb
  let B := ball (j x) a ∩ {z : ℂ | 0 < z.re}
  have hB : B ⊆ O ∩ halfPlane := fun z h =>
    ⟨hsb h.1, (show 0 < z.re from h.2).le⟩
  have hcv : Convex ℝ B := (convex_ball _ _).inter
    (convex_halfSpace_gt Complex.reLm.isLinear 0)
  have he : B.Nonempty := by
    refine ⟨j x + ((a / 2 : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos ha)]
      exact half_lt_self ha
    · show 0 < (j x + ((a / 2 : ℝ) : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      exact add_pos_of_nonneg_of_pos (hm hx).2 (half_pos ha)
  refine ⟨U ∩ j ⁻¹' ball (j x) a,
      (hj.isOpen_inter_preimage hU isOpen_ball).mem_nhds ⟨hx, show j x ∈ ball (j x) a from mem_ball_self ha⟩, ?_, ?_⟩
  · intro y hy
    rw [← hl hy.1]
    exact hrb ⟨ball_subset_ball (min_le_right d r) hy.2, hm hy.1⟩
  · have heq : (U ∩ j ⁻¹' ball (j x) a) ∩ (bd S)ᶜ = k '' B := by
      ext y
      constructor
      · rintro ⟨⟨hy, hy'⟩, hb⟩
        have hl' : 0 < (j y).re := lt_of_le_of_ne (hm hy).2 fun h =>
          hb (not_isInteriorPoint_of_chart hU hj hm hl.injOn hy h.symm)
        exact ⟨j y, ⟨hy', hl'⟩, hl hy⟩
      · rintro ⟨z, hz, rfl⟩
        have hu := hk' (hB hz)
        refine ⟨⟨hu, ?_⟩, fun hb =>
          hb (isInteriorPoint_of_chart hU hO hj hk hm hk' hl hr hu ?_)⟩
        · show j (k z) ∈ ball (j x) a
          rw [hr (hB hz)]
          exact hz.1
        · rw [hr (hB hz)]
          exact hz.2
    rw [heq]
    exact (hcv.isConnected he).image k (hk.mono hB)

omit [T2Space S] in
theorem dense_interior (hS : IsSurface S) : Dense (bd S)ᶜ := by
  intro x
  refine mem_closure_iff_nhds.mpr fun N hN => ?_
  obtain ⟨W, -, hW, ⟨y, hy, hi⟩, -⟩ := interior_basis hS x hN
  exact ⟨y, hW hy, hi⟩

end Rates.Features
end
end SCG.Hardy
