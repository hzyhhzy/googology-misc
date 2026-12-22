import HardyGM.Coned
import GraphMinor.GM19.Section6Tri
import GraphMinor.Surface.CapCoh

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

open GraphMinor.GM19 GraphMinor.GM19.IsGraphD

-- Adapted from GraphMinor/GM19/Section6Tri.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Quantitative version of exists_triang_drawing.
theorem small_triangulation {S : Type} [TopologicalSpace S] [T2Space S]
    (hT : IsClosedSurface S) [ConnectedSpace S] {a b : ℕ} (e : S ≃ₜ SurfaceModel a b 0) :
    ∃ H : GM19.Drawing S, H.V.ncard ≤ 56*(2*a+b)+58 ∧ H.E.ncard ≤ 171*(2*a+b)+168 ∧
      LoopFree H ∧ (∀ e ∈ H.E, ∀ f ∈ H.E, tilde e = tilde f → e = f) ∧
      3 ≤ H.V.ncard ∧ 3 ≤ H.E.ncard ∧ (∀ v ∈ H.V, ConnIn H (H.V \ {v})) ∧
      (H.E.ncard : ℤ) = 3 * H.V.ncard - 6 + 3 * ((2*a+b : ℕ) : ℤ) := by
  obtain ⟨V,E,𝓕,h,small⟩ := (small_dissection e).triang
  have hg : IsGraph V E := h.dis.graph
  have hE : (hg.toDrawing).E = (fun e => e \ V) '' E := arcComponents_eq hg
  have ht : ∀ e ∈ E, tilde (e \ V) = e ∩ V := fun e he => by
    show closure (e \ V) \ (e \ V) = e ∩ V
    rw [closure_diff hg he]
    ext x
    simp only [mem_sdiff, mem_inter_iff, not_and, not_not]
    exact ⟨fun h' => ⟨h'.1, h'.2 h'.1⟩, fun h' => ⟨h'.1, fun _ => h'.2⟩⟩
  have hinj : InjOn (fun e => e \ V) E := fun e he f hf hef => by
    have h1 : closure (e \ V) = closure (f \ V) := congrArg closure hef
    rwa [closure_diff hg he, closure_diff hg hf] at h1
  have hEn : (hg.toDrawing).E.ncard = E.ncard := by
    rw [hE, hinj.ncard_image]
  have := h.dis.graph.fin.fintype
  have := h.dis.graph.fine.fintype
  have := h.dis.fin.fintype
  obtain ⟨κ, h1, h2⟩ := h.euler_ncard hT
  have h3 := (h.cx hT).three_faces
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h3
  obtain ⟨Φ, hΦ⟩ := h.nonempty_faces
  have hFpos : 0 < 𝓕.ncard := (ncard_pos h.dis.fin).mpr ⟨Φ, hΦ⟩
  have hV3 : 3 ≤ V.ncard := by
    have h4 := h.three Φ hΦ
    have h5 := ncard_le_ncard (inter_subset_right : Φ ∩ V ⊆ V) h.dis.graph.fin
    omega
  have eq : κ = 2*a+b := by
    have u : (2:ℕ)^κ = 2^(2*a+b) := h1.symm.trans (card_kCl_of_model e)
    exact Nat.pow_right_injective (by omega : 2 ≤ 2) u
  subst κ
  have p : V.ncard ≤ 56*(2*a+b)+58 := by omega
  have y : (hg.toDrawing).E.ncard ≤ 171*(2*a+b)+168 := by rw [hEn]; omega
  refine ⟨hg.toDrawing, p, y, ?_, ?_, hV3, ?_, ?_, ?_⟩
  · intro c hc
    rw [hE] at hc
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨u, v, huv, hl, hi⟩ := hg.edge e he
    exact ⟨u, v, huv, by rw [ht e he, hi], by rwa [closure_diff hg he]⟩
  · intro c hc d hd hcd
    rw [hE] at hc hd
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨f, hf, rfl⟩ := hd
    rw [ht e he, ht f hf] at hcd
    rw [h.simple e he f hf hcd]
  · rw [hEn]
    omega
  · intro v hv Y hY hYne hYc
    have hv' : v ∈ V := hv
    have hsub := h.conn_minus hT hv' (S := Y) (fun e he a ha b hb haw hbw haY => by
      by_cases hab : a = b
      · exact hab ▸ haY
      · refine hYc a haY b ⟨hb.2, hbw⟩ ⟨hab, ha.2, hb.2, e \ V, hE ▸ mem_image_of_mem _ he, ?_, ?_⟩
        · rw [ht e he]
          exact ha
        · rw [ht e he]
          exact hb) (by
      obtain ⟨y, hy⟩ := hYne
      exact ⟨y, hy, hY hy⟩)
    exact Subset.antisymm hY hsub
  · rw [hEn]
    show (E.ncard : ℤ) = 3 * V.ncard - 6 + 3 * (2*a+b)
    omega

#print axioms small_triangulation

end Rates.Polygon
end
end SCG.Hardy
