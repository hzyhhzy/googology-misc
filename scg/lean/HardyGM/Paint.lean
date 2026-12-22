import HardyGM.Boundary
import GM.PaintResidual
import GM.Orientation
import GraphMinor.GM19.CapModel

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.GM19 GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM10
open GraphMinor.GM14 GraphMinor.Hypergraph Set Topology SCG.GMT.Paint
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    {β : Type} {χ : ColourScheme S β} {V : BoundFn} {a₀ b₀ c₀ : ℕ}

abbrev discCount (x : ColouredPainting χ) := Nat.card (TangleDatum.DiscIndex S x)

theorem disc_count_le (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (x : ColouredPainting χ) :
    discCount x ≤ c₀ + x.Γ.E.ncard := by
  have : Finite (cuffs S) := (cuff_statement S χ.isSurface).2.1
  have t : {s ∈ x.Γ.E | Painting.IsInternal s}.Finite := x.Γ.finite_edges.sep _
  have : Finite {s : Set S // s ∈ x.Γ.E ∧ Painting.IsInternal s} := t.to_subtype
  have eq : discCount x = (cuffs S).ncard + {s ∈ x.Γ.E | Painting.IsInternal s}.ncard := by
    unfold discCount TangleDatum.DiscIndex
    rw [Nat.card_sum,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    rfl
  rw [eq,GraphMinor.GM17.ncard_cuffs_of_homeo e]
  exact Nat.add_le_add_left (ncard_le_ncard (sep_subset _ _) x.Γ.finite_edges) _

-- Adapted from GraphMinor/GM19/Section15q.lean (theorem_15_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- The threshold is retained and expressed in the parameters of the surface
-- and the first painting. The output uses the local residual predicates.
theorem threshold152 (hv : ∀ a b c k, GM07.vModel a b c k ≤ V a b c k)
    (cap : IsCappedSurface S Shat) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    (P₀ : ColouredPainting χ) :
    let n := paintingDepth V a₀ b₀ (discCount P₀) P₀.Γ.E.ncard
    8 ≤ n ∧ Even n ∧ ∃ ω : Set S → List β,
      (∀ s ∈ χ.Φ.longSides, IsBorderLabels P₀ s (ω s)) ∧ ∀ D : TangleDatum cap χ,
      Together {P₀,D.P} → ¬infl P₀ D.P → missed cap P₀ n ω D := by
  have hS := χ.isSurface
  have hT := cap.isClosedSurface
  have hconn : ConnectedSpace Shat := cap.connected
  have hfinI := TangleDatum.finite_discIndex hS P₀
  let eI := Finite.equivFin (TangleDatum.DiscIndex S P₀)
  have hcap := capModel a₀ b₀ c₀ Shat (cap.ofHomeo e.symm)
  set z := 3 * P₀.Γ.E.ncard with hz
  let θ := GM12.theorem_3_2_bound V a₀ b₀ (discCount P₀) z
  have hθ : 1 ≤ θ := GM12.one_le_theorem_3_2_bound ..
  have hmain := explicitDiscs hv hT hcap (discCount P₀) z
  let m := θ+z
  let n := 2*(2*m+16*θ+20)
  change 8 ≤ n ∧ Even n ∧ ∃ ω : Set S → List β,
      (∀ s ∈ χ.Φ.longSides, IsBorderLabels P₀ s (ω s)) ∧ ∀ D : TangleDatum cap χ,
      Together {P₀,D.P} → ¬infl P₀ D.P → missed cap P₀ n ω D
  have hlab : ∀ side, ∃ ω, side ∈ χ.Φ.longSides → IsBorderLabels P₀ side ω := fun side => by
    by_cases h : side ∈ χ.Φ.longSides
    · obtain ⟨ω, hω⟩ := exists_isBorderLabels hS P₀ h
      exact ⟨ω, fun _ => hω⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose ω hω using hlab
  refine ⟨by omega, ⟨2 * m + 16 * θ + 20, by omega⟩, ω, hω, fun D horient hno hrep => ?_⟩
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hall
  have hfar : ∀ r₁ ∈ D.rad.poles, ∀ r₂ ∈ D.rad.poles, r₁ ≠ r₂ → n < D.vDist r₁ r₂ := fun r₁ hr₁ r₂ hr₂ hne => by
    by_contra hle
    exact h₁ ⟨r₁, hr₁, r₂, hr₂, hne, not_lt.mp hle⟩
  have hfree : ∀ C, ¬ D.IsFreeCircuit n C := fun C hC => h₂ ⟨C, hC⟩
  have hnr : n < D.rep := by omega
  have hrep4 : 4 ≤ D.rep := by omega
  have hmr : m ≤ D.rep := by omega
  have hro : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  have h3m : 3 * m < 2 * D.ord + 3 := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨b, hb⟩ := TangleDatum.exists_edgeMap ⟨2 * m + 16 * θ + 20, by omega⟩ hrep4 hω (fun side hs hc => h₃ ⟨side, hs, hc⟩) (fun f hf hi hc => h₄ ⟨f, hf, hi, hc⟩)
  have hM : D.IsMatchSetting P₀ n b := ⟨hb, by omega, hnr, hfree, hfar⟩
  have h3 := D.P.fits.internally_three_connected
  obtain ⟨H, G₃, hd⟩ := D.exists_skData (h3.hatRegions_isOpenDisc hS cap)
  have hresp := D.isRespectful_skTangle hd hm1 hmr h3m
  obtain ⟨ins, hins⟩ := GM11.exists_derivedSlope hT hresp hd.pre.2
  have hσ : ∀ Θ, ∃ s, Θ ∈ cuffs S → s ∈ χ.Φ.shortSides ∧ s ⊆ Θ := fun Θ => by
    by_cases h : Θ ∈ cuffs S
    · obtain ⟨s, h₁, h₂⟩ := TangleDatum.exists_short_on_cuff (χ := χ) hS h
      exact ⟨s, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose σ hσ using hσ
  obtain ⟨Δ, hA, hdisj, hsub, hsub₃⟩ := hM.exists_discFamily hS hd.sk (σ := σ) hσ
  have hUbd : ∀ i, H.V ∩ subBd (Δ i) = TangleDatum.discEnds cap b P₀ i := fun i => (hA i).vertex_inter_subBd
  let Δ' : Fin (Nat.card (TangleDatum.DiscIndex S P₀)) → Set Shat := fun i => Δ (eI.symm i)
  have hVf : Finite P₀.Γ.V := P₀.Γ.finite_V
  let eV := Finite.equivFin P₀.Γ.V
  let Zs : Fin (Nat.card P₀.Γ.V) → Set Shat := fun j => TangleDatum.endClass cap P₀ D.P b (eV.symm j).1
  have hU₁ : (⋃ i, H.V ∩ subBd (Δ' i)) = TangleDatum.allEnds cap P₀ D.P b := by
    rw [← hM.iUnion_discEnds hS, ← iUnion_congr hUbd]
    exact eI.symm.surjective.iUnion_comp fun i => H.V ∩ subBd (Δ i)
  have hU₂ : (⋃ j, Zs j) = TangleDatum.allEnds cap P₀ D.P b := by
    rw [← hM.iUnion_endClass, biUnion_eq_iUnion]
    exact eV.symm.surjective.iUnion_comp fun v : P₀.Γ.V => TangleDatum.endClass cap P₀ D.P b v.1
  have hUΔ : (⋃ i, Δ' i) = ⋃ i, Δ i := eI.symm.surjective.iUnion_comp Δ
  have hallF : (TangleDatum.allEnds cap P₀ D.P b).Finite :=
    (P₀.Γ.finite_edges.biUnion fun e he => D.P.Γ.finite_V.subset (D.P.Γ.tilde_subset_V (hM.edge.mem e he))).image _
  obtain ⟨Dv, hD₁, hD₂, hD₃⟩ := theorem152Feasibility S Shat β cap χ P₀ D n b horient hM Δ (fun i => (hA i).disc) (fun i => (hA i).sub_bd) hdisj hsub hsub₃
  have hfe : GM12.IsTopologicallyFeasible Δ' Zs := ⟨fun j => Dv (eV.symm j).1, fun j => hD₁ _ (eV.symm j).2, fun i j hij => hD₂ _ (eV.symm i).2 _ (eV.symm j).2 (fun h => hij (eV.symm.injective (Subtype.ext h))), fun j => by
    rw [hUΔ]
    exact hD₃ _ (eV.symm j).2⟩
  have hhalf : n / 2 = 2 * m + 16 * θ + 20 := by omega
  obtain ⟨H', hs', hc', hd', hV'⟩ := hmain Δ' H m (D.skTangle H m) (GM14.tangleMetric H G₃ ins m) (Nat.card P₀.Γ.V) Zs
    (fun i => ⟨(hA _).disc, by rw [hUbd]; exact (hA _).inter⟩)
    (fun i j hij => hdisj _ _ fun h => hij (eI.symm.injective h))
    (by rw [hU₁]; exact hM.ncard_allEnds_le)
    (hU₂.trans hU₁.symm)
    (fun j₁ j₂ h => hM.disjoint_endClass hS fun h' => h (eV.symm.injective (Subtype.ext h')))
    hfe (by omega)
    ⟨⟨hd.pre.1, D.isTangle_skTangle hd.sk hm1 h3m, hresp⟩, G₃, ins, ⟨hd.pre.1, hd.pre.2, hd.max⟩, hins, fun _ _ _ _ => rfl⟩
    (fun i j hij ri hri hmi rj hrj hmj => by
      have hl := hM.lt_dist_discAnchor hS hσ (eI.symm i) (eI.symm j) (fun h => hij (eI.symm.injective h))
      exact hd.le_skMetric hrep4 hmr hm1 h3m hins (by omega) (hA _) (hA _) (by omega) hri hmi hrj hmj)
    (fun i => by
      rw [hUbd]
      have hsubA : TangleDatum.discEnds cap b P₀ (eI.symm i) ⊆ TangleDatum.allEnds cap P₀ D.P b := by
        rw [← hM.iUnion_discEnds hS]
        exact subset_iUnion _ _
      have hle := ncard_le_ncard hsubA hallF
      have := hM.ncard_allEnds_le
      exact hM.isFreeSet_discEnds hd hmr hm1 h3m hins (by omega) _ (hA _) (by omega))
  let Hv : S → GM19.Drawing Shat := fun v => if hv : v ∈ P₀.Γ.V then H' (eV ⟨v, hv⟩) else H
  have hHv : ∀ v (hv : v ∈ P₀.Γ.V), Hv v = H' (eV ⟨v, hv⟩) := fun v hv => dite_eq_left hv
  have hZ : ∀ v (hv : v ∈ P₀.Γ.V), TangleDatum.endClass cap P₀ D.P b v ⊆ (Hv v).V := fun v hv x hx => by
    rw [hHv v hv]
    have h := hV' (eV ⟨v, hv⟩)
    have hzs : Zs (eV ⟨v, hv⟩) = TangleDatum.endClass cap P₀ D.P b v := by
      change TangleDatum.endClass cap P₀ D.P b (eV.symm (eV ⟨v, hv⟩)).1 = _
      rw [Equiv.symm_apply_apply]
    rw [hzs] at h
    exact (h ▸ hx : x ∈ (H' (eV ⟨v, hv⟩)).V ∩ _).1
  refine hno ⟨_, _, isColouredInflation_of_subdrawings hS hd.sk hb Hv (fun v hv => ?_) (fun v hv => ?_) (fun v hv v' hv' hne => ?_) (fun v hv => ?_) (fun e he i hi hi' => ?_)⟩
  · rw [hHv v hv]
    exact hs' _
  · rw [hHv v hv]
    exact hc' _
  · rw [hHv v hv, hHv v' hv']
    exact hd' _ _ fun h => hne (congrArg Subtype.val (eV.injective h))
  · exact (hM.endClass_nonempty hS hv).mono (hZ v hv)
  · exact hZ _ (hM.getElem_mem_V he hi) (hM.endClass_of_getElem he hi hi')

#print axioms threshold152
#print axioms disc_count_le
end Rates

end
end SCG.Hardy
