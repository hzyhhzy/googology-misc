import HardyGM.Arbitrary
import GraphMinor.GM19.FragmentRegion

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


theorem region_count (hS : IsSurface S) (hY : IsSurface Y)
    (cont : Continuous ψ) (onto : Surjective ψ)
    (hi : ψ ⁻¹' K.U ⊆ bd Y) (hb : ψ '' bd Y ⊆ bd S ∪ K.U)
    [Finite (ConnectedComponents Y)] :
    K.R.ncard ≤ Nat.card (ConnectedComponents Y) := by
  have : LocallyConnectedSpace S := hS.locallyConnected
  have : LocallyConnectedSpace Y := hY.locallyConnected
  have hr : ∀ R : ↥K.R, ∃ y, y ∉ bd Y ∧
      R.val = connectedComponentIn (univ \ K.U) (ψ y) := by
    rintro ⟨R,x,hx,rfl⟩
    have ho : IsOpen (univ \ K.U) := isOpen_univ.sdiff K.isClosed_U
    obtain ⟨a,hb',ha⟩ := (dense_interior' hS).exists_mem_open
      (ho.connectedComponentIn (x := x)) ⟨x,mem_connectedComponentIn hx⟩
    obtain ⟨y,rfl⟩ := onto a
    refine ⟨y,fun hy => ?_,connectedComponentIn_eq ha⟩
    exact (hb ⟨y,hy,rfl⟩).elim hb' (connectedComponentIn_subset _ _ ha).2
  choose y hy hr' using hr
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun R => ConnectedComponents.mk (y R)) ?_
  intro R T eq
  let W := connectedComponent (y R)
  have ho : IsOpen W := isOpen_connectedComponent
  have hs := isSurface_sub hY (W := W) ⟨isClosed_connectedComponent,ho⟩
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hm : y T ∈ W := by
    unfold W
    rw [ConnectedComponents.coe_eq_coe.mp eq]
    exact mem_connectedComponent
  let f : W → S := fun z => ψ z.val
  have hc : IsPreconnected (f '' (bd W)ᶜ) :=
    (GM19.isPreconnected_compl_bd hs).image f (cont.comp continuous_subtype_val).continuousOn
  have hdis : f '' (bd W)ᶜ ⊆ univ \ K.U := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_univ _,fun h => hz ((mem_bd_sub ho).2 (hi h))⟩
  have h₀ : ψ (y R) ∈ f '' (bd W)ᶜ :=
    ⟨⟨_,mem_connectedComponent⟩,fun h => hy R ((mem_bd_sub ho).1 h),rfl⟩
  have h₁ : ψ (y T) ∈ f '' (bd W)ᶜ :=
    ⟨⟨_,hm⟩,fun h => hy T ((mem_bd_sub ho).1 h),rfl⟩
  apply Subtype.ext
  rw [hr',hr']
  exact connectedComponentIn_eq (hc.subset_connectedComponentIn h₀ hdis h₁)

/-- A region occupies at least one component of the open cut.
    Bounding its number requires no genus term. -/
theorem feature_regions (hS : IsSurface S) [ConnectedSpace S] (h : IsFeature Φ K) :
    K.R.ncard ≤ copyCap (cuffs S).ncard Φ.V.ncard K.V.ncard K.E.ncard := by
  obtain ⟨m,b,inner,hm,D⟩ := counted_feature hS Φ K h
  cases isEmpty_or_nonempty (Fin m) with
  | inl hempty =>
    have hk : K.U = ∅ := by rw [D.eqU]; simp
    refine (region_count (K := K) hS hS continuous_id surjective_id
      (by simp [hk]) (by simp)).trans ?_
    exact (Nat.card_le_card_of_injective (fun _ : ConnectedComponents S => ())
      (fun _ _ _ => Subsingleton.elim _ _)).trans (by simp [copyCap])
  | inr hn =>
    obtain ⟨V,E,H,hd,hV,hE⟩ := D.cuts
    obtain ⟨a,d,c,⟨e⟩⟩ := classification S hS inferInstance
    obtain ⟨κ,-,Z,tZ,t2Z,φ,ξ,η,hZ,h,-,-,hs⟩ :=
      bounded_codes e hS inner b D.family V E H hd hV hE
    obtain ⟨hi,hb⟩ := cut_boundary D h
    let g : ArcIx inner → ConnectedComponents Z :=
      fun i => ConnectedComponents.mk (liftArc ξ η i 0)
    have hg : Surjective g := by
      intro t
      obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe t
      obtain ⟨i,hi⟩ := hs z
      exact ⟨i,(ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hi)).symm⟩
    have : Finite (ConnectedComponents Z) := Finite.of_surjective g hg
    refine (region_count hS hZ h.cont h.surj hi hb).trans
      ((Nat.card_le_card_of_surjective g hg).trans ((arc_count inner).trans ?_))
    unfold copyCap
    omega

#print axioms feature_regions
end Rates.Features
end
end SCG.Hardy
