import GM.PinStage

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [T2Space Shat] {hd : χ.IsDisjoint}
  {F : Family P (ColouredPainting χ)} {test : TangleDatum cap χ → Prop}
open Topology GM11


namespace Pins
variable {mask : List (α ⊕ α)} {N : ℕ}
-- Adapted from GraphMinor/GM19/Section10g.lean (wellBehaved_S3).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
omit [T2Space Shat] in
theorem fewer_parcel (ph : Stage cap T A mask N) (v : Visible highCharge P)
    (hF : IsFeature χ.Φ K) (hcl : IsPaintingClass χ A)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (a₀ : α)
    (hhat : ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface (connectedComponent y) Shat₁ → Nonempty (Shat₁ ≃ₜ Shat))
    (hc : numCuffs (connectedComponent y) < numCuffs S) (hO : IsOrientableSurface (connectedComponent y) → IsOrientableSurface S) :
    Good highCharge (Slice.parcel T K (fun x : connectedComponent y ↦ ψ x.1) l n (fun X => X.P ∈ A)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)) D _ ?_
  intro X h flip _
  have hfrag := (D X h).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  let M := {Y : Place χ // IsCutPlace χ K z l n Y ∧ Y.P ∈ A}
  have g := piece_together hcl χ.isSurface hF a₀ (D X h) (fun u : M => u.val.P)
    (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored) flip hO
  exact ⟨_,fun Y k e => Set.mem_range_self (⟨Y,k,e⟩ : M),
    (ph.cuffs (Slice.palette T a₀ (D X h) hF flip) cap₁ (hhat _ cap₁).some hc g
      (Critical.orient ph.ori (D X h)) ph.equip.cut (Critical.protect ph.guard (fun u : M => u.val.P)
      (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored))
      (ph.count.cut (fun u : M => u.val.P)
      (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored)) rfl)⟩

-- Adapted from GraphMinor/GM19/Section10j.lean (exists_class_outer).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open GraphMinor.GM10

theorem dist_place [Nonempty α] (ph : Stage cap T A mask N) (v : Visible highCharge P) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (n : ℕ) {Kc : GM19.Drawing S}
    (hg : ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)), IsOuterData D n 𝓓 Kc) :
    Repair highCharge hd (T.accepted A) (n+1) (near cap n Kc) := by
  have hS := χ.isSurface
  let a₀ : α := Classical.arbitrary α
  have : ConnectedSpace S := χ.connected
  obtain ⟨D₀, 𝓓₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨𝓞, 𝓛, h𝓞, h𝓛, hO, hL, hU⟩ := hp.pieces
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, -⟩ := exists_pullData_of_shape hS D₀.P.fits hp.inter hp.lines hKne h𝓞 h𝓛 hO hL hU
  obtain ⟨B, hB, hmem⟩ := all_parcels T (K := Kc) hY (ψ := ψ) 2
    (fun c ↦ (∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface c Shat₁ → Nonempty (Shat₁ ≃ₜ Shat)) ∧
      numCuffs c < numCuffs S ∧ (IsOrientableSurface c → IsOrientableSurface S)) (fun _ X ↦ X.P ∈ A)
    (fun y l h ↦ fewer_parcel ph v hp.feature hcl hp.lines hY hψ hsheet y l 2 a₀ h.1 h.2.1 h.2.2)
  refine ⟨_, hB.moves, ?_⟩
  rintro s D ⟨hmem𝒮,d⟩ ⟨hord,𝓓,K,hK,α,hα,hαU,hαV⟩
  obtain ⟨y, hy, hhat, hc, hO'⟩ := GraphMinor.GM19.outerSide S Shat (cap.ofHomeo α) Kc 𝓓 hS (hK.shape.ofHomeo α hαU) Y tY t2Y ψ hY hψ
  have hfin : (Kc.V ∩ α ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  let Q : ColouredPainting χ := D.P.image α.symm hα.symm
  have hQ : IsColouredImage α.symm D.P Q := ColouredPainting.isImage_image _ _ _
  have I : IsColouredImage α Q D.P := hQ.symm
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = α ⁻¹' ⋂ p ∈ discPairs cap 𝓓, Prod.snd p := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy, iInter_discPairs]
    ext x
    simp [IsCappedSurface.ofHomeo]
  have hinter : Q.Γ.U ∩ Kc.U ⊆ Q.Γ.V ∩ Kc.V := by
    rintro x ⟨hx₁, hx₂⟩
    rw [hQ.U] at hx₁
    obtain ⟨y', hy', rfl⟩ := hx₁
    have hyK : y' ∈ K.U := by
      rw [← hαU]
      exact ⟨_, hx₂, α.apply_symm_apply y'⟩
    obtain ⟨h₁, h₂⟩ := hK.inter ⟨hy', hyK⟩
    refine ⟨?_, ?_⟩
    · rw [hQ.V]
      exact mem_image_of_mem _ h₁
    · rw [← hαV] at h₂
      obtain ⟨z, hz, rfl⟩ := h₂
      rwa [α.symm_apply_apply]
  have hl : ∀ v, v ∈ hfin.toFinset.toList ↔ v ∈ Kc.V ∩ Q.Γ.V := fun v ↦ by
    rw [Finset.mem_toList, hfin.mem_toFinset, hQ.V]
    refine ⟨fun h ↦ ⟨h.1, _, h.2, α.symm_apply_apply v⟩, ?_⟩
    rintro ⟨h₁, u, hu, rfl⟩
    exact ⟨h₁, by simpa using hu⟩
  have hr : ∀ v, v ∈ Kc.U → v ∈ range (fun x : connectedComponent y ↦ ψ x.1) := fun v hv ↦ by
    rw [hrange]
    have hvK : α v ∈ K.U := hαU ▸ mem_image_of_mem _ hv
    rw [mem_preimage, iInter_discPairs]
    exact mem_iInter₂.2 fun Δ hΔ ↦ hK.outer _ hvK Δ hΔ
  have hπ : ∀ p ∈ discPairs cap 𝓓, ∀ v ∈ D.P.Γ.V, v ∈ p.1 → v ∈ p.2 → α.symm v ∈ Kc.U := by
    rintro _ ⟨Δ, hΔ, rfl⟩ v hv h₁ h₂
    have := hK.roots Δ hΔ v hv h₁ h₂
    rw [← hαU] at this
    obtain ⟨z, hz, rfl⟩ := this
    rwa [α.symm_apply_apply]
  have hm : (discPairs cap 𝓓).ncard ≤ 2 := le_trans (ncard_image_le hK.finite) hK.card
  have hanc : IsAnchored Q.Γ Kc := hK.anchored.image hαU I.V
  obtain ⟨X, hXP, hX, hXim⟩ := hK.family.exists_place (K := Kc) hd hα I hrange hinter hanc hl hr hπ hm
  have hX𝒮 : X.P ∈ A := hXP ▸ hcl.image_mem _ hmem𝒮 _ _ hα.symm hQ
  refine ⟨hK.family.location, hK.family.isolates hS (by omega) hord, X, hmem s y _ X ⟨hhat, hc, ?_⟩ ?_ hX hX𝒮 (d.image hα.symm hXim.coloured.symm), α, hXim⟩
  · exact hO'
  · exact fun v hv ↦ ((hl v).1 hv).1


theorem dist_repair [Nonempty α] (ph : Stage cap T A mask N) (v : Visible highCharge P) (hd : χ.IsDisjoint)
    (hcl : IsPaintingClass χ A) (a : ℕ) :
    Repair highCharge hd (T.accepted A) (a+1+1) (distanceFlaw (cap := cap) a) := by
  let n := a+1
  refine group_flaws (8*n)
    (fun K => ∃ (D : TangleDatum cap χ) (𝓓 : Set (Set Shat)), IsOuterData D n 𝓓 K)
    (near cap n) (fun _ h => dist_place ph v hd hcl n h) ?_
  intro D hfl
  obtain ⟨𝓓, K, hK⟩ := GM19.distanceFlaw D (show 1 ≤ n by omega) hfl
  have h₁ := hfl.1
  have h₂ : D.rep ≤ D.ord := (tangleRep_spec D.rad D.ord D.𝒯).1
  exact ⟨K,hK.feature,hK.size,⟨D,𝓓,hK⟩,fun _ i => ⟨by omega,𝓓,K,hK,i⟩⟩

#print axioms dist_repair

end Pins

end Paint

end
end SCG.GMT
