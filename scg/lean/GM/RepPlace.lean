import GM.GroupFlaws
import GM.Direct
import GraphMinor.GM19.DiscSide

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
-- Adapted from GraphMinor/GM19/Section10f.lean (wellBehaved_S1 and exists_class_feature).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem simple_parcel (ph : Phase m cap f) (v : Visible b0 Q) (hF : IsFeature χ.Φ K)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (u : ℕ) (a₀ : α)
    (hsimple : ∀ (Shat₁ : Type) [TopologicalSpace Shat₁],
      IsCappedSurface (connectedComponent y) Shat₁ → IsSimplerThan Shat₁ Shat) :
    Good b0 (Slice.parcel (T.pull f) K (fun x : connectedComponent y ↦ ψ x.1) l u (fun _ => True)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab))
    (fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y) _ ?_
  intro X h flip _
  have D := frameData_of_cut χ.isSurface X.P.fits h.inter hlines hY hψ hsheet y
  have hfrag := D.pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  exact ⟨Set.univ,fun _ _ _ => trivial,
    (ph.any (Slice.account m a₀ D hF flip) cap₁ (hsimple Shat₁ cap₁)).paid v⟩

theorem rep_place [Nonempty α] (ph : Phase m cap f) (v : Visible b0 Q) (hd : χ.IsDisjoint)
    (n : ℕ) {Kc : GM19.Drawing S} (hg : IsPartFeature cap χ Kc) :
    Repair b0 hd ((T.pull f).accepted A) n
      (fun D : TangleDatum cap χ => D.rep < n ∧ n ≤ D.ord ∧ D.IsFlawAt Kc) := by
  have hS := χ.isSurface
  let a₀ : α := Classical.arbitrary α
  have : ConnectedSpace S := χ.connected
  have : ConnectedSpace Shat := cap.connected
  obtain ⟨D₀, F₀, hp⟩ := hg
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hp.feature.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet⟩ := exists_cut_of_form hS D₀.P.fits hp.form hp.inter hp.lines hKne
  obtain ⟨B,hB,hmem⟩ := all_parcels (T.pull f) (K := Kc) hY (ψ := ψ) 1
    (fun c ↦ ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface c Shat₁ → IsSimplerThan Shat₁ Shat)
    (fun _ _ ↦ True)
    (fun y l h ↦ simple_parcel ph v hp.feature hp.lines hY hψ hsheet y l 1 a₀ h)
  refine ⟨_,hB.moves,?_⟩
  rintro s D t ⟨hrep,hord,F, Δ, K, α, hFl, hΔ, hbd, hnd, hm, hpart, htwo, hα, hαU, hαV⟩
  obtain ⟨y, hy, hsph⟩ := GraphMinor.GM19.discSide S Shat (cap.ofHomeo α) Kc F.U Δ hS (hpart.form.ofHomeo α hαU) hΔ hbd Y tY t2Y ψ hY hψ
  have hfin : (Kc.V ∩ α ⁻¹' D.P.Γ.V).Finite := Kc.finite_V.subset inter_subset_left
  have hrange : range (fun x : connectedComponent y ↦ ψ x.1) = α ⁻¹' (cap.emb ⁻¹' Δ) := by
    have : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
      ext z
      simp
    rw [this, hy]
    rfl
  obtain ⟨L, hL, X, hX, hXim⟩ := exists_place hS D.P.fits.internally_three_connected hd hFl hΔ hbd hnd hm hpart htwo hα hαU hαV
    hrange (l := hfin.toFinset.toList) (fun v ↦ by simp) hrep hord
  refine ⟨L,hL,X,hmem s y _ X (fun Shat₁ _ cap₁ ↦ ?_) (fun v hv ↦ ?_) hX trivial ?_,α,hXim⟩
  · exact simpler_of_sphere cap hFl.not_sphere (hsph Shat₁ cap₁)
  · exact (hfin.mem_toFinset.1 (Finset.mem_toList.1 hv)).1
  exact t.2.image hα.symm hXim.coloured.symm

#print axioms rep_place

end Paint

end
end SCG.GMT
