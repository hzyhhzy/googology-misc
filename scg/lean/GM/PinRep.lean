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
-- Adapted from GraphMinor/GM19/Section10f.lean (wellBehaved_S1 and exists_class_feature).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

omit [T2Space Shat] in
theorem simple_parcel (ph : Stage cap T A mask N) (v : Visible highCharge P) (hF : IsFeature χ.Φ K)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (u : ℕ) (a₀ : α)
    (hsimple : ∀ (Shat₁ : Type) [TopologicalSpace Shat₁],
      IsCappedSurface (connectedComponent y) Shat₁ → IsSimplerThan Shat₁ Shat) :
    Good highCharge (Slice.parcel T K (fun x : connectedComponent y ↦ ψ x.1) l u (fun X => X.P ∈ A)) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l u X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  refine Slice.good v a₀ hF
    (fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)) D _ ?_
  intro X h flip _
  have hfrag := (D X h).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  let M := {Y : Place χ // IsCutPlace χ K z l u Y ∧ Y.P ∈ A}
  have g := piece_together ph.cls χ.isSurface hF a₀ (D X h) (fun u : M => u.val.P)
    (fun u => u.property.2) (fun u => D u.val u.property.1) (fun u => u.property.1.anchored)
    flip (fun _ => ph.ori)
  exact ⟨_,fun Y k e => Set.mem_range_self (⟨Y,k,e⟩ : M),
    (ph.genus (Slice.palette T a₀ (D X h) hF flip) cap₁ (hsimple Shat₁ cap₁) g
      (Critical.orient ph.ori (D X h)) ph.equip.cut (Critical.protect ph.guard (fun u : M => u.val.P)
        (fun u => u.property.2) (fun u => D u.val u.property.1)
        (fun u => u.property.1.anchored))
      (ph.count.cut (fun u : M => u.val.P)
        (fun u => u.property.2) (fun u => D u.val u.property.1)
        (fun u => u.property.1.anchored)) rfl)⟩

theorem rep_place [Nonempty α] (ph : Stage cap T A mask N) (v : Visible highCharge P) (hd : χ.IsDisjoint)
    (n : ℕ) {Kc : GM19.Drawing S} (hg : IsPartFeature cap χ Kc) :
    Repair highCharge hd (T.accepted A) n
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
  obtain ⟨B,hB,hmem⟩ := all_parcels T (K := Kc) hY (ψ := ψ) 1
    (fun c ↦ ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface c Shat₁ → IsSimplerThan Shat₁ Shat)
    (fun _ X ↦ X.P ∈ A)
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
  refine ⟨L,hL,X,hmem s y _ X (fun Shat₁ _ cap₁ ↦ ?_) (fun v hv ↦ ?_) hX (ph.cls.image_mem _ t.1 _ _ hα.symm hXim.coloured.symm) ?_,α,hXim⟩
  · exact simpler_of_sphere cap hFl.not_sphere (hsph Shat₁ cap₁)
  · exact (hfin.mem_toFinset.1 (Finset.mem_toList.1 hv)).1
  exact t.2.image hα.symm hXim.coloured.symm

-- Adapted from GraphMinor/GM19/Section10f.lean (theorem_10_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

open GraphMinor.GM10

theorem rep_repair [Nonempty α] (ph : Stage cap T A mask N) (v : Visible highCharge P) (hd : χ.IsDisjoint) (n : ℕ) :
    Repair highCharge hd (T.accepted A) n (repFlaw (cap := cap) n) := by
  refine group_flaws (4*n) (IsPartFeature cap χ)
    (fun K D => D.rep < n ∧ n ≤ D.ord ∧ D.IsFlawAt K)
    (fun _ k => rep_place ph v hd n k) ?_
  have hS := χ.isSurface
  have : ConnectedSpace S := χ.connected
  have : ConnectedSpace Shat := cap.connected
  have hT := cap.isClosedSurface
  rintro D ⟨hrep,hord,hlt,hdist⟩
  have h₁ : (D.rep : ℕ∞) < Painting.rep D.rad := lt_of_lt_of_le (by exact_mod_cast hlt) hrep
  have h₂ : D.rep < D.ord := by omega
  have h3 := D.P.fits.internally_three_connected
  obtain ⟨F, hFl⟩ := TangleDatum.exists_repFlaw hS h3 h₁ h₂
  obtain ⟨S₁, S₂, hs, hnd, hm⟩ := hFl.has_non_disc
  obtain ⟨Δ, hΔ, hbd⟩ := exists_disc_of_lt_rep hFl.is_circuit hFl.lt_two_rep
  have hsides : S₁ = closure Δᶜ ∧ S₂ = Δ := by
    rcases isSidesOf_cases hT hΔ hbd hs with ⟨rfl, -⟩ | h
    · exact absurd hΔ hnd
    · exact h
  obtain ⟨rfl, rfl⟩ := hsides
  have hE := hFl.card_le
  have hdd : ((F.E.ncard + 4 : ℕ) : ℕ∞) < Painting.dist D.rad * 4 := by
    calc ((F.E.ncard + 4 : ℕ) : ℕ∞) < ((2 * (n + 2) : ℕ) : ℕ∞) := by
          have : F.E.ncard + 4 < 2 * (n + 2) := by omega
          exact_mod_cast this
      _ = 2 * ((n + 2 : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ 2 * (2 * Painting.dist D.rad) := by gcongr
      _ = Painting.dist D.rad * 4 := by ring
  obtain ⟨K, hK, htwo⟩ := TangleDatum.exists_flaw_part hS h3 hFl hs hnd hm hdd
  have hV : F.V.ncard = F.E.ncard := by
    obtain ⟨-, hFc⟩ := hFl.is_circuit
    exact IsCircuit.ncard_V hFc
  refine ⟨K,hK.feature,?_,⟨D,F,hK⟩,?_⟩
  · have := hK.V_le
    have := hK.E_le
    omega
  rintro H ⟨f,i,t,a⟩
  exact ⟨hlt,hord,F,S₂,K,f,hFl,hΔ,hbd,hnd,hm,hK,htwo,i,t,a⟩

#print axioms rep_repair

end Pins

end Paint

end
end SCG.GMT
