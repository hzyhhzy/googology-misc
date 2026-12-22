import GM.GroupFlaws
import GraphMinor.GM19.Section10g
import GraphMinor.GM19.FragmentOrient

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
-- Adapted from GraphMinor/GM19/Section10g.lean (frag_similarly and wellBehaved_S3).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem piece_together {S₁ : Type} [TopologicalSpace S₁] [T2Space S₁] [Nonempty S₁] {𝒮 : Set (ColouredPainting χ)}
    (hcl : IsPaintingClass χ 𝒮)  (hS : IsSurface S) {K : GM19.Drawing S}
    (hF : IsFeature χ.Φ K) {ψ : S₁ → S} (a₀ : α) {Γ₀ : GM19.Painting S} (D₀ : FrameData χ.Φ Γ₀ K ψ) (seq : I → ColouredPainting χ)
    (hm : ∀ i, seq i ∈ 𝒮) (D : ∀ i, FrameData χ.Φ (seq i).Γ K ψ) (hA : ∀ i, IsAnchored (seq i).Γ K) (flip : Set S₁ → Bool)
    (hO : IsOrientableSurface S₁ → IsOrientableSurface S) :
    Together (Set.range fun m ↦ fragPainting (a₀ := a₀) D₀ hF flip (seq m) (D m) (hA m)) := by
  have : ConnectedSpace S := χ.connected
  rcases hcl.similarly_oriented with h | ⟨ω, hω⟩
  · exact Or.inl fun hO' ↦ h (hO hO')
  · have hfrag := D₀.pull.frag
    obtain ⟨ω₁, hω₁⟩ := GraphMinor.GM19.fragmentOrientation S _ K ψ hS inferInstance hfrag ω
    refine Or.inr ⟨ω₁, ?_⟩
    rintro _ ⟨m,rfl⟩ e₁' he₁' h3 a' b' c' hl'
    have hEp : e₁' ∈ ((D m).paint flip).E := he₁'
    have hint : Painting.IsInternal e₁' := by
      refine disjoint_left.mpr fun x hx hxb ↦ ?_
      have := (((D m).paint flip).border_edge e₁' hEp ⟨x, hx, hxb⟩).1
      omega
    obtain ⟨e, he, hb', hne', rfl⟩ := (D m).exists_lift_of_internal flip hEp hint
    have hsub := (D m).pull.subset_R he hb' hne'
    have hmap := (D m).map_march_lift (flip := flip) he hb' hne'
    have hlist : ((D m).paint flip).γ (ψ ⁻¹' e) = [a', b', c'] := hl'
    rw [hlist] at hmap
    obtain ⟨hdisc, htil⟩ := ((D m).paint flip).tilde_subset_discBd hEp h3
    have hn := ((D m).paint flip).γ_nodup _ hEp
    have hset := ((D m).paint flip).γ_set _ hEp
    rw [hlist] at hn hset
    have hmem : ∀ x ∈ [a', b', c'], x ∈ discBd (closure (ψ ⁻¹' e)) := fun x hx ↦ htil (hset ▸ hx)
    have hsur : ψ '' (ψ ⁻¹' e) = e := image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    have hcl' : ψ '' closure (ψ ⁻¹' e) = closure e := by
      rw [← hfrag.isClosedMap.closure_image_eq_of_continuous hfrag.continuous_ψ, hsur]
    refine (hω₁ _ hdisc ((D m).pull.injOn_closure he hsub) a' b' c' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (by simp at hn; tauto) (by simp at hn; tauto) (by simp at hn; tauto)).mpr ?_
    rw [hcl']
    have h3e : (tilde e).ncard = 3 := by
      rw [← (D m).pull.ncard_tilde he hsub]
      exact h3
    exact hω _ (hm m) e he h3e _ _ _ hmap.symm

omit [T2Space Shat] in
theorem fewer_parcel (ph : Phase m cap f) (v : Visible b0 Q)
    (hF : IsFeature χ.Φ K) (hcl : IsPaintingClass χ A)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (a₀ : α)
    (hhat : ∀ (Shat₁ : Type) [TopologicalSpace Shat₁], IsCappedSurface (connectedComponent y) Shat₁ → Nonempty (Shat₁ ≃ₜ Shat))
    (hc : numCuffs (connectedComponent y) < numCuffs S) (hO : IsOrientableSurface (connectedComponent y) → IsOrientableSurface S) :
    Good b0 (Slice.parcel (T.pull f) K (fun x : connectedComponent y ↦ ψ x.1) l n (fun X => X.P ∈ A)) := by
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
    (ph.fewer (Slice.account m a₀ (D X h) hF flip) cap₁ (hhat _ cap₁).some hc g).paid v⟩

#print axioms fewer_parcel

end Paint

end
end SCG.GMT
