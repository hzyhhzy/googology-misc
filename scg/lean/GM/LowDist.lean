import GM.LowRep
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

variable [T2Space Shat] [Nonempty α]
open Topology GM11 Slice
-- Adapted from GraphMinor/GM19/Section5oProved.lean (theorem_5_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

omit [T2Space S] [Nonempty α] in
theorem cross_hits (h : IsCrossLine χ.Φ x.Γ n K) : hits K x := by
  obtain ⟨s,t,i,e,_⟩ := h.line
  have a : s ∈ K.U ∩ bd S := e ▸ mem_insert _ _
  have b : t ∈ K.U ∩ bd S := e ▸ mem_insert_of_mem _ rfl
  exact ⟨h.inter,s,⟨a.1,(h.inter ⟨x.Γ.bd_subset a.2,a.1⟩).1⟩,
    t,⟨b.1,(h.inter ⟨x.Γ.bd_subset b.2,b.1⟩).1⟩,i⟩

theorem bound_cross (ph : Phase m cap f) (v : Visible b0 Q)
    (cl : IsPaintingClass χ A) {Kc : GM19.Drawing S} (hcross : IsCrossLine χ.Φ x.Γ n Kc) :
    Paid b0 (((T.pull f).accepted A).subset (hits Kc)) linear := by
  have hS := χ.isSurface
  have := χ.connected
  obtain ⟨s, t, hst, hbd, hl, hne⟩ := hcross.line
  obtain ⟨Y, tY, t2Y, ψ, hY, hcY, hψ, hsheet, a, b, c, h₁, h₂⟩ := exists_cross_cut hS hst hbd hl hne
  let y₀ : Y := Classical.arbitrary Y
  have hF := hcross.feature
  let ψ₁ : connectedComponent y₀ → S := fun x ↦ ψ x.1
  have : Nonempty (connectedComponent y₀) := ⟨⟨y₀, mem_connectedComponent⟩⟩
  have D : ∀ x : within Kc A, FrameData χ.Φ x.val.Γ Kc ψ₁ := fun q ↦
    frameData_of_cut hS q.val.fits q.2.2.1 hcross.lines hY hψ hsheet y₀
  have hAn : ∀ x : within Kc A, IsAnchored x.val.Γ Kc := by
    intro q
    have u : s ∈ Kc.U ∩ bd S := hbd ▸ mem_insert _ _
    have w : t ∈ Kc.U ∩ bd S := hbd ▸ mem_insert_of_mem _ rfl
    exact isAnchored_of_line hl (q.2.2.1 ⟨q.val.Γ.bd_subset u.2,u.1⟩).1
      (q.2.2.1 ⟨q.val.Γ.bd_subset w.2,w.1⟩).1
  have hC : IsCover Kc (fun _ : Unit ↦ ψ₁) := by
    refine ⟨fun x ↦ ?_, fun _ _ x y hxy hoff ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hψ.2.1 x
      exact ⟨(), ⟨y, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩, rfl⟩
    · have : x.1 = y.1 := hψ.2.2.1 hoff (fun hK' ↦ hoff (hxy ▸ hK')) hxy
      exact congrArg (Sigma.mk ()) (Subtype.ext this)
  refine Slice.glue (Y := fun _ : Unit => connectedComponent y₀) v hF hC (fun _ => D) hAn ?_
  intro _ p flip a₀
  have hfrag := (D p).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩,⟨hh⟩,hlt⟩ := capped_fragment cap hfrag.isSurface hfrag.connected h₁ h₂
  let t' := Slice.account m a₀ (D p) hF flip
  let B := Set.range (fun q : within Kc A =>
    fragPainting (a₀ := a₀) (D p) hF flip q.val (D q) (hAn q))
  have k : Together B := by
    rcases cl.similarly_oriented with h|⟨ω,hω⟩
    · refine Or.inl fun hO ↦ h ?_
      obtain ⟨e₃⟩ := h₁
      obtain ⟨e₄⟩ := h₂
      exact isOrientable_of_homeo e₃ (modelOrientation a b c (isOrientable_of_homeo e₄.symm
        (isOrientable_of_homeo (homeoComponent y₀) hO)))
    · obtain ⟨ω₁, hω₁⟩ := GraphMinor.GM19.fragmentOrientation S _ Kc ψ₁ hS inferInstance hfrag ω
      refine Or.inr ⟨ω₁,?_⟩
      rintro _ ⟨q,rfl⟩ e₁' he₁' h3 a' b' c' hl'
      have hpos : IsPositive ω q.val.Γ := hω _ q.property.1
      have hEp : e₁' ∈ ((D q).paint flip).E := he₁'
      have hint : Painting.IsInternal e₁' := by
        refine disjoint_left.mpr fun x hx hxb ↦ ?_
        have := (((D q).paint flip).border_edge e₁' hEp ⟨x, hx, hxb⟩).1
        omega
      obtain ⟨e, he, hb', hne', rfl⟩ := (D q).exists_lift_of_internal flip hEp hint
      have hsub := (D q).pull.subset_R he hb' hne'
      have hmap := (D q).map_march_lift (flip := flip) he hb' hne'
      have hlist : ((D q).paint flip).γ (ψ₁ ⁻¹' e) = [a', b', c'] := hl'
      rw [hlist] at hmap
      obtain ⟨hdisc, htil⟩ := ((D q).paint flip).tilde_subset_discBd hEp h3
      have hn := ((D q).paint flip).γ_nodup _ hEp
      have hset := ((D q).paint flip).γ_set _ hEp
      rw [hlist] at hn hset
      have hmem : ∀ x ∈ [a', b', c'], x ∈ discBd (closure (ψ₁ ⁻¹' e)) := fun x hx ↦ htil (hset ▸ hx)
      have hsur : ψ₁ '' (ψ₁ ⁻¹' e) = e := image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
      have hcl : ψ₁ '' closure (ψ₁ ⁻¹' e) = closure e := by
        rw [← hfrag.isClosedMap.closure_image_eq_of_continuous hfrag.continuous_ψ, hsur]
      refine (hω₁ _ hdisc ((D q).pull.injOn_closure he hsub) a' b' c' (hmem _ (by simp)) (hmem _ (by simp))
        (hmem _ (by simp)) (by simp at hn; tauto) (by simp at hn; tauto) (by simp at hn; tauto)).mpr ?_
      rw [hcl]
      have h3e : (tilde e).ncard = 3 := by
        rw [← (D q).pull.ncard_tilde he hsub]
        exact h3
      exact hpos e he h3e _ _ _ hmap.symm
  exact ⟨B,fun q => mem_range_self q,(ph.fewer t' cap₁ hh hlt k).paid v⟩

theorem dist_bound (ph : Phase m cap f) (v : Visible b0 Q) (cl : IsPaintingClass χ A) (n : ℕ) :
    Paid b0 (((T.pull f).accepted A).subset
      (fun x => ∃ K, IsCrossLine χ.Φ x.Γ n K)) linear :=
  feature_bound v cl _ n (fun _ _ k => ⟨k.feature,k.size,cross_hits k⟩)
    (fun _ _ k => bound_cross ph v cl k)

#print axioms dist_bound

end Paint

end
end SCG.GMT
