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
variable [Nonempty α]
open Slice

-- Adapted from GraphMinor/GM19/Section5r.lean (theorem_5_5_zero).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem bound_shape (ph : Stage cap T A mask N) (v : Visible highCharge P)
    {Kc : GM19.Drawing S} (hcross : IsCutShape cap χ.Φ x.Γ n Kc) :
    Paid highCharge ((T.accepted A).subset (hits Kc)) linear := by
  have hS := χ.isSurface
  have := χ.connected
  have : ConnectedSpace Shat := cap.connected
  have hF := hcross.feature
  have hKne : Kc.V ⊆ ⋃ e ∈ arcComponentsIn (Kc.U \ Kc.V), closure e := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := hF.no_isolated_vertices v hv
    exact mem_biUnion he hve.1
  have hKbd : Kc.U ∩ bd S ⊆ Kc.V := by
    rintro x ⟨hx, hxb⟩
    by_contra hxV
    have hm : x ∈ Kc.U \ Kc.V := ⟨hx, hxV⟩
    exact disjoint_left.1 (hF.no_border_edges _ (GM20.mem_arcComponentsIn_pathComponentIn hm)) (mem_pathComponentIn_self hm) hxb
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsheet, hsimple⟩ := GraphMinor.GM19.cutSimpler S Shat cap Kc hS hcross.lines hKne hKbd hcross.form
  have : LocallyConnectedSpace Y := hY.locallyConnected
  have : CompactSpace Y := hY.1
  have : Finite (ConnectedComponents Y) := by
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : Y ↦ connectedComponent x)
      (fun x ↦ isOpen_connectedComponent) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
    refine Finite.of_surjective (fun t : T ↦ (ConnectedComponents.mk t.1 : ConnectedComponents Y)) fun c ↦ ?_
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp (hT (mem_univ z))
    exact ⟨⟨t, ht⟩, ConnectedComponents.coe_eq_coe'.2 hzt |>.symm⟩
  let y : ConnectedComponents Y → Y := fun c ↦ (ConnectedComponents.surjective_coe c).choose
  have hy : ∀ c, (ConnectedComponents.mk (y c) : ConnectedComponents Y) = c :=
    fun c ↦ (ConnectedComponents.surjective_coe c).choose_spec
  let Z : ConnectedComponents Y → Type := fun c ↦ connectedComponent (y c)
  let ψ₁ : ∀ c, Z c → S := fun c x ↦ ψ x.1
  have : ∀ c, Nonempty (Z c) := fun c ↦ ⟨⟨y c, mem_connectedComponent⟩⟩
  have D : ∀ c, ∀ u : within Kc A, FrameData χ.Φ u.val.Γ Kc (ψ₁ c) := fun c u ↦
    frameData_of_cut hS u.val.fits u.2.2.1 hcross.lines hY hψ hsheet (y c)
  have hAn : ∀ u : within Kc A, IsAnchored u.val.Γ Kc := fun u ↦ by
    obtain ⟨F₀, -, -, hform⟩ := hcross.form
    exact isAnchored_of_form hform u.2.2.1 u.2.2.2
  have hC : IsCover Kc ψ₁ := by
    refine ⟨fun x ↦ ?_, fun c c' x x' hxy hoff ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := hψ.2.1 x
      refine ⟨(z : ConnectedComponents Y), ⟨z, ?_⟩, rfl⟩
      exact ConnectedComponents.coe_eq_coe'.1 (hy _).symm |> fun h ↦ h
    · have heq : x.1 = x'.1 := hψ.2.2.1 hoff (fun hK' ↦ hoff (hxy ▸ hK')) hxy
      have hc : c = c' := by
        have h₁ : (ConnectedComponents.mk x.1 : ConnectedComponents Y) = c :=
          (ConnectedComponents.coe_eq_coe'.2 x.2).trans (hy c)
        have h₂ : (ConnectedComponents.mk x'.1 : ConnectedComponents Y) = c' :=
          (ConnectedComponents.coe_eq_coe'.2 x'.2).trans (hy c')
        rw [← h₁, ← h₂, heq]
      subst hc
      exact congrArg (Sigma.mk c) (Subtype.ext heq)
  refine Slice.glue v hF hC D hAn ?_
  intro c p flip a₀
  have hfrag := (D c p).pull.frag
  obtain ⟨Shat₁, t₁, ⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  let B := Set.range (fun q : within Kc A =>
    fragPainting (a₀ := a₀) (D c p) hF flip q.val (D c q) (hAn q))
  have g : Together B := piece_together ph.cls χ.isSurface hF a₀ (D c p)
    (fun q : within Kc A => q.val) (fun q => q.property.1) (D c) hAn flip (fun _ => ph.ori)
  have r : Protected B := Critical.protect ph.guard (fun q : within Kc A => q.val)
    (fun q => q.property.1) (D c) hAn
  exact ⟨B,fun _ => mem_range_self _,(ph.genus (Slice.palette T a₀ (D c p) hF flip) cap₁
    (hsimple (y c) Shat₁ cap₁) g (Critical.orient ph.ori (D c p)) ph.equip.cut r
     (ph.count.cut (fun q : within Kc A => q.val) (fun q => q.property.1) (D c) hAn) rfl)⟩

theorem rep_bound (ph : Stage cap T A mask N) (v : Visible highCharge P) (cl : IsPaintingClass χ A) (n : ℕ) :
    Paid highCharge ((T.accepted A).subset
      (fun x => ∃ K, IsCutShape cap χ.Φ x.Γ n K)) linear :=
  feature_bound v cl _ n (fun _ _ k => ⟨k.feature,k.size,k.inter,k.two⟩)
    (fun _ _ k => bound_shape ph v k)

-- Adapted from GraphMinor/GM19/Section5oProved.lean (theorem_5_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem bound_cross (ph : Stage cap T A mask N) (v : Visible highCharge P)
    (cl : IsPaintingClass χ A) {Kc : GM19.Drawing S} (hcross : IsCrossLine χ.Φ x.Γ n Kc) :
    Paid highCharge ((T.accepted A).subset (hits Kc)) linear := by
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
  let t' := Slice.palette T a₀ (D p) hF flip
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
  exact ⟨B,fun q => mem_range_self q,(ph.cuffs t' cap₁ hh hlt k (Critical.orient ph.ori (D p))
    ph.equip.cut (Critical.protect ph.guard (fun q : within Kc A => q.val)
      (fun q => q.property.1) D hAn)
      (ph.count.cut (fun q : within Kc A => q.val)
      (fun q => q.property.1) D hAn) rfl)⟩

theorem dist_bound (ph : Stage cap T A mask N) (v : Visible highCharge P) (cl : IsPaintingClass χ A) (n : ℕ) :
    Paid highCharge ((T.accepted A).subset
      (fun x => ∃ K, IsCrossLine χ.Φ x.Γ n K)) linear :=
  feature_bound v cl _ n (fun _ _ k => ⟨k.feature,k.size,cross_hits k⟩)
    (fun _ _ k => bound_cross ph v cl k)

theorem low_bound (ph : Stage cap T A mask N) (v : Visible highCharge P) (cl : IsPaintingClass χ A) :
    Low highCharge cap (T.accepted A) := by
  intro n
  refine Paid.split (dist_bound ph v cl (4*(n+1)+3)) (rep_bound ph v cl (4*n+3))
    (fun x => ∃ K, IsCrossLine χ.Φ x.Γ (4*(n+1)+3) K) (fun _ _ d i => ⟨d.1,i⟩) ?_
  exact fun _ _ d k => ⟨d.1,(not_wide cap d.2).resolve_left k⟩

#print axioms low_bound

end Pins

end Paint

end
end SCG.GMT
