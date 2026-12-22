import GM.GlueSlices
import GM.Direct
import GraphMinor.GM19.Section5r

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
-- Adapted from GraphMinor/GM19/Section5r.lean (theorem_5_5_zero).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem bound_shape (ph : Phase m cap f) (v : Visible b0 Q)
    {Kc : GM19.Drawing S} (hcross : IsCutShape cap χ.Φ x.Γ n Kc) :
    Paid b0 (((T.pull f).accepted A).subset (hits Kc)) linear := by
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
  exact ⟨Set.univ,fun _ => trivial,
    (ph.any (Slice.account m a₀ (D c p) hF flip) cap₁ (hsimple (y c) Shat₁ cap₁)).paid v⟩

theorem rep_bound (ph : Phase m cap f) (v : Visible b0 Q) (cl : IsPaintingClass χ A) (n : ℕ) :
    Paid b0 (((T.pull f).accepted A).subset
      (fun x => ∃ K, IsCutShape cap χ.Φ x.Γ n K)) linear :=
  feature_bound v cl _ n (fun _ _ k => ⟨k.feature,k.size,k.inter,k.two⟩)
    (fun _ _ k => bound_shape ph v k)

#print axioms rep_bound

end Paint

end
end SCG.GMT
