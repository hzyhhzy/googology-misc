import GM.Orientation
import GM.FiniteChoice
import GraphMinor.GM19.FeatureCount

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
-- Adapted from GraphMinor/GM19/Section5a.lean (ColouredPainting.image).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Palette.Allows.image (h : T.Allows s x) (e : IsFramePreservingHomeo χ.Φ g)
    (v : IsColouredImage g x y) : T.Allows s y := by
  refine ⟨?_,?_,?_⟩
  · intro a m i r
    obtain ⟨b,t,rfl⟩ := v.E_eq ▸ m
    rw [v.φ _ t]
    refine h.two b t ?_ (by rw [← ncard_tilde_image g]; exact r)
    exact isInternal_iff_not_border.mpr fun hb ↦ (isInternal_iff_not_border.mp i)
      ((isBorder_image g).mpr hb)
  · intro a m i r
    obtain ⟨b,t,rfl⟩ := v.E_eq ▸ m
    rw [v.φ _ t]
    refine h.three b t ?_ (by rw [← ncard_tilde_image g]; exact r)
    exact isInternal_iff_not_border.mpr fun hb ↦ (isInternal_iff_not_border.mp i)
      ((isBorder_image g).mpr hb)
  intro a m u r
  obtain ⟨b,t,rfl⟩ := v.E_eq ▸ m
  rw [v.φ _ t]
  refine h.long b t u ⟨(isBorder_image g).mp r.1,?_⟩
  have p := r.2
  rw [← e.preserve_sides _ u.2.1] at p
  exact (image_subset_image_iff g.injective).mp p

def hits (K : GM19.Drawing S) (x : ColouredPainting χ) : Prop :=
  x.Γ.U ∩ K.U ⊆ x.Γ.V ∩ K.V ∧
    ∃ a ∈ K.U ∩ x.Γ.V, ∃ b ∈ K.U ∩ x.Γ.V, a ≠ b

def aligned (χ : ColourScheme S α) (x y : ColouredPainting χ) :=
  ∃ g : S ≃ₜ S, IsFramePreservingHomeo χ.Φ g ∧ IsColouredImage g x y

theorem aligned.back {x' y' : ColouredPainting χ}
    (h : aligned χ x x') (k : aligned χ y y') (t : linear x' y') : linear x y := by
  obtain ⟨a,e,u⟩ := h
  obtain ⟨b,i,v⟩ := k
  obtain ⟨_,_,f⟩ := t
  exact ⟨_,_,IsColouredLinearInflation.image χ.isSurface e.symm i.symm u.symm v.symm f⟩

omit [T2Space S] in
theorem hits.image (h : hits K x) (v : IsColouredImage g x y)
    (e : g '' K.U = H.U) (t : g '' K.V = H.V) : hits H y := by
  refine ⟨?_,?_⟩
  · rw [v.U,v.V,← e,← t,← Set.image_inter g.injective,← Set.image_inter g.injective]
    exact Set.image_mono h.1
  obtain ⟨a,u,b,w,k⟩ := h.2
  rw [v.V,← e,← Set.image_inter g.injective]
  exact ⟨_,mem_image_of_mem g u,_,mem_image_of_mem g w,fun p => k (g.injective p)⟩

theorem common {Φ : GM19.Frame S} (a : FeatureEquiv Φ U K) (b : FeatureEquiv Φ U H) :
    FeatureEquiv Φ K H := by
  obtain ⟨f,e,i,t⟩ := a
  obtain ⟨g,p,z,w⟩ := b
  refine ⟨f.symm.trans g,e.symm.comp p,?_,?_⟩
  · change (fun x => g (f.symm x)) '' K.U = H.U
    rw [← image_image g f.symm,← i,symm_image_image',z]
  change (fun x => g (f.symm x)) '' K.V = H.V
  rw [← image_image g f.symm,← t,symm_image_image',w]


/-- Only one actual cut is needed for each of the finitely many feature
types. Images under frame-preserving homeomorphisms retain their colours. -/
theorem feature_bound (v : Visible b0 P) (cl : IsPaintingClass χ A)
    (W : ColouredPainting χ → GM19.Drawing S → Prop) (n : ℕ)
    (c : ∀ x K, W x K → IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ hits K x)
    (h : ∀ x K, W x K → Paid b0 ((T.accepted A).subset (hits K)) linear) :
    Paid b0 ((T.accepted A).subset (fun x => ∃ K, W x K)) linear := by
  obtain ⟨L,u,z⟩ := GM19.theorem_5_2_proof S χ.isSurface χ.connected χ.Φ n
  have : Finite L := u.to_subtype
  let V (x : ColouredPainting χ) (i : L) := ∃ K, W x K ∧ FeatureEquiv χ.Φ i.1 K
  refine Paid.tile v V ?_ ?_
  · intro i
    by_cases p : ∃ x, V x i
    · obtain ⟨x,K,w,k⟩ := p
      refine (h x K w).represent (aligned χ) ?_ (fun _ _ _ _ a b => aligned.back a b)
      rintro s y ⟨⟨⟨j,d⟩,_⟩,H,a,e⟩
      obtain ⟨g,q,f,t⟩ := common e k
      have b := y.isImage_image g q
      exact ⟨_,⟨⟨cl.image_mem _ j g _ q b,d.image q b⟩,
        (c _ _ a).2.2.image b f t⟩,g,q,b⟩
    exact Paid.vacuous v _ (fun _ x e => p ⟨x,e.2⟩)
  rintro s x ⟨_,K,p⟩
  obtain ⟨u,i,_⟩ := c _ _ p
  obtain ⟨H,t,w⟩ := z _ u i
  exact ⟨⟨H,t⟩,K,p,w⟩

#print axioms feature_bound

end Paint

end
end SCG.GMT
