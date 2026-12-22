import GM.PivotImage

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

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}
variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}
theorem feature_bound (v : Visible b0 P) (cl : IsPaintingClass χ A)
    (W : ColouredPainting χ → GM19.Drawing S → Prop) (n : ℕ)
    (c : ∀ x K, W x K → IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ hits K x)
    (h : ∀ x K, W x K → Paid b0 ((T.accepted A).subset (hits K)) M.flex) :
    Paid b0 ((T.accepted A).subset (fun x => ∃ K, W x K)) M.flex := by
  obtain ⟨L,u,z⟩ := GM19.theorem_5_2_proof S χ.isSurface χ.connected χ.Φ n
  have : Finite L := u.to_subtype
  let V (x : ColouredPainting χ) (i : L) := ∃ K, W x K ∧ FeatureEquiv χ.Φ i.1 K
  refine Paid.tile v V ?_ ?_
  · intro i
    by_cases p : ∃ x, V x i
    · obtain ⟨x,K,w,k⟩ := p
      refine (h x K w).represent (aligned χ) ?_ (fun _ _ _ _ a b => back a b)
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
end Pivot

end Paint

end
end SCG.GMT
