import GM.ThinRecolour
import GM.ThinCensus

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
namespace Bare

variable {b0 : Charge} {j k : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {Ω I : Type} [Preorder Ω]
  {Y : Family P Ω} {D : Family P I} {s : P.Pt}
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {x₀ : Ω} {Γ Γ' : GM19.Painting S} {h : S ≃ₜ S} {a : Set S → Set S} {φ : Set S → Ω}

open SCG.Buchholz Pins
variable {H : Family P Ω} {A : Motion Ω} {q : Ω} {N : ℕ} {t : Set S → Spin} {e : Set S}

variable [WellQuasiOrderedLE Ω]
-- Adapted from GraphMinor/GM19/Section2Proved.lean (theorem_2_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem flex_transfer (b : A.Compatible (· ≤ ·)) (hS : IsSurface S) (hc : ConnectedSpace S) (y : Paid b0 Y (· ≤ ·))
    (Γ Γ' : I → GM19.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → ∀ e ∈ (Γ i).E, Y.on s (φ i e))
    (h : I → S ≃ₜ S) (a : I → Set S → Set S) (x₀ : Ω)
    (T : ∀ i, IsThinning Φ (Γ i) (h i) (Γ' i) (a i))
    {M : Family P (ColouredPainting (thinScheme hS hc Φ x₀))}
    (z : Paid b0 M (Pivot.flex (χ := thinScheme hS hc Φ x₀) (axis b)))
    (w : ∀ s i, D.on s i → M.on s (thinPainting (T i) hS hc (φ i) x₀)) :
    Paid b0 D (loose A Γ φ) := by
  have : Finite Φ.shortSides := (Φ.finite_sides.subset (fun _ h => h.1) :
    Φ.shortSides.Finite).to_subtype
  choose e he hEt using fun i (t : Φ.shortSides) => (T i).short t.1 t.2
  let L (i : I) (t : Φ.shortSides) : Ω × Prop :=
    (φ i (e i t), (Γ' i).γ t.1 = ((Γ i).γ (e i t)).map (h i))
  have p : Paid b0 (Family.pi (fun _ : Φ.shortSides => Y.pair (allOf P Prop)))
      (each (fun _ => both (· ≤ ·) Eq)) :=
    Paid.pi y.vis (fun _ => y.product (Paid.finite y.vis _ Eq (fun _ => rfl)))
  refine (z.product p).rename (f := fun i => (thinPainting (T i) hS hc (φ i) x₀,L i)) ?_ ?_
  · intro s i d
    exact ⟨w _ _ d,fun t => ⟨u _ _ d _ (he i t),trivial⟩⟩
  rintro s i k _ _ ⟨⟨w,l⟩,m⟩
  obtain ⟨v,g,f⟩ := aligned_roll b w (T i) hS hc (φ i) x₀ l
  refine ⟨w ∘ a i,exists_pull (φ₁ := act A (w ∘ a i) (φ i)) (φ₂ := φ k)
    (x₀ := x₀) hS hc (rotated b w (T i) hS hc (φ i) x₀) (T k) ?_ f⟩
  intro t ht e₁ _ e₂ _ h₁ h₂
  let r : Φ.shortSides := ⟨t,ht⟩
  obtain rfl : e₁ = e i r := image_injective.2 (h i).injective (h₁.trans (hEt i r).symm)
  obtain rfl : e₂ = e k r := image_injective.2 (h k).injective (h₂.trans (hEt k r).symm)
  have h₂' : (tilde t).ncard = 2 := (Φ.side_shape _ ht.1).1
  have n : (tilde (e i r)).ncard = 2 := by
    rw [← ncard_tilde_image (h i), hEt i r]
    exact h₂'
  rw [act_two _ _ _ n,rotate_two _ _ _ _ _ _ _ h₂',roll_two _ _ _ _ n]
  exact ⟨(m r).1,iff_of_eq (m r).2⟩

#print axioms flex_transfer

end Bare
end Paint

end
end SCG.GMT
