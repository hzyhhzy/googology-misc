import GM.ThinLabels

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

def compare (Γ : I → GM19.Painting S) (φ : I → Set S → Ω) (i j : I) :=
  ∃ (v : S → Set S) (e : Set S → Set S), IsLinearInflation (Γ i) (Γ j) v e ∧
    ∀ a ∈ (Γ i).E, φ i a ≤ φ j (e a)

variable [WellQuasiOrderedLE Ω]
-- Adapted from GraphMinor/GM19/Section2Proved.lean (theorem_2_1_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem transfer (hS : IsSurface S) (hc : ConnectedSpace S) (y : Paid b0 Y (· ≤ ·))
    (Γ Γ' : I → GM19.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → ∀ e ∈ (Γ i).E, Y.on s (φ i e))
    (h : I → S ≃ₜ S) (a : I → Set S → Set S) (x₀ : Ω)
    (T : ∀ i, IsThinning Φ (Γ i) (h i) (Γ' i) (a i))
    {M : Family P (ColouredPainting (thinScheme hS hc Φ x₀))}
    (z : Paid b0 M linear)
    (w : ∀ s i, D.on s i → M.on s (thinPainting (T i) hS hc (φ i) x₀)) :
    Paid b0 D (compare Γ φ) := by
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
  rintro s i k _ _ ⟨⟨v,g,l⟩,m⟩
  refine exists_pull (φ₁ := φ i) (φ₂ := φ k) (x₀ := x₀) hS hc (T i) (T k) ?_ l
  intro t ht e₁ _ e₂ _ h₁ h₂
  let r : Φ.shortSides := ⟨t,ht⟩
  obtain rfl : e₁ = e i r := image_injective.2 (h i).injective (h₁.trans (hEt i r).symm)
  obtain rfl : e₂ = e k r := image_injective.2 (h k).injective (h₂.trans (hEt k r).symm)
  exact ⟨(m r).1,iff_of_eq (m r).2⟩

/-- Quantitative GM XIX (2.1) for all label families at this charge. -/
theorem bound (hS : IsSurface S) (hc : ConnectedSpace S) (y : Paid vast Y (· ≤ ·))
    (Γ : I → GM19.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → ∀ e ∈ (Γ i).E, Y.on s (φ i e))
    (l : ∀ i, (Γ i).IsInternallyThreeConnected) :
    Paid vast D (compare Γ φ) := by
  by_cases t : Nonempty I
  case neg => exact Paid.vacuous y.vis _ (fun _ i _ => t ⟨i⟩)
  obtain ⟨Φ,q⟩ := theorem21Topology_u.{0} S hS hc
  choose h Γ' a T using fun i => q (Γ i) (l i)
  exact transfer hS hc y Γ Γ' φ u h a (φ t.some ∅) T (thin_paid y)
    (fun _ _ d => ⟨mem_univ _,allowed _ (u _ _ d)⟩)

#print axioms transfer
#print axioms bound

end Bare
end Paint

end
end SCG.GMT
