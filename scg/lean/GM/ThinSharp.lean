import GM.ThinPull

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

def gathered (hS : IsSurface S) (hc : ConnectedSpace S) (Φ : GM19.Frame S) (N : ℕ) (q : Ω) :
    Set (ColouredPainting (thinScheme hS hc Φ q)) :=
  {x | Companions x.Γ ∧ ∀ p ∈ markers q, Few N p x}

theorem flex_paint (hS : IsSurface S) (hc : ConnectedSpace S) (c : Core Y H)
    (b : Action A H q) (N : ℕ) (Φ : GM19.Frame S) :
    Paid highCharge ((focus Y H hS hc Φ q).accepted (gathered hS hc Φ N q))
      (Pivot.flex (χ := thinScheme hS hc Φ q) (axis b.compat)) := by
  obtain ⟨Shat,_,⟨cap⟩⟩ := exists_cappedSurface _ S hS hc rfl
  exact Pivot.Guests.paid (N := N) cap (access c b)
    (fun _ h => h.1) (fun _ h => h.2)

/-- GM XIX (2.1) at the sharp price. Boundedly many interior
exceptions are counted before thinning, with no cap on border edges. -/
theorem sharp (hS : IsSurface S) (hc : ConnectedSpace S) (c : Core Y H)
    (b : Action A H q) (Γ : I → GM19.Painting S) (φ : I → Set S → Ω)
    (u : ∀ s i, D.on s i → Plan Y H s N q (Γ i) (φ i))
    (l : ∀ i, (Γ i).IsInternallyThreeConnected) :
    Paid highCharge D (loose A Γ φ) := by
  obtain ⟨Φ,z⟩ := thin_companions S hS hc
  choose h Γ' a T r using fun i => z (Γ i) (l i)
  exact flex_transfer b.compat hS hc c.full Γ Γ' φ (fun s i m => (u s i m).all)
    h a q T (flex_paint hS hc c b N Φ) (fun s i m =>
      ⟨⟨r i,(u s i m).few _⟩,(u s i m).fits _⟩)

#print axioms sharp

end Bare
end Paint

end
end SCG.GMT
