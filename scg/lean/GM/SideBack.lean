import GM.SideRoll

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

namespace Siding

variable {A : Motion Ω} {U : Family P Ω} {q : Ω} {N : ℕ} {B : Side X F H}
  {c : Set X.S} {t : Set X.S → Spin} {w : β → Spin}

theorem code (A : Motion Ω) (K : ℕ) (p : Positioned B t w)
    (m : c ∈ B.Γ.C) (u : GM20.Painting.IsBorder c) :
    (side A K p).code K c = B.code K c := by
  have l : (A.roll w H).μ ((side A K p).h.cell c) = H.μ (B.h.cell c) := by
    change (A.roll w H).μ (B.h.cell c) = _
    rw [Motion.μ,p _ m,Paint.Pivot.skip _ (B.Γ.border_cell _ m u).1,Motion.word_one]
  have g : (side A K p).Γ.γ c = B.Γ.γ c := two A K B t m u
  simp only [Side.code,Side.termπ,l,g]
  rfl

theorem ψ (A : Motion Ω) (K : ℕ) (p : Positioned B t w) (m : c ∈ B.Γ.C) :
    (side A K p).ψ K c = Paint.Bare.act (Axis A K) t (B.ψ K) c := by
  by_cases u : GM20.Painting.IsBorder c
  · rw [Paint.Bare.act_two _ _ _ (B.Γ.border_cell _ m u).1, Side.ψ_border _ _ u,
      Side.ψ_border _ _ u,code _ _ _ m u]
    have l : (A.roll w H).φ ((side A K p).h.cell c) = H.φ (B.h.cell c) := by
      change (A.roll w H).φ (B.h.cell c) = _
      rw [Motion.φ,p _ m,Paint.Pivot.skip _ (B.Γ.border_cell _ m u).1,A.one]
    rw [l]
  rw [Side.ψ_internal _ _ u,Paint.Bare.act,Side.ψ_internal _ _ u]
  change Sum.inl ((A.roll w H).φ (B.h.cell c)) = _
  rw [Motion.φ,p _ m]
  rfl

theorem back {R : Patchwork Ω α β} {C : Side X F R} {r : ℕ}
    (h : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r) {v : X.S → Set X.S} {g : Set X.S → Set X.S}
    (l : GM20.IsLinearInflation (altered A (2*r+2) B t) C.Γ v g)
    (e : ∀ c ∈ B.Γ.C, Paint.Bare.act (Axis A (2*r+2)) t (B.ψ (2*r+2)) c ≤ C.ψ (2*r+2) (g c)) :
    A.flex H R := by
  obtain ⟨w,p⟩ := exists_position B t
  let Z := side A (2*r+2) p
  refine ⟨w,InflationHyp.simulated (A := Z) (A' := C) ⟨l,?_,by omega,Z.bounded h,C.bounded h⟩⟩
  intro c m
  exact le_trans (le_of_eq (ψ _ _ p m)) (e _ m)

#print axioms back

end Siding

end Halls

end
end SCG.GMT
