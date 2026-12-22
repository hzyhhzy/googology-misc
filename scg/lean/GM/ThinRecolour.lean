import GM.ThinRotate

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

variable [WellQuasiOrderedLE Ω] {b : A.Compatible (· ≤ ·)}
open Pivot (step skip use)

theorem agrees (b : A.Compatible (· ≤ ·)) (t : Set S → Spin)
    (T : IsThinning Φ Γ h Γ' a) (hS : IsSurface S) (hc : ConnectedSpace S)
    (φ : Set S → Ω) (q : Ω) (k : e ∈ Γ'.E) :
    (rotate b t T hS hc φ q).φ e =
      (thinPainting (rotated b t T hS hc φ q) hS hc (act A (t ∘ a) φ) q).φ e := by
  let U := rotated b t T hS hc φ q
  change (axis b).act (step t e) (thinColour Φ Γ Γ' h a φ q e) =
    thinColour Φ (roll A (t ∘ a) Γ φ) (rotate b t T hS hc φ q).Γ h a (act A (t ∘ a) φ) q e
  rcases Γ'.size_cases k with n|n
  · rw [skip _ n,(axis b).one]
    by_cases r : e ∈ Φ.shortSides
    · rw [thinColour_short T r,thinColour_short U r]
    by_cases z : ∃ c ∈ Γ.E, (tilde c).ncard = 2 ∧ h '' c = e
    · obtain ⟨c,m,w,rfl⟩ := z
      have m' : c ∈ (roll A (t ∘ a) Γ φ).E := m
      rw [thinColour_two T m w r,thinColour_two U m' w r,act_two _ _ _ w,
        rotate_two _ _ _ _ _ _ _ n,roll_two _ _ _ _ w]
    have z' : ¬∃ c ∈ (roll A (t ∘ a) Γ φ).E, (tilde c).ncard = 2 ∧ h '' c = e := z
    rw [thinColour,thinColour,dite_eq_right (no_three_of_size T n),
      dite_eq_right (no_three_of_size U n),ite_eq_right r,ite_eq_right r,
      dite_eq_right z, dite_eq_right z']
  obtain ⟨c,m,w,rfl⟩ := T.three_surj e k n
  have m' : c ∈ (roll A (t ∘ a) Γ φ).E := m
  rw [thinColour_three T m w,thinColour_three U m' w,use _ n,act,use _ w]
  rfl

theorem aligned_roll (b : A.Compatible (· ≤ ·)) (t : Set S → Spin)
    (T : IsThinning Φ Γ h Γ' a) (hS : IsSurface S) (hc : ConnectedSpace S)
    (φ : Set S → Ω) (q : Ω) {z : ColouredPainting (thinScheme hS hc Φ q)}
    (u : linear (rotate b t T hS hc φ q) z) :
    linear (thinPainting (rotated b t T hS hc φ q) hS hc (act A (t ∘ a) φ) q) z := by
  have : T2Space S := hS.2.1
  have g := IsFramePreservingHomeo.refl' (thinScheme hS hc Φ q).Φ
  refine aligned.back ⟨_,g,?_,?_,?_,?_⟩ ⟨_,g,?_,?_,?_,?_⟩ u
  · simp; rfl
  · simp; rfl
  · intro e h
    simp
    rfl
  · intro e h
    simp
    exact agrees b t T hS hc φ q h
  all_goals simp

#print axioms aligned_roll

end Bare
end Paint

end
end SCG.GMT
