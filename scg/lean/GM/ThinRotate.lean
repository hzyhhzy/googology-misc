import GM.ThinAccess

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

open Pivot (step skip use map_word)

def roll (A : Motion Ω) (t : Set S → Spin) (Γ : GM19.Painting S) (φ : Set S → Ω) :
    GM19.Painting S :=
  { Γ with
    γ := fun e => A.word (step t e) (φ e) (Γ.γ e)
    γ_nodup := fun e h => A.nodup _ _ (Γ.γ_nodup e h)
    γ_set := fun e h => by simp only [Motion.mem]; exact Γ.γ_set e h }

def act (A : Motion Ω) (t : Set S → Spin) (φ : Set S → Ω) (e : Set S) : Ω :=
  A.act (step t e) (φ e)

omit [Preorder Ω] in
theorem roll_two (A : Motion Ω) (t : Set S → Spin) (Γ : GM19.Painting S) (φ : Set S → Ω)
    (b : (tilde e).ncard = 2) : (roll A t Γ φ).γ e = Γ.γ e := by
  change A.word (step t e) (φ e) (Γ.γ e) = _
  rw [skip _ b, Motion.word_one]

omit [Preorder Ω] in
theorem act_two (A : Motion Ω) (t : Set S → Spin) (φ : Set S → Ω)
    (b : (tilde e).ncard = 2) : act A t φ e = φ e := by rw [act,skip _ b,A.one]

def loose (A : Motion Ω) (Γ : I → GM19.Painting S) (φ : I → Set S → Ω) (i k : I) :=
  ∃ (t : Set S → Spin) (v : S → Set S) (g : Set S → Set S),
    IsLinearInflation (roll A t (Γ i) (φ i)) (Γ k) v g ∧
    ∀ e ∈ (Γ i).E, act A t (φ i) e ≤ φ k (g e)

variable [WellQuasiOrderedLE Ω] {b : A.Compatible (· ≤ ·)}

abbrev rotate (b : A.Compatible (· ≤ ·)) (t : Set S → Spin)
    (T : IsThinning Φ Γ h Γ' a) (hS : IsSurface S) (hc : ConnectedSpace S)
    (φ : Set S → Ω) (q : Ω) :=
  Pivot.rep (χ := thinScheme hS hc Φ q) (axis b) t (thinPainting T hS hc φ q)

theorem rotate_two (b : A.Compatible (· ≤ ·)) (t : Set S → Spin)
    (T : IsThinning Φ Γ h Γ' a) (hS : IsSurface S) (hc : ConnectedSpace S)
    (φ : Set S → Ω) (q : Ω) (n : (tilde e).ncard = 2) :
    (rotate b t T hS hc φ q).Γ.γ e = Γ'.γ e := by
  change (axis b).word (step t e) (thinColour Φ Γ Γ' h a φ q e) (Γ'.γ e) = _
  rw [skip _ n,Motion.word_one]

theorem rotated (b : A.Compatible (· ≤ ·)) (t : Set S → Spin)
    (T : IsThinning Φ Γ h Γ' a) (hS : IsSurface S) (hc : ConnectedSpace S)
    (φ : Set S → Ω) (q : Ω) :
    IsThinning Φ (roll A (t ∘ a) Γ φ) h (rotate b t T hS hc φ q).Γ a := by
  refine ⟨T.null,T.null_symm,T.V_eq,(rotate b t T hS hc φ q).fits,?_,T.three_inj,
    T.three_surj,T.two,?_,?_,T.rest,T.short⟩
  · intro e k n
    obtain ⟨u,v,g⟩ := T.three _ k n
    refine ⟨u,v,?_⟩
    change (axis b).word (step t (a e)) (thinColour Φ Γ Γ' h a φ q (a e))
        (Γ'.γ (a e)) = (A.word (step (t ∘ a) e) (φ e) (Γ.γ e)).map h
    rw [use _ (T.size_s k n),use _ n,thinColour_three T k n,g,map_word]
    rfl
  · intro e k n u
    rw [rotate_two _ _ _ _ _ _ _ (by rw [ncard_tilde_image,n]),roll_two _ _ _ _ n]
    exact T.internal_γ e k n u
  intro e k u
  have n := size_two_of_border Γ k u
  rw [rotate_two _ _ _ _ _ _ _ (by rw [ncard_tilde_image,n]),roll_two _ _ _ _ n]
  exact T.border_γ e k u

#print axioms rotated

end Bare
end Paint

end
end SCG.GMT
