import SCGFourBound
import SCGEpsilon

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
theorem lt_cut_ctrl {i : Idx} {n : ℕ} (h : a < ψ 0 (budget (n+1)))
    (l : budget (n+1) < b) : C b i a := by
  apply C.of_lt
  have m : (↑(0:ℕ) : Idx) ≤ i := by
    cases i using WithTop.recTopCoe with
    | top => exact le_top
    | coe u => exact WithTop.coe_le_coe.mpr (Nat.zero_le _)
  rcases m.eq_or_lt with rfl|r
  · exact h.trans_le (psi_mono _ l.le)
  exact h.trans (psi_level r _ _)

theorem fixed_of_bounded (D : Family P A) (h : Bounded R a) (b : a < candidate) :
    Fixed D R := by
  obtain ⟨f,step,root⟩ := h
  obtain ⟨n,lt⟩ := cut_iff.mp b
  have small : ∀ {s l}, Live D R s l → f l ≤ a := by
    intro s l t
    induction l with
    | nil => exact root
    | cons x l ih => exact (step (show Next R (x::l) l from ⟨x,rfl,t.bad.2⟩)).le.trans (ih t.tail)
  refine ⟨n+1,⟨fun _ => f,?_,?_,fun _ _ => le_rfl,?_⟩⟩
  · intro s l h
    exact ((small h).trans_lt b).trans_le ((ψ_small 0 _).le.trans
      (if w : j = 0 then by rw [w] else (level_lt (by omega)).le))
  · intro s l h i θ r _
    exact lt_cut_ctrl ((small h).trans_lt lt) r
  · intro s x l h
    exact step ⟨x,rfl,h.bad.2⟩

theorem fixed_single_iff : Fixed (allOf single A) R ↔ ∃ a < candidate, Bounded R a :=
  ⟨Fixed.strict,fun ⟨_,l,h⟩ => fixed_of_bounded _ h l⟩

theorem fixed_single_cut : Fixed (allOf single A) R ↔ ∃ n, Bounded R (ψ 0 (budget (n+1))) := by
  rw [fixed_single_iff]
  constructor
  · rintro ⟨a,l,h⟩
    obtain ⟨n,k⟩ := cut_iff.mp l
    exact ⟨n,h.mono k.le⟩
  · rintro ⟨n,h⟩
    exact ⟨_,psi_strict budget_visible (budget_lt _),h⟩

theorem exact_iff_finite_cut :
    Exact ↔ ∀ p : ℕ, 5 ≤ p → ∃ n, Bounded (excluded p) (ψ 0 (budget (n+1))) := by
  simp_rw [exact_iff_large_excluded,← fixed_single_cut,fixed_single_iff]

#print axioms fixed_single_iff
#print axioms exact_iff_finite_cut

end
end SCG.Upper
