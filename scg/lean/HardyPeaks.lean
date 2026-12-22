import HardyPivot

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {w : A → ℕ} {C : ℕ → ℕ}

namespace Peaks
def billAt (w : A → ℕ) (C : ℕ → ℕ) (f : A → ℕ) (x : A) := f x + 3*(C (w x)+1)+2

theorem carry (B : BallBound R w C) (large : Λ ≤ γ) (vis : Hull Λ ∅ γ)
    {s : P.Pt} {l m : List A} {d e n : ℕ} {a : O}
    (h : Sized D (Records R w) γ M f s m a d) (v : a < κo (j+1))
    (bound : Short d (γ+1)) (dim : j+2 ≤ d)
    (u : Bad R l) (t : m ⊆ l) (r : ∀ x ∈ l, w x ≤ n)
    (q : d+3*((C n-l.length)+1)+2 ≤ e) :
    Sized D R (fee γ j) M (billAt w C f) s l (pivot j γ a (C n-l.length)) e := by
  have sc := pivot_scale h.name v large vis
  refine Sized.mk (sc.entry _).bound
    ((Short.openAt sc h.size bound dim _).2.more q) ?_
  intro s' x h' d' fr
  have u' : Bad R (x::l) := ⟨u,fr⟩
  let e' := max e (M s')+billAt w C f x
  by_cases hx : n < w x
  · have fr' : Fresh (Records R w) m x := fun y hy g =>
      g.elim (fr _ (t hy)) ((lt_of_le_of_lt (r _ (t hy)) hx).not_ge)
    obtain ⟨b,ba,z⟩ := h.step h' d' fr'
    have vb := ba.trans v
    have r' : ∀ y ∈ x::l, w y ≤ w x := by
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · rw [e]
      exact (r y e).trans hx.le
    have dd : d ≤ max d (M s') + f x := by omega
    have q' : (max d (M s') + f x) + 3*(C (w x) - (x::l).length+1)+2 ≤ e' := by
      unfold e' billAt
      omega
    have hs := pivot_scale z.name vb large vis
    refine ⟨_,pivot_lower hs ba _ _,carry B large vis z vb (bound.more dd)
      (dim.trans dd) u' ?_ r' q'⟩
    exact List.cons_subset_cons _ t
  · have r' : ∀ y ∈ x::l, w y ≤ n := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact Nat.le_of_not_gt hx
      exact r y h
    have hn := B _ _ u' r'
    have l' : C n-(x::l).length < C n-l.length := by simp only [List.length_cons] at *; omega
    have t' : m ⊆ x::l := fun _ j => List.mem_cons_of_mem _ (t j)
    have q' : d+3*((C n-(x::l).length)+1)+2 ≤ e' := by unfold e';omega
    refine ⟨_,pivot_smaller sc l',carry B large vis (h.grow h') v bound dim u' t' r' q'⟩
termination_by pivot j γ a (C n-l.length)
decreasing_by
  · exact pivot_lower hs ba _ _
  · exact pivot_smaller sc l'

end Peaks
#print axioms Peaks.carry

end
end SCG.Hardy
