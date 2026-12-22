import GM.Interval

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Maximum
open Buchholz Upper Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop} {a b c d : O}

def sectionNo (a : O) : ℕ :=
  if l : a < candidate then Nat.find (cut_iff.mp l) else 0

def cut (n : ℕ) : O := ψ 0 (budget (n+1))

theorem before (v : a < candidate) : a < cut (sectionNo a) := by
  rw [sectionNo,dite_eq_left v]
  exact Nat.find_spec (cut_iff.mp v)

theorem earlier_section (v : b < candidate) (l : a < b) : sectionNo a ≤ sectionNo b := by
  rw [sectionNo,dite_eq_left (l.trans v)]
  exact Nat.find_min' _ (l.trans (before v))

variable [IsWellFounded _ (Next R)]

/-- The same map works throughout the entire ordinal. Each block
supplies an upper barrier which cannot embed into any of its own entries.
Every witness in a newer block contains this barrier. -/
theorem whole (r : ∀ x, R x x) (t : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (h : SliceRealization R) (e : mot R = candidate) (x : X) :
    ∃ f, Copy R candidate f := by
  have p (n : ℕ) (y : X) : ∃ z f, Block R y z (cut n) f :=
    interval y h (psi_strict budget_visible (budget_lt _)) e
  choose next g w using p
  let y : ℕ → X := Nat.rec x next
  let f (n : ℕ) := g n (y n)
  have s (n : ℕ) : Block R (y n) (y (n+1)) (cut n) (f n) := w n (y n)
  have up {i j : ℕ} (l : i ≤ j) : R (y i) (y j) := by
    induction l with
    | refl => exact r _
    | step l ih => exact t ih (s _).larger
  refine ⟨fun i => f (sectionNo i) i,?_⟩
  intro i j vi vj v
  change R (f (sectionNo i) i) (f (sectionNo j) j) at v
  apply le_of_not_gt
  intro l
  rcases (earlier_section vi l).eq_or_lt with d|d
  · have u := before vj
    rw [d] at v u
    exact l.not_ge ((s _).copy (before vi) u v)
  exact (s _).below _ (before vj) (t (up d) (t ((s _).above _ (before vi)) v))

#print axioms whole

end Maximum

end
end SCG.GMT
