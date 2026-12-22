import HardyGM.Posting
import HardyGM.Words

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

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

variable {w : Lane}

theorem Posted.finite [Fintype A] (v : Shown P M w.start c) (l : j ≤ w.top)
    (size : Fintype.card A ≤ c) (D : Family P A) (R : A → A → Prop)
    (h : ∀ x, R x x) : Posted w c D R M (i+1) (fun _ => 4) := by
  have p := Billing.next (Priced.discrete (w.largeAt i) (w.shown v i) D R h) l
  have k := w.setup_next c i l
  have t : c ≤ w.setup c i := (Nat.le_add_right c _).trans <|
    (show c+(w.top+32+i) ≤ w.setup c i from by
      unfold Lane.setup
      rw [Nat.pow_two]
      exact le_trans (by omega : c+(w.top+32+i) ≤ c+w.top+32+i)
        (Nat.le_mul_of_pos_right _ (by omega)))
  exact p.enlarge le_rfl (by omega)

theorem Posted.sum (v : Shown P M w.start c) (l : j ≤ w.top)
    (x : Posted w c D R M i f) (y : Posted w c E S M i g) :
    Posted w c (D.sum E) (either R S) M (i+1) (sumPrice f g) := by
  have z := Priced.sum (w.largeAt i) (w.shown v i) x y
  have k := w.setup_next c i l
  exact (Billing.next z l).enlarge le_rfl (by omega)

theorem Posted.words (v : Shown P M w.start c) (l : j+1 ≤ w.top) (p : 1 ≤ c)
    (a : Posted w c D R M i f) :
    Posted w c D.words (Subword R) M (i+3) (wordPrice f) := by
  refine Posted.minimal v (by omega) ?_ (word_gap f)
  intro Q q Y N m _ _ h _
  have v' := v.pull q m
  have b := Posted.product v' l (a.pull q m) (h.posted w c i)
  have u := Posted.finite (i := i) v' l (show Fintype.card Unit ≤ c by simpa)
    (allOf Q Unit) Eq (fun _ => rfl)
  apply (Posted.sum v' l u b).rename headTail
  · rintro s (_|⟨x,l⟩) e
    · exact trivial
    exact ⟨e.1 _ (List.mem_cons_self ..),e.2 _ ⟨x,rfl⟩⟩
  · exact fun _ _ _ => le_rfl
  rintro s (_|⟨x,l⟩) (_|⟨y,m⟩) _ _ e
  · exact .nil _
  · exact .nil _
  · cases e
  cases e with | right a => exact .cons a.1 a.2

#print axioms Posted.finite
#print axioms Posted.words

end
end SCG.Hardy
