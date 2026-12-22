import HardyGM.Indexed
import HardySum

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
theorem Priced.sum (lg : Λ ≤ γ) (v : Shown P M γ n) (a : Priced D R γ M c f) (b : Priced E S γ M c g) :
    Priced (D.sum E) (either R S) (fee γ j) M (c+n+j+13) (sumPrice f g) := by
  have w : ∀ i, Priced (Upper.Binary.fam D E i) (Upper.Binary.rel R S i) γ M c (sumWeight f g i) := by
    rintro (_|_)
    · exact a
    exact b
  have u := Priced.indexed lg v w
  rw [Fintype.card_bool] at u
  apply u.rename Upper.Binary.join
  · rintro s (x|x) h <;> exact h
  · rintro s (x|x) h <;> exact le_rfl
  exact fun _ x y _ _ => Upper.Binary.reflect x y

theorem Priced.split (lg : Λ ≤ γ) (v : Shown P M γ n) {U V : Family P A} {p q : A → ℕ}
    (h : Priced U R γ M c p) (k : Priced V R γ M c q) (a : A → Prop)
    (l : ∀ s x, D.on s x → a x → U.on s x ∧ p x+5 ≤ f x)
    (r : ∀ s x, D.on s x → ¬a x → V.on s x ∧ q x+5 ≤ f x) :
    Priced D R (fee γ j) M (c+n+j+13) f := by
  apply (Priced.sum lg v h k).rename (fun x => if a x then Sum.inl x else Sum.inr x)
  · intro s x d
    split
    · exact (l s x d ‹_›).1
    exact (r s x d ‹_›).1
  · intro s x d
    split
    · exact (l s x d ‹_›).2
    exact (r s x d ‹_›).2
  intro s x y _ _ e
  split at e <;> split at e <;> cases e <;> assumption

#print axioms Priced.sum
#print axioms Priced.split

end
end SCG.Hardy
