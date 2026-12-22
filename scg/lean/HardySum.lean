import HardySigma
import SCGSum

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

def sumWeight (f : A → ℕ) (g : B → ℕ) : ∀ b, Upper.Binary.kind A B b → ℕ
  | false => f
  | true => g

def sumPrice (f : A → ℕ) (g : B → ℕ) (x : A ⊕ B) := Sum.elim f g x + 5

theorem Tiered.sum (a : Tiered D R M n c f) (b : Tiered E S M n c g) :
    Tiered (D.sum E) (either R S) M (n+j+4) (c+n+j+13) (sumPrice f g) := by
  have w : ∀ i, Tiered (Upper.Binary.fam D E i) (Upper.Binary.rel R S i) M n c (sumWeight f g i) := by
    rintro (_|_)
    · exact a
    exact b
  have u := Tiered.sigma w
  rw [Fintype.card_bool] at u
  apply u.rename Upper.Binary.join
  · rintro s (x|x) h <;> exact h
  · rintro s (x|x) h <;> exact le_rfl
  exact fun _ x y _ _ => Upper.Binary.reflect x y

theorem Tiered.split {U V : Family P A} {p q : A → ℕ}
    (h : Tiered U R M n c p) (k : Tiered V R M n c q) (a : A → Prop)
    (l : ∀ s x, D.on s x → a x → U.on s x ∧ p x+5 ≤ f x)
    (r : ∀ s x, D.on s x → ¬a x → V.on s x ∧ q x+5 ≤ f x) :
    Tiered D R M (n+j+4) (c+n+j+13) f := by
  apply (h.sum k).rename (fun x => if a x then Sum.inl x else Sum.inr x)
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

theorem Tiered.empty (h : ∀ s x, ¬D.on s x) : Tiered D R M n c f := by
  intro s
  refine ⟨0,Ω_pos _,Sized.mk Hull.zero (Short.zero _) ?_⟩
  intro u x e y p
  exact (h u x y).elim

#print axioms Tiered.sum
#print axioms Tiered.split

end
end SCG.Hardy
