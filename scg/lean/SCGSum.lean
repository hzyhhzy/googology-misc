import SCGFiniteRank

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def Family.sum (D : Family P A) (E : Family P B) : Family P (A ⊕ B) where
  on s := Sum.elim (D.on s) (E.on s)
  grow := by
    rintro _ _ (x|x) e
    · exact D.grow e
    exact E.grow e

inductive either (R : A → A → Prop) (S : B → B → Prop) : (A ⊕ B) → (A ⊕ B) → Prop
  | left {x y : A} : R x y → either R S (.inl x) (.inl y)
  | right {x y : B} : S x y → either R S (.inr x) (.inr y)

namespace Binary

def kind (A B : Type) : Bool → Type
  | false => A
  | true => B

def fam (D : Family P A) (E : Family P B) : ∀ b, Family P (kind A B b)
  | false => D
  | true => E

def rel (R : A → A → Prop) (S : B → B → Prop) : ∀ b, kind A B b → kind A B b → Prop
  | false => R
  | true => S

def join : A ⊕ B → Σ b, kind A B b
  | .inl x => ⟨false,x⟩
  | .inr y => ⟨true,y⟩

theorem reflect (x y : A ⊕ B) (h : samePart (rel R S) (join x) (join y)) :
    either R S x y := by
  cases x <;> cases y <;> simp only [join] at h
  · cases h with | comp e => exact .left e
  · cases h
  · cases h
  · cases h with | comp e => exact .right e

end Binary

theorem Fixed.sum (a : Fixed D R) (b : Fixed E S) : Fixed (D.sum E) (either R S) := by
  have c : ∀ i, Fixed (Binary.fam D E i) (Binary.rel R S i) := by
    rintro (_|_)
    · exact a
    exact b
  exact (Fixed.sigma c).rename (f := Binary.join) (by rintro _ (_|_) e <;> exact e)
    (fun _ x y _ _ => Binary.reflect x y)

/-- Two overlapping subfamilies. The memberships must be chosen consistently
for each element, independently of the changing menu. -/
theorem Fixed.split {U V : Family P A} (h : Fixed U R) (k : Fixed V R)
    (p : A → Prop)
    (a : ∀ s x, D.on s x → p x → U.on s x)
    (b : ∀ s x, D.on s x → ¬p x → V.on s x) : Fixed D R := by
  apply (h.sum k).rename (f := fun x => if p x then Sum.inl x else Sum.inr x)
  · intro s x d
    split
    · exact a s x d ‹_›
    exact b s x d ‹_›
  · intro s x y _ _ e
    split at e <;> split at e <;> cases e <;> assumption

#print axioms Fixed.sum

end
end SCG.Upper
