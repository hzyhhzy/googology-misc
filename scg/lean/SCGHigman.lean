import SCGSum

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

/-- Higman embedding, with no hypotheses on the alphabet needed. -/
inductive Subword (R : A → A → Prop) : List A → List A → Prop
  | nil (m : List A) : Subword R [] m
  | skip {l m : List A} {y : A} : Subword R l m → Subword R l (y::m)
  | cons {l m : List A} {x y : A} : R x y → Subword R l m → Subword R (x::l) (y::m)

theorem Subword.reflect (h : Subword R l m) {f : A → B}
    (r : ∀ x ∈ l, ∀ y ∈ m, R x y → S (f x) (f y)) : Subword S (l.map f) (m.map f) := by
  induction h with
  | nil => exact .nil _
  | skip h ih => exact .skip (ih fun x d y e => r x d y (List.mem_cons_of_mem _ e))
  | cons g h ih =>
    exact .cons (r _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) g)
      (ih fun x d y e => r _ (List.mem_cons_of_mem _ d) _ (List.mem_cons_of_mem _ e))

def Family.words (D : Family P A) : Family P (List A) where
  on s l := ∀ x ∈ l, D.on s x
  grow e h _ m := D.grow e (h _ m)

def tails (D : Family P A) (R : A → A → Prop) : Parts D.words (Subword R) where
  size l := l.length
  part y x := ∃ a, x = a::y
  drop := by rintro _ _ ⟨a,rfl⟩; simp
  on := by
    rintro _ _ _ h ⟨a,rfl⟩ x e
    exact h _ (List.mem_cons_of_mem _ e)
  inherits := by rintro _ _ _ g ⟨a,rfl⟩; exact .skip g

def headTail : List A → Unit ⊕ (A × List A)
  | [] => .inl ()
  | x::l => .inr (x,l)

theorem Fixed.words (h : Fixed D R) : Fixed D.words (Subword R) := by
  apply (tails D R).induction
  intro Q f Y _ k
  have u := (Fixed.finite (allOf Q Unit) Eq (fun _ => rfl)).sum
    ((h.pull f).product (k.fixed))
  apply u.rename (f := headTail)
  · rintro s (_|⟨x,l⟩) e
    · exact trivial
    exact ⟨e.1 _ (List.mem_cons_self ..),e.2 _ ⟨x,rfl⟩⟩
  rintro s (_|⟨x,l⟩) (_|⟨y,m⟩) _ _ e
  · exact .nil _
  · exact .nil _
  · cases e
  cases e with | right a => exact .cons a.1 a.2

#print axioms Fixed.words

end
end SCG.Upper
