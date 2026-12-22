import HardyGM.Multichoice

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

variable {w : Lane} {J : Type} {T : J → A → A → Prop}
  {Q₀ : A → A → Prop} {time : A → ℕ}

theorem Posted.meet (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Posted w c D Q₀ M i f)
    (q : ∀ u, Posted w c D (Records (T u) time) M i f) (s : Finset J) :
    Posted w c D (Records (fun x y => Q₀ x y ∧ ∀ u ∈ s, T u x y) time)
      M (i+s.card) (fun x => f x+8*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Nat.add_zero]
    exact p.rename id (fun _ _ e => e) (fun _ _ _ => Nat.le_add_right ..)
      (fun _ _ _ _ _ e => .inl ⟨e,by simp⟩)
  | @insert u s d ih =>
    rw [Finset.card_insert_of_notMem d,← Nat.add_assoc]
    have a := Posted.product v l ih (Posted.up (q u) (Nat.le_add_right i s.card))
    refine a.rename (fun x => (x,x)) (fun _ _ e => ⟨e,e⟩) ?_ ?_
    · intro r x _
      change max (f x+8*s.card) (f x)+8 ≤ f x+8*(s.card+1)
      omega
    rintro r x y _ _ ⟨g,h⟩
    rcases Nat.lt_or_ge (time x) (time y) with e|e
    · obtain ⟨b,g⟩ := g.resolve_right (Nat.not_le_of_lt e)
      refine .inl ⟨b,?_⟩
      intro w m
      rcases Finset.mem_insert.mp m with rfl|z
      · exact h.resolve_right (Nat.not_le_of_lt e)
      exact g w z
    exact .inr e

theorem Posted.meet_all [Finite J] (v : Shown P M w.start c) (l : j ≤ w.top)
    (p : Posted w c D Q₀ M i f)
    (q : ∀ u, Posted w c D (Records (T u) time) M i f) (h : Nat.card J ≤ n)
    (r : ∀ x y, Q₀ x y → (∀ u, T u x y) → R x y) :
    Posted w c D (Records R time) M (i+n) (fun x => f x+8*n) := by
  let _ := Fintype.ofFinite J
  have a : (Finset.univ : Finset J).card ≤ n := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    exact h
  refine (Posted.up (Posted.meet v l p q Finset.univ) (Nat.add_le_add_left a i)).rename id
    (fun _ _ e => e) ?_ ?_
  · exact fun _ _ _ => Nat.add_le_add_left (Nat.mul_le_mul_left 8 a) _
  exact fun _ _ _ _ _ u => Or.imp (fun g => r _ _ g.1 (fun t => g.2 t (Finset.mem_univ _))) id u

#print axioms Posted.meet_all
end
end SCG.Hardy
