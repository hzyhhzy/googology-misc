import SCGLayers

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
namespace Layers
variable {T : Layers A} {r q K : ℕ} {Z Y W : Family P A}

def Holds (T : Layers A) (R : A → A → Prop) (r : ℕ) : Prop :=
  ∀ j : ℕ, j < r → ∀ {P : Frame j} (Z : Family P A), Fixed Z R → Fixed (T.front r Z) R

theorem Holds.exactAt (ih : T.Holds R (r+1)) (g : T.gap R) (h : T.Local R K)
    (l : 0 < r) (b : r ≤ K) (k : j < r) (z : Fixed Z R) : Fixed (T.exactAt r Z) R := by
  apply (parts (T := T) (R := R) g r Z).induction
  intro Q f Y _ y
  let low := Family.merge (fun x => T.level x = r) Y (Z.pull f)
  have lo : Fixed low R := Fixed.merge _ y.fixed (z.pull f)
  let high := T.front (r+1) low
  have hi : Fixed high R := ih _ (Nat.succ_lt_succ k) low lo
  let W := Family.merge (fun x => T.level x ≤ r) low high
  have w : Fixed W R := Fixed.merge _ lo hi
  refine h r l b k _ W Y w y (fun _ _ a => a.1.2) ?_ ?_
  · intro s x a u e
    rcases lt_trichotomy (T.level u) r with d|d|d
    · exact Family.merge_left d.le (Family.merge_right d.ne (a.1.1.2 u (.one e) d))
    · exact Family.merge_left d.le (Family.merge_left d (a.2 u ⟨.one e,a.1.2,d⟩))
    refine Family.merge_right (not_le.mpr d) ?_
    refine ⟨d,?_⟩
    intro v p i
    have path : T.Path r x v := .more e d.le (p.mono (Nat.le_succ _))
    rcases (Nat.le_of_lt_succ i).eq_or_lt with eq|lt
    · exact Family.merge_left eq (a.2 v ⟨path,a.1.2,eq⟩)
    exact Family.merge_right lt.ne (a.1.1.2 v path lt)
  · intro s x a u e d
    exact a.2 u ⟨.one e,a.1.2,d⟩

theorem Holds.lower (ih : T.Holds R (r+1)) (g : T.gap R) (h : T.Local R K)
    (l : 0 < r) (b : r ≤ K) : T.Holds R r := by
  intro j k P Z z
  have c := ih.exactAt g h l b k z
  let low := Family.merge (fun x => T.level x = r) (T.exactAt r Z) Z
  have f : Fixed low R := Fixed.merge _ c z
  have u := ih _ (k.trans (Nat.lt_succ_self _)) low f
  refine Fixed.split c u (fun x => T.level x = r) (fun _ _ d e => ⟨d,e⟩) ?_
  intro s x a d
  refine ⟨lt_of_le_of_ne a.1 (Ne.symm d),?_⟩
  intro y p v
  have path := p.mono (Nat.le_succ r)
  rcases (Nat.le_of_lt_succ v).eq_or_lt with eq|lt
  · exact Family.merge_left eq ⟨⟨eq.ge,fun _ q i => a.2 _ (path.trans eq.ge q) i⟩,eq⟩
  exact Family.merge_right lt.ne (a.2 y path lt)

theorem holds (g : T.gap R) (h : T.Local R K) (bounded : ∀ x, T.level x ≤ K)
    (r : ℕ) (l : 0 < r) : T.Holds R r := by
  by_cases b : r ≤ K
  · exact (holds g h bounded (r+1) (by omega)).lower g h l b
  intro _ _ _ _ _
  exact Fixed.vacuous _ fun _ x a => b (a.1.trans (bounded x))
termination_by K + 1 - r

def empty (P : Frame j) (A : Type) : Family P A :=
  ⟨fun _ _ => False,fun _ h => h⟩

theorem fixed (g : T.gap R) (h : T.Local R K) (bounded : ∀ x, T.level x ≤ K)
    (pos : ∀ x, 0 < T.level x) : Fixed (allOf single A) R := by
  have e : Fixed (empty single A) R := Fixed.vacuous _ fun _ _ u => u
  exact (holds (T := T) (R := R) g h bounded 1 (by decide) 0 (by decide) _ e).sub
    (fun _ x _ => ⟨pos x,fun y _ l => ((pos y).not_ge (Nat.lt_one_iff.mp l).le).elim⟩)

#print axioms fixed

end Layers

end
end SCG.Upper
