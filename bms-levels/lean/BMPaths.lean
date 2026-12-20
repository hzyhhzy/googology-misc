import BMTwoSlots
/-!
Finite chains of elementary substitutions. Strict bounds at the right
endpoint are propagated backwards through the chain.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V : Table h}

abbrev Rel (h : Nat) := Table h → Table h → Prop

inductive Path (E : Rel h) : Rel h
| one {P Q : Table h} : E P Q → Path E P Q
| trans {P U Q : Table h} : Path E P U → Path E U Q → Path E P Q

variable {E F : Rel h}

theorem Path.map (p : Path E P Q) (f : Table h → Table h)
    (step : ∀ X Y, E X Y → Path F (f X) (f Y)) : Path F (f P) (f Q) := by
  induction p with
  | one a => exact step _ _ a
  | trans _ _ p q => exact .trans p q

theorem Path.map_right (p : Path E P Q) (f : Table h → Table h)
    (J : Table h → Prop) (hq : J Q)
    (step : ∀ X Y, E X Y → J Y → J X ∧ Path F (f X) (f Y)) :
    J P ∧ Path F (f P) (f Q) := by
  induction p with
  | one a => exact step _ _ a hq
  | trans _ _ p q =>
    obtain ⟨m,n⟩ := q hq
    obtain ⟨b,c⟩ := p m
    exact ⟨b,.trans c n⟩

theorem Path.pump (p : Path E P Q) (J : Table h → Prop) (hq : J Q)
    (adv : ∀ X, J X → J X.turn)
    (step : ∀ X Y, E X Y → J Y → J X ∧ Path E X.turn Y.turn)
    (k : Nat) : Path E (P.pump k) (Q.pump k) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    have hg : J (Q.pump k) := by
      clear ih
      induction k with
      | zero => exact hq
      | succ _ ih => exact adv _ ih
    exact (ih.map_right turn J hg step).2

variable [R : Rank h]

theorem Path.rank (p : Path E P Q) (step : ∀ X Y, E X Y → X ≼ʳ Y) : P ≼ʳ Q := by
  induction p with
  | one a => exact step _ _ a
  | trans _ _ p q => exact p.trans q

theorem Path.bound (p : Path E P Q) (f : Table h → Table h) (lt : f Q ≺ʳ V)
    (step : ∀ X Y, E X Y → f Y ≺ʳ V → f X ≼ʳ f Y) : f P ≺ʳ V := by
  induction p with
  | one a => exact (step _ _ a lt).thenBelow lt
  | trans _ _ p q => exact p (q lt)

theorem Live.pump_eq (hl : P.Live) (k : Nat) : P.pump k ≈ʳ P := by
  constructor
  · apply Weak.of_terms
    intro n _
    rw [hl.expand_add]
    exact expand_below hl.npos _
  apply Weak.of_terms
  intro n _
  have d := (P.expand_desc_expand (by omega : n ≤ k+n)).weak
  rw [← hl.expand_add] at d
  exact d.thenBelow (expand_below (hl.pump k).npos _)

theorem Live.turn_eq (hl : P.Live) : P.turn ≈ʳ P := hl.pump_eq 1

end BM.Table
