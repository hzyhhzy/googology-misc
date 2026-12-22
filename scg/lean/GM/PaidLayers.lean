import GM.Paid

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}

namespace Layers
variable {T : Layers A} {r q K : ℕ} {Z Y W : Family Q A}

def LocalCost (T : Layers A) (b0 : Charge) (D : Family P A) (R : A → A → Prop) (K : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (f : Base P Q)
    (U W Y : Family Q A), Paid b0 W R → Light Y R →
    (∀ s x, U.on s x → D.on (f.atP s) x) →
    (∀ s x, U.on s x → T.level x = r) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → T.level y = r → Y.on s y) → Paid b0 U R

def PaidOver (T : Layers A) (b0 : Charge) (D : Family P A) (R : A → A → Prop) (r : ℕ) : Prop :=
  ∀ k : ℕ, k < j+r → ∀ {Q : Frame k} (f : Base P Q) (Z : Family Q A), Paid b0 Z R →
    Paid b0 (T.sectionAt D f r Z) R

theorem PaidOver.stratum (ih : T.PaidOver b0 D R (r+1)) (g : T.gap R) (c : T.Closed D)
    (h : T.LocalCost b0 D R K) (l : 0 < r) (b : r ≤ K) (i : k < j+r) (f : Base P Q)
    (z : Paid b0 Z R) : Paid b0 (T.stratum D f r Z) R := by
  apply (relParts (T := T) (R := R) g c f r Z).under z.vis
  intro V u Y _ y
  let low := Family.merge (fun x => T.level x = r) Y (Z.pull u)
  have lo : Paid b0 low R := Paid.merge _ (y.paid (z.vis.pull u)) (z.pull u)
  let high := T.sectionAt D (f.thenBase u) (r+1) low
  have hi : Paid b0 high R := ih _ (by omega) (f.thenBase u) low lo
  let W := Family.merge (fun x => T.level x ≤ r) low high
  have w : Paid b0 W R := Paid.merge _ lo hi
  refine h r l b i (f.thenBase u) _ W Y w y (fun _ _ a => a.1.1.1)
    (fun _ _ a => a.1.2) ?_ ?_
  · intro s x a v e
    rcases lt_trichotomy (T.level v) r with d|d|d
    · exact Family.merge_left d.le (Family.merge_right d.ne (a.1.1.2.2 v (.one e) d))
    · exact Family.merge_left d.le (Family.merge_left d (a.2 v ⟨.one e,a.1.2,d⟩))
    refine Family.merge_right (not_le.mpr d) ⟨c a.1.1.1 e,d,?_⟩
    intro t p m
    have path : T.Path r x t := .more e d.le (p.mono (Nat.le_succ _))
    rcases (Nat.le_of_lt_succ m).eq_or_lt with eq|lt
    · exact Family.merge_left eq (a.2 t ⟨path,a.1.2,eq⟩)
    exact Family.merge_right lt.ne (a.1.1.2.2 t path lt)
  · intro s x a v e d
    exact a.2 v ⟨.one e,a.1.2,d⟩

theorem PaidOver.lower (ih : T.PaidOver b0 D R (r+1)) (g : T.gap R) (c : T.Closed D)
    (h : T.LocalCost b0 D R K) (l : 0 < r) (b : r ≤ K) : T.PaidOver b0 D R r := by
  intro k i Q f Z z
  have d := ih.stratum g c h l b i f z
  let low := Family.merge (fun x => T.level x = r) (T.stratum D f r Z) Z
  have w : Paid b0 low R := Paid.merge _ d z
  have u := ih k (by omega) f low w
  refine Paid.split d u (fun x => T.level x = r) (fun _ _ v e => ⟨v,e⟩) ?_
  intro s x a m
  refine ⟨a.1,lt_of_le_of_ne a.2.1 (Ne.symm m),?_⟩
  intro y p v
  have path := p.mono (Nat.le_succ r)
  rcases (Nat.le_of_lt_succ v).eq_or_lt with eq|lt
  · exact Family.merge_left eq ⟨⟨c.path a.1 path,eq.ge,fun _ q i =>
      a.2.2 _ (path.trans eq.ge q) i⟩,eq⟩
  exact Family.merge_right lt.ne (a.2.2 y path lt)

theorem pricedOver (g : T.gap R) (c : T.Closed D) (h : T.LocalCost b0 D R K)
    (bounded : ∀ x, T.level x ≤ K) (r : ℕ) (l : 0 < r) : T.PaidOver b0 D R r := by
  by_cases b : r ≤ K
  · exact (pricedOver g c h bounded (r+1) (by omega)).lower g c h l b
  intro _ _ _ _ _ q
  exact Paid.vacuous q.vis _ fun _ x a => b (a.2.1.trans (bounded x))
termination_by K + 1 - r

theorem charged (v : Visible b0 P) (g : T.gap R) (c : T.Closed D) (h : T.LocalCost b0 D R K)
    (bounded : ∀ x, T.level x ≤ K) (pos : ∀ x, 0 < T.level x) : Paid b0 D R := by
  have e : Paid b0 (empty P A) R := Paid.vacuous v _ fun _ _ u => u
  exact (pricedOver (T := T) (R := R) g c h bounded 1 (by decide) j (by omega) (Base.same P) _ e).sub
    (fun _ x a => ⟨a,pos x,fun y _ l => ((pos y).not_ge (Nat.lt_one_iff.mp l).le).elim⟩)

#print axioms charged
end Layers

end
end SCG.Upper
