import SCGLayerInduction

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}
def Base.same (P : Frame j) : Base P P :=
  ⟨id,le_rfl,fun x => x,fun _ => Set.Subset.rfl⟩

def Base.thenBase {t : ℕ} {U : Frame t} (f : Base P Q) (g : Base Q U) : Base P U :=
  ⟨fun s => f.atP (g.atP s),f.le.trans g.le,fun a => f.mono (g.mono a),
    fun s => (f.names _).trans (g.names s)⟩

namespace Layers
variable {T : Layers A} {r q K : ℕ} {Z Y W : Family Q A}

/-- An initial family inherited by all nodes of each decomposition. -/
def Closed (T : Layers A) (D : Family P A) :=
  ∀ ⦃s x y⦄, D.on s x → T.edge x y → D.on s y

theorem Closed.path (c : T.Closed D) (a : D.on s x) (e : T.Path r x y) : D.on s y := by
  induction e with
  | one e => exact c a e
  | more e _ _ ih => exact ih (c a e)

def sectionAt (T : Layers A) (D : Family P A) (f : Base P Q)
    (r : ℕ) (Z : Family Q A) : Family Q A where
  on s x := D.on (f.atP s) x ∧ (T.front r Z).on s x
  grow h v := ⟨D.grow (f.mono h) v.1, (T.front r Z).grow h v.2⟩

def stratum (T : Layers A) (D : Family P A) (f : Base P Q) (r : ℕ) (Z : Family Q A) :=
  (T.sectionAt D f r Z).subset (fun x => T.level x = r)

def relParts (g : T.gap R) (c : T.Closed D) (f : Base P Q) (r : ℕ) (Z : Family Q A) :
    Parts (T.stratum D f r Z) R where
  part y x := T.Path r x y ∧ T.level x = r ∧ T.level y = r
  size := T.size
  drop e := e.1.drop
  on a e := ⟨⟨c.path a.1.1 e.1, e.2.2.ge,fun _ h d =>
    a.1.2.2 _ (e.1.trans e.2.2.ge h) d⟩,e.2.2⟩
  inherits := by
    rintro x y z d ⟨p,e,l⟩
    exact g (x := x) (by rw [e]; exact p) (l.trans e.symm) d

/-- Relative form of the one-step principle. The initial labels are
still supplied by the original frame, even deep in the induction. -/
def Relative (T : Layers A) (D : Family P A) (R : A → A → Prop) (K : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {k : ℕ}, k ≤ j+r → ∀ {Q : Frame k} (f : Base P Q)
    (U W Y : Family Q A), Fixed W R → Light Y R →
    (∀ s x, U.on s x → D.on (f.atP s) x) →
    (∀ s x, U.on s x → T.level x = r) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → W.on s y) →
    (∀ s x, U.on s x → ∀ y, T.edge x y → T.level y = r → Y.on s y) → Fixed U R

def HoldsOver (T : Layers A) (D : Family P A) (R : A → A → Prop) (r : ℕ) : Prop :=
  ∀ k : ℕ, k < j+r → ∀ {Q : Frame k} (f : Base P Q) (Z : Family Q A), Fixed Z R →
    Fixed (T.sectionAt D f r Z) R

theorem HoldsOver.stratum (ih : T.HoldsOver D R (r+1)) (g : T.gap R) (c : T.Closed D)
    (h : T.Relative D R K) (l : 0 < r) (b : r ≤ K) (i : k < j+r) (f : Base P Q)
    (z : Fixed Z R) : Fixed (T.stratum D f r Z) R := by
  apply (relParts (T := T) (R := R) g c f r Z).induction
  intro V u Y _ y
  let low := Family.merge (fun x => T.level x = r) Y (Z.pull u)
  have lo : Fixed low R := Fixed.merge _ y.fixed (z.pull u)
  let high := T.sectionAt D (f.thenBase u) (r+1) low
  have hi : Fixed high R := ih _ (by omega) (f.thenBase u) low lo
  let W := Family.merge (fun x => T.level x ≤ r) low high
  have w : Fixed W R := Fixed.merge _ lo hi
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

theorem HoldsOver.lower (ih : T.HoldsOver D R (r+1)) (g : T.gap R) (c : T.Closed D)
    (h : T.Relative D R K) (l : 0 < r) (b : r ≤ K) : T.HoldsOver D R r := by
  intro k i Q f Z z
  have d := ih.stratum g c h l b i f z
  let low := Family.merge (fun x => T.level x = r) (T.stratum D f r Z) Z
  have w : Fixed low R := Fixed.merge _ d z
  have u := ih k (by omega) f low w
  refine Fixed.split d u (fun x => T.level x = r) (fun _ _ v e => ⟨v,e⟩) ?_
  intro s x a m
  refine ⟨a.1,lt_of_le_of_ne a.2.1 (Ne.symm m),?_⟩
  intro y p v
  have path := p.mono (Nat.le_succ r)
  rcases (Nat.le_of_lt_succ v).eq_or_lt with eq|lt
  · exact Family.merge_left eq ⟨⟨c.path a.1 path,eq.ge,fun _ q i =>
      a.2.2 _ (path.trans eq.ge q) i⟩,eq⟩
  exact Family.merge_right lt.ne (a.2.2 y path lt)

theorem over (g : T.gap R) (c : T.Closed D) (h : T.Relative D R K)
    (bounded : ∀ x, T.level x ≤ K) (r : ℕ) (l : 0 < r) : T.HoldsOver D R r := by
  by_cases b : r ≤ K
  · exact (over g c h bounded (r+1) (by omega)).lower g c h l b
  intro _ _ _ _ _ _
  exact Fixed.vacuous _ fun _ x a => b (a.2.1.trans (bounded x))
termination_by K + 1 - r

theorem fixedOver (g : T.gap R) (c : T.Closed D) (h : T.Relative D R K)
    (bounded : ∀ x, T.level x ≤ K) (pos : ∀ x, 0 < T.level x) : Fixed D R := by
  have e : Fixed (empty P A) R := Fixed.vacuous _ fun _ _ u => u
  exact (over (T := T) (R := R) g c h bounded 1 (by decide) j (by omega) (Base.same P) _ e).sub
    (fun _ x a => ⟨a,pos x,fun y _ l => ((pos y).not_ge (Nat.lt_one_iff.mp l).le).elim⟩)

#print axioms fixedOver

end Layers

end
end SCG.Upper
