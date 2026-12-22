import SCGHigman

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

def Family.subset (D : Family P A) (p : A → Prop) : Family P A :=
  ⟨fun s x => D.on s x ∧ p x,fun e h => ⟨D.grow e h.1,h.2⟩⟩

theorem Fixed.sub {U : Family P A} (h : Fixed U R) (k : ∀ s x, D.on s x → U.on s x) :
    Fixed D R :=
  h.rename (f := id) k (fun _ _ _ _ _ d => d)

def Family.merge (p : A → Prop) (Y Z : Family P A) : Family P A where
  on s x := (p x → Y.on s x) ∧ (¬p x → Z.on s x)
  grow e h := ⟨fun q => Y.grow e (h.1 q),fun q => Z.grow e (h.2 q)⟩

theorem Family.merge_left {Y Z : Family P A} {p : A → Prop} (a : p x) (b : Y.on s x) :
    (Family.merge p Y Z).on s x := ⟨fun _ => b,fun e => (e a).elim⟩

theorem Family.merge_right {Y Z : Family P A} {p : A → Prop} (a : ¬p x) (b : Z.on s x) :
    (Family.merge p Y Z).on s x := ⟨fun e => (a e).elim,fun _ => b⟩

theorem Fixed.merge {Y Z : Family P A} (p : A → Prop) (h : Fixed Y R) (k : Fixed Z R) :
    Fixed (Family.merge p Y Z) R :=
  Fixed.split h k p (fun _ _ e => e.1) (fun _ _ e => e.2)

theorem Fixed.vacuous (R : A → A → Prop) (h : ∀ s x, ¬D.on s x) : Fixed D R :=
  (Fixed.finite (allOf P Unit) Eq (fun _ => rfl)).rename (f := fun _ => ())
    (fun _ _ _ => trivial) (fun _ _ _ e => (h _ _ e).elim)

structure Layers (A : Type) where
  level : A → ℕ
  size : A → ℕ
  edge : A → A → Prop
  drop : ∀ {x y}, edge x y → size y < size x

namespace Layers

variable {T : Layers A} {r q K : ℕ} {Z Y W : Family P A}

/-- Only the intermediate nodes are subject to the threshold. -/
inductive Path (T : Layers A) (r : ℕ) : A → A → Prop
  | one {x y : A} : T.edge x y → Path T r x y
  | more {x y z : A} : T.edge x y → r ≤ T.level y → Path T r y z → Path T r x z

theorem Path.drop (h : T.Path r x y) : T.size y < T.size x := by
  induction h with
  | one e => exact T.drop e
  | more e _ _ ih => exact ih.trans (T.drop e)

theorem Path.mono (h : T.Path r x y) (l : q ≤ r) : T.Path q x y := by
  induction h with
  | one e => exact .one e
  | more e d _ ih => exact .more e (l.trans d) ih

theorem Path.trans (h : T.Path r x y) (e : r ≤ T.level y) (k : T.Path r y z) :
    T.Path r x z := by
  induction h with
  | one a => exact .more a e k
  | more a b _ ih => exact .more a b (ih e k)

def gap (T : Layers A) (R : A → A → Prop) :=
  ∀ {x y z}, T.Path (T.level x) x y → T.level y = T.level x → R z y → R z x

def front (T : Layers A) (r : ℕ) (Z : Family P A) : Family P A where
  on s x := r ≤ T.level x ∧ ∀ y, T.Path r x y → T.level y < r → Z.on s y
  grow e a := ⟨a.1,fun y h k => Z.grow e (a.2 y h k)⟩

def exactAt (T : Layers A) (r : ℕ) (Z : Family P A) :=
  (T.front r Z).subset (fun x => T.level x = r)

def parts (h : T.gap R) (r : ℕ) (Z : Family P A) : Parts (T.exactAt r Z) R where
  part y x := T.Path r x y ∧ T.level x = r ∧ T.level y = r
  size := T.size
  drop e := e.1.drop
  on a e := ⟨⟨e.2.2.ge,fun _ f d => a.1.2 _ (e.1.trans e.2.2.ge f) d⟩,e.2.2⟩
  inherits := by
    rintro x y z d ⟨p,e,l⟩
    exact h (x := x) (by rw [e]; exact p) (l.trans e.symm) d

/-- A local transfer theorem may use a separate light bound for same-level children. -/
def Local (T : Layers A) (R : A → A → Prop) (K : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ K → ∀ {j : ℕ}, j ≤ r → ∀ {P : Frame j} (D W Y : Family P A),
    Fixed W R → Light Y R → (∀ s x, D.on s x → T.level x = r) →
    (∀ s x, D.on s x → ∀ y, T.edge x y → W.on s y) →
    (∀ s x, D.on s x → ∀ y, T.edge x y → T.level y = r → Y.on s y) → Fixed D R

end Layers

end
end SCG.Upper
