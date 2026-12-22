import HardyPivot
import HardyRepresent
import SCGHigman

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

/-- The stamp is the source object's size. It is shared by all labels
    arising from that object. No transitivity of the lifted relation is used. -/
abbrev Stamped (A : Type) := ℕ × A

namespace Stamped
variable {v w : A → ℕ} {D' : Family P (Stamped A)} {E' : Family P (Stamped B)}

def rel (R : A → A → Prop) : Stamped A → Stamped A → Prop :=
  Records (fun x y => R x.2 y.2) Prod.fst

theorem value {x y : Stamped A} (h : rel R x y) (l : x.1 < y.1) : R x.2 y.2 :=
  h.resolve_right (Nat.not_le_of_lt l)

theorem intro {x y : Stamped A} (h : x.1 < y.1 → R x.2 y.2) : rel R x y := by
  rcases Nat.lt_or_ge x.1 y.1 with l|l
  · exact .inl (h l)
  exact .inr l

def lift (D : Family P A) (p : ℕ → A → Prop) : Family P (Stamped A) where
  on s x := D.on s x.2 ∧ p x.1 x.2
  grow m u := ⟨D.grow m u.1,u.2⟩

def parts (U : Parts D R) (p : ℕ → A → Prop)
    (h : ∀ t x y, p t x → U.part y x → p t y) :
    Parts (lift D p) (rel R) := by
  refine ⟨fun x => U.size x.2,fun y x => y.1 = x.1 ∧ U.part y.2 x.2,
    fun v => U.drop v.2,?_,?_⟩
  · rintro _ ⟨a,x⟩ ⟨b,y⟩ ⟨k,m⟩ ⟨e,l⟩
    change b = a at e
    subst b
    exact ⟨U.on k l,h _ _ _ m l⟩
  intro x y z m v
  exact intro (fun l => U.inherits (value m (v.1.symm ▸ l)) v.2)

def push (f : A → B) (x : Stamped A) : Stamped B := (x.1,f x.2)
def zip (x : Stamped (A × B)) : Stamped A × Stamped B := ((x.1,x.2.1),(x.1,x.2.2))
def split (x : Stamped (A ⊕ B)) : (Stamped A) ⊕ (Stamped B) :=
  Sum.map (Prod.mk x.1) (Prod.mk x.1) x.2

theorem paired (x y : Stamped (A × B)) (h : both (rel R) (rel S) (zip x) (zip y)) :
    rel (both R S) x y :=
  intro (fun l => ⟨value h.1 l,value h.2 l⟩)

theorem added (x y : Stamped (A ⊕ B)) (h : either (rel R) (rel S) (split x) (split y)) :
    rel (either R S) x y := by
  apply intro
  intro l
  rcases x with ⟨_,_|_⟩ <;> rcases y with ⟨_,_|_⟩ <;> cases h
  · rename_i h;exact .left (value h l)
  rename_i h;exact .right (value h l)

def word (x : Stamped (List A)) := x.2.map (Prod.mk x.1)

theorem words (x y : Stamped (List A)) (h : Subword (rel R) (word x) (word y)) :
    rel (Subword R) x y := by
  apply intro
  intro l
  have u := h.reflect (f := Prod.snd) (S := R) (by
    intro a i b j r
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp j
    exact value r l)
  simpa [word,Function.comp_def] using u

end Stamped
open Stamped

theorem Priced.stamp {p : ℕ → A → Prop} {v : Stamped A → ℕ}
    (u : Priced D R γ M d f) (w : ∀ t x, p t x → f x ≤ v (t,x)) :
    Priced (lift D p) (rel R) γ M d v :=
  u.rename Prod.snd (fun _ _ e => e.1) (fun _ _ e => w _ _ e.2)
    (fun _ _ _ _ _ e => Or.inl e)

theorem Priced.records {w : A → ℕ} {D' : Family P (Stamped A)} {v : Stamped A → ℕ}
    (u : Priced D' (rel R) γ M d v) (h : ∀ s x, D.on s x → D'.on s (w x,x))
    (t : ∀ s x, D.on s x → v (w x,x) ≤ f x) :
    Priced D (Records R w) γ M d f :=
  u.rename (fun x => (w x,x)) h t (fun _ _ _ _ _ e => e)

#print axioms Stamped.words
#print axioms Priced.records

end
end SCG.Hardy
