import SCGDesignRead

/-! Low-arity substitution using labels with optional calls. A label
carrying a call is a socket and contributes a new occurrence of a body. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {A C : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {tag : A → Prop}
namespace Pattern
variable {t s : Pattern A} {k : ℕ} {P Q : A → Prop}

def Each (P : A → Prop) (t : Pattern A) : Prop := ∀ i, P (t.label i)
@[simp] theorem each_atom {a : A} : Each P (atom a) ↔ P a :=
  ⟨fun h => h (),fun h _ => h⟩

@[simp] theorem each_add : Each P (t.add k s) ↔ Each P t ∧ Each P s := by
  constructor
  · intro h
    exact ⟨fun i => h (Sum.inl i),fun i => h (Sum.inr i)⟩
  · rintro ⟨l,r⟩ (i|i)
    · exact l i
    exact r i

theorem Each.imp (h : Each P t) (g : ∀ a, P a → Q a) : Each Q t :=
  fun i => g _ (h i)

end Pattern

open Pattern
structure Grammar (C : Type) (D : Kit X) (tag : A → Prop) where
  mark : Marked D tag
  body : C → Pattern A
  good : ∀ x, Good D (body x)
  pay : A → Option C
  thin : C → Prop
  rank : C → ℕ
  head : ∀ c, tag (body c).head
  clear : ∀ c, pay (body c).head = none
  marked : ∀ a v, pay a = some v → tag a
  smaller : ∀ c, Each (fun a => ∀ v, pay a = some v → rank v < rank c) (body c)

namespace Grammar
variable (B : Grammar C D tag) {x y z : C}

abbrev Calls (c : C) := {i : (B.body c).Pos // ∃ v, B.pay ((B.body c).label i) = some v}

instance (c : C) : Fintype (B.Calls c) := Fintype.ofFinite _

def unfold : Unfolding B.Calls where
  next _ p := p.property.choose
  rank := B.rank
  thin := B.thin
  decrease c p := B.smaller c p.val _ p.property.choose_spec

def design : B.unfold.Design D tag where
  mark := B.mark
  body := B.body
  valid := B.good
  slot _ p := p.val
  separate _ := Subtype.val_injective
  below c := by
    rintro ⟨i,v,h⟩ e
    change i = (B.body c).root at e
    subst i
    have bad := (B.clear c).symm.trans h
    cases bad
  head := B.head
  plug _ p := B.marked _ _ p.property.choose_spec

def Call (x y : C) := ∃ i, B.pay ((B.body x).label i) = some y

theorem called (x : C) (a : B.Calls x) : B.Call x (B.unfold.next x a) :=
  ⟨a.val,a.property.choose_spec⟩

def Compatible (R : C → C → Prop) (a b : A) :=
  ∀ x y, B.pay a = some x → B.pay b = some y → (B.thin x ↔ B.thin y) → R x y

structure Sound (R : C → C → Prop) : Prop where
  read : ∀ x y (p : (B.body x).Pos → (B.body y).Pos), Match D (B.body x) (B.body y) p →
    (∀ i, B.Compatible R ((B.body x).label i) ((B.body y).label (p i))) → R x y
  skip : ∀ x y z, R x z → B.unfold.Jump (B.thin x) y z → (B.thin x ↔ B.thin y) → R x y

variable {B} {R : C → C → Prop}
theorem Sound.reads (w : B.Sound R) : B.design.Reads R := by
  refine ⟨?_,w.skip⟩
  intro x y p m h
  apply w.read x y p m
  intro i v z l k e
  let a : B.Calls x := ⟨i,v,l⟩
  let b : B.Calls y := ⟨p i,z,k⟩
  have u : B.unfold.next x a = v := Option.some.inj (a.property.choose_spec.symm.trans l)
  have t : B.unfold.next y b = z := Option.some.inj (b.property.choose_spec.symm.trans k)
  rw [← u,← t] at e ⊢
  exact h a b rfl e

theorem Sound.graphs (w : B.Sound R) :
    ∃ g : C → Code, ∀ x y, B.thin x → B.thin y → subcubic (g x) (g y) → R x y :=
  Unfolding.Design.realize w.reads

#print axioms Sound.graphs
end Grammar
end
end SCG.Graph
