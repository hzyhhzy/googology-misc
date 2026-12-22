import SCGBelow
import SCGGateBuild

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)]
namespace Unfolding
variable {T : Unfolding E} {x y z : C}
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {tag : A → Prop}
open Pattern

/-- Paths in the transition system that a source can skip. A bridge is
allowed precisely when the starting source link is itself a bridge. -/
inductive Jump (T : Unfolding E) (allow : Prop) (x : C) : C → Prop where
  | refl : Jump T allow x x
  | step {y : C} : Jump T allow x y → (a : E y) →
      (T.thin (T.next y a) → allow) → Jump T allow x (T.next y a)

theorem Below.jump {p q : T.Pos x} {allow : Prop} (h : Below p q)
    (k : ∀ i (a : E i.1), ¬ Below (child i a) p → Below (child i a) q →
      T.thin (T.next i.1 a) → allow) : T.Jump allow p.1 q.1 := by
  induction h with
  | refl => exact .refl
  | @step u h b ih =>
    refine Jump.step (ih (fun i a m n => k i a m (n.step b))) b ?_
    exact k _ b (fun e => Below.not_self (e.trans h)) .refl

theorem Below.all {p q : T.Pos x} (h : Below p q) : T.Jump True p.1 q.1 :=
  h.jump (by intros; trivial)

structure Design (T : Unfolding E) (D : Kit X) (tag : A → Prop) where
  mark : Marked D tag
  body : C → Pattern A
  valid : ∀ c, Good D (body c)
  slot : ∀ c, E c → (body c).Pos
  separate : ∀ c, Function.Injective (slot c)
  below : ∀ c a, slot c a ≠ (body c).root
  head : ∀ c, tag (body c).head
  plug : ∀ c a, tag ((body c).label (slot c a))

namespace Design
variable (B : Design T D tag)

def port (l : T.Half x) : (B.body (source l).1).Pos := by
  rcases l with ⟨⟨p,a⟩,b⟩
  cases b
  · exact B.slot p.1 a
  exact (B.body (T.next p.1 a)).root

@[simp] theorem down_port (p : T.Pos x) (a : E p.1) :
    B.port (down p a) = B.slot p.1 a := rfl

@[simp] theorem up_port (p : T.Pos x) (a : E p.1) :
    B.port (up p a) = (B.body (T.next p.1 a)).root := rfl

theorem port_tag (l : T.Half x) : tag ((B.body (source l).1).label (B.port l)) := by
  rcases l with ⟨⟨p,a⟩,b⟩
  cases b
  · exact B.plug p.1 a
  exact B.head _

def address (l : T.Half x) : Σ i : T.Pos x, (B.body i.1).Pos := ⟨source l,B.port l⟩

theorem address_inj (x : C) : Function.Injective (B.address (x := x)) := by
  rintro ⟨⟨p,a⟩,b⟩ ⟨⟨q,c⟩,d⟩ m
  have e := (Sigma.mk.inj m).1
  cases b <;> cases d <;> simp only [source,Bool.false_eq_true,if_false,if_true] at e
  · subst q
    have h := B.separate _ (show B.slot p.1 a = B.slot p.1 c from eq_of_heq (Sigma.mk.inj m).2)
    subst c
    rfl
  · subst p
    exact (B.below _ a (eq_of_heq (Sigma.mk.inj m).2)).elim
  · subst q
    exact (B.below _ c (eq_of_heq (Sigma.mk.inj m).2.symm)).elim
  exact Prod.ext (child_inj e) rfl

def slim (l : T.Half x) : Prop := T.thin (T.next l.1.1.1 l.1.2)

/-- The semantic obligations after separating the low arities.
No graph hypotheses occur here beyond matching of individual three-edge trees. -/
structure Reads (R : C → C → Prop) : Prop where
  block : ∀ x y (p : (B.body x).Pos → (B.body y).Pos),
    Match D (B.body x) (B.body y) p →
    (∀ a b, p (B.slot x a) = B.slot y b → (T.thin (T.next x a) ↔ T.thin (T.next y b)) →
      R (T.next x a) (T.next y b)) → R x y
  skip : ∀ x y z, R x z → T.Jump (T.thin x) y z → (T.thin x ↔ T.thin y) → R x y

#print axioms address_inj
end Design

end Unfolding
end
end SCG.Graph
