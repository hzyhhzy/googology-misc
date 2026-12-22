import SCGRoad

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {C : Type} {E : C → Type} [∀ c, Fintype (E c)]
namespace Unfolding
variable {T : Unfolding E} {x y z : C}
variable {p q r : T.Pos x} {a b : E p.1}

inductive Below (p : T.Pos x) : T.Pos x → Prop
  | refl : Below p p
  | step {q : T.Pos x} : Below p q → (b : E q.1) → Below p (child q b)

namespace Below

theorem from_root (p : T.Pos x) : Below (T.start x) p := by
  obtain ⟨z,t⟩ := p
  induction t with
  | root => exact .refl
  | step _ a ih => exact .step ih a

theorem trans (h : Below p q) (k : Below q r) : Below p r := by
  induction k with
  | refl => exact h
  | step _ a ih => exact ih.step a

theorem len_le (h : Below p q) : len p ≤ len q := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => exact Nat.le_succ_of_le ih

theorem parent (h : Below q (child p a)) : q = child p a ∨ Below q p := by
  generalize e : child p a = r at h
  cases h with
  | refl => exact Or.inl rfl
  | @step z k b =>
    have eq := child_inj e
    cases eq
    exact Or.inr k

theorem first (h : Below p q) : p = q ∨ ∃ a, Below (child p a) q := by
  induction h with
  | refl => exact Or.inl rfl
  | @step z _ u ih =>
    rcases ih with rfl|⟨b,m⟩
    · exact Or.inr ⟨u,.refl⟩
    exact Or.inr ⟨b,.step m u⟩

theorem prev {p : T.Pos x} (u : E p.1) : Below p (child p u) := .step .refl u

theorem later (h : Below (child p a) q) : len p < len q := h.len_le

theorem not_self : ¬ Below (child p a) p := fun h => lt_irrefl _ h.later

theorem eq_of_length (h : Below p q) (l : len q ≤ len p) : p = q :=
  h.first.resolve_right fun ⟨_,e⟩ => e.later.not_ge l

theorem antisymm (h : Below p q) (k : Below q p) : p = q := h.eq_of_length k.len_le

theorem same_child (h : Below (child p a) q) (k : Below (child p b) q) : a = b := by
  induction h with
  | refl =>
    exact eq_of_heq (Sigma.mk.inj (child_inj (k.eq_of_length le_rfl).symm)).2
  | @step z l u ih =>
    rcases k.parent with e|e
    · have g : p = z := (Sigma.mk.inj (child_inj e)).1
      exact (l.later.ne (congrArg len g)).elim
    exact ih e

theorem edge {p q : T.Pos x} {a : E p.1} {b : E q.1}
    (h : ¬ Below (child p a) q) (k : Below (child p a) (child q b)) :
    (⟨p,a⟩ : T.Branch x) = ⟨q,b⟩ := child_inj (k.parent.resolve_right h)

end Below

abbrev Half (T : Unfolding E) (x : C) := T.Branch x × Bool
def source (l : T.Half x) : T.Pos x :=
  if l.2 then child l.1.1 l.1.2 else l.1.1
def reverse (l : T.Half x) : T.Half x := (l.1,!l.2)
def direction (l : T.Half x) : Set (T.Pos x) :=
  if l.2 then {q | ¬Below (child l.1.1 l.1.2) q} else {q | Below (child l.1.1 l.1.2) q}

def down (p : T.Pos x) (a : E p.1) : T.Half x := (⟨p,a⟩,false)
def up (p : T.Pos x) (a : E p.1) : T.Half x := (⟨p,a⟩,true)

theorem adjacent (ne : p ≠ q) : ∃ l : T.Half x, source l = p ∧ q ∈ direction l := by
  by_cases k : Below p q
  · obtain ⟨a,e⟩ := k.first.resolve_left ne
    exact ⟨down p a,rfl,e⟩
  rcases cases_pos p with rfl|⟨z,b,rfl⟩
  · exact (k (.from_root _)).elim
  exact ⟨up z b,rfl,k⟩

theorem fork {l r : T.Half x} {p : T.Pos x} (e : source l = source r)
    (u : p ∈ direction l) (v : p ∈ direction r) : l = r := by
  rcases l with ⟨⟨i,a⟩,c⟩
  rcases r with ⟨⟨j,b⟩,d⟩
  cases c <;> cases d <;> simp only [source,direction,Bool.false_eq_true,if_false,if_true,
    Set.mem_ofPred_eq] at e u v
  · subst j
    rw [u.same_child v]
  · subst i
    exact (v ((Below.prev _).trans u)).elim
  · subst j
    exact (u ((Below.prev _).trans v)).elim
  · exact Prod.ext (child_inj e) rfl

theorem crossing {l r : T.Half x} (a : source r ∉ direction l)
    (b : source (reverse r) ∈ direction l) : l = r := by
  rcases l with ⟨⟨i,u⟩,c⟩
  rcases r with ⟨⟨j,v⟩,d⟩
  cases c <;> cases d <;>
    simp [source,reverse,direction] at a b
  · exact Prod.ext (Below.edge a b) rfl
  · exact (a (b.step _)).elim
  · exact (b (a.step _)).elim
  exact Prod.ext (Below.edge b a) rfl

def axis (T : Unfolding E) (x : C) : Axis (T.Pos x) (T.Half x) where
  src := source
  rev := reverse
  inv := by rintro ⟨l,b⟩; simp [reverse]
  side := direction
  self := by
    rintro ⟨⟨p,a⟩,b⟩
    cases b
    · exact Below.not_self
    exact fun h => h .refl
  flip := by rintro ⟨l,b⟩ p; cases b <;> simp [direction,reverse]
  first := adjacent
  fork := fork
  cut := crossing

#print axioms axis

end Unfolding
end
end SCG.Graph
