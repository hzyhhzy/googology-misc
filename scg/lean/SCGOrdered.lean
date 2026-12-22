import SCGPalette

/-! A fully concrete interpretation of finite labelled, ordered trees.
The target may skip intervening parts, but must preserve each outgoing direction. -/
namespace SCG.Graph
noncomputable section
open Pattern
namespace Pattern
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {t s : Pattern A}

def Separate (t : Pattern A) : Prop :=
  ∀ i k j, t.Child i k j → t.label i ≠ t.label j

structure Ordered (t s : Pattern A) (p : t.Pos → s.Pos) : Prop where
  label : ∀ i, t.label i = s.label (p i)
  child : ∀ i k j, t.Child i k j → s.dir (p i) (p j) = some k

theorem Good.child (l : Good D t) (i k j) (h : t.Child i k j) : D.openAt (t.label i) k := by
  induction t with
  | atom => exact (show False from h).elim
  | add t r s ih jh =>
    cases i with
    | inl x =>
      cases j with
      | inl y => exact ih l.1 x y h
      | inr y =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact l.2.2.1
    | inr x =>
      cases j with
      | inl y => exact (show False from h).elim
      | inr y => exact jh l.2.1 x y h

theorem child_dir {i j : t.Pos} {k} (h : t.Child i k j) :
    t.dir i j = some k ∧ t.dir j i = none := by
  induction t with
  | atom => exact (show False from h).elim
  | add t r s ih jh =>
    cases i with
    | inl x =>
      cases j with
      | inl y => exact ih (i := x) (j := y) h
      | inr y =>
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨if_pos rfl,rfl⟩
    | inr x =>
      cases j with
      | inl y => exact (show False from h).elim
      | inr y => exact jh (i := x) (j := y) h

variable (P : Drum.Palette A)
theorem ordered_of_match (l : Good P.kit t) (r : Good P.kit s)
    (u : t.Separate) {p : t.Pos → s.Pos} (m : Match P.kit t s p) : Ordered t s p := by
  have e : ∀ i, t.label i = s.label (p i) := fun i => P.reflects (m.top i)
  refine ⟨e,?_⟩
  intro i k j h
  have ne : p i ≠ p j := by
    intro a
    exact u i k j h ((e i).trans ((congrArg s.label a).trans (e j).symm))
  obtain ⟨g,b⟩ := m i
  have v := b.child k j h ne
  have same : dirVertex P.kit s (p i) (s.dir (p i) (p j)) =
      P.socket (s.label (p i)) (s.dir (p i) (p j)) := by
    cases s.dir (p i) (p j) <;> rfl
  exact P.label b.route.some (l.child i k j h) (fun _ w => r.direction w) (v.trans same)

abbrev Colored (P : Drum.Palette A) := {t : Pattern A // Good P.kit t ∧ t.Separate}

end Pattern

namespace Drum.Palette
variable {A : Type}

theorem ordered_graphs (P : Palette A) :
    ∃ r : Pattern.Colored P → Code, ∀ t s, subcubic (r t) (r s) →
      ∃ p, Pattern.Ordered t.val s.val p := by
  obtain ⟨r,e⟩ := Pattern.realize P.kit
  refine ⟨fun t => r ⟨_,t.property.1⟩,?_⟩
  intro t s g
  obtain ⟨p,m⟩ := e ⟨_,t.property.1⟩ ⟨_,s.property.1⟩ g
  exact ⟨p,Pattern.ordered_of_match P t.property.1 s.property.1 t.property.2 m⟩

#print axioms ordered_graphs
end Drum.Palette
end
end SCG.Graph
