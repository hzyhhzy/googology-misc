import SCGMedian
import SCGOrderedRead

/-! Infinite label sets with finitely many control colours. -/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {A C : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X} {tag : A → Prop}
variable {Z : Type}

def Kit.relabel (D : Kit X) (φ : Z → A) : Kit (fun z => X (φ z)) where
  part z := D.part (φ z)
  up z := D.up (φ z)
  pin z := D.pin (φ z)
  openAt z := D.openAt (φ z)
  full z := D.full (φ z)
  cyclic z := D.cyclic (φ z)
  free z := D.free (φ z)
  separate z := D.separate (φ z)
  distinguish z := D.distinguish (φ z)

open Pattern

def Pattern.Marked.relabel (m : Marked D tag) (φ : Z → A) :
    Marked (D.relabel φ) (fun z => tag (φ z)) where
  edge z := m.edge (φ z)
  pin z := m.pin (φ z)
  close z := m.close (φ z)
  rigid z w := m.rigid (φ z) (φ w)

namespace Pattern
variable {φ : Z → A} {t s : Pattern Z} {k : ℕ} {R : Z → Z → Prop}

def Contrast (φ : Z → A) (t : Pattern Z) : Prop :=
  ∀ i k j, t.Child i k j → φ (t.label i) ≠ φ (t.label j)

theorem Contrast.add (u : Contrast φ t) (v : Contrast φ s) (e : φ t.head ≠ φ s.head) :
    Contrast φ (t.add k s) := by
  rintro (i|i) l (j|j) h
  · exact u i l j h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact e
  · exact (show False from h).elim
  exact v i l j h

theorem contrast_atom (z : Z) : Contrast φ (atom z) :=
  fun _ _ _ h => (show False from h).elim

theorem guide (P : Drum.Palette A) (l : Good (P.kit.relabel φ) t)
    (r : Good (P.kit.relabel φ) s) (u : Contrast φ t) {p : t.Pos → s.Pos}
    (m : Match (P.kit.relabel φ) t s p)
    (h : ∀ i, φ (t.label i) = φ (s.label (p i)) → R (t.label i) (s.label (p i))) :
    Guided R t s p := by
  have e : ∀ i, φ (t.label i) = φ (s.label (p i)) := fun i => P.reflects (m.top i)
  refine ⟨fun i => h i (e i),?_⟩
  intro i k j a
  have ne : p i ≠ p j := by
    intro z
    exact u i k j a ((e i).trans ((congrArg (φ ∘ s.label) z).trans (e j).symm))
  obtain ⟨g,b⟩ := m i
  have v := b.child k j a ne
  have same : dirVertex (P.kit.relabel φ) s (p i) (s.dir (p i) (p j)) =
      P.socket (φ (s.label (p i))) (s.dir (p i) (p j)) := by
    cases s.dir (p i) (p j) <;> rfl
  exact P.label b.route.some (l.child i k j a) (fun _ w => r.direction w) (v.trans same)

theorem Emb.root (h : Emb R t s) : ∃ i, R t.head (s.label i) := by
  obtain ⟨p,k⟩ := h
  exact ⟨_,k.label t.root⟩

theorem Emb.to_atom {a : Z} (h : Emb R t (atom a)) : R t.head a :=
  h.root.choose_spec

theorem Emb.forks {a b : Z} (h : Emb R t (fork a s (atom b))) :
    R t.head a ∨ Emb R t s ∨ R t.head b := by
  rcases h.add_cases with u|u|u
  · exact Or.inl u.same_label
  · rcases u.add_cases with v|v|v
    · exact Or.inl v.same_label
    · exact Or.inl v.to_atom
    exact Or.inr (Or.inl v)
  exact Or.inr (Or.inr u.to_atom)

#print axioms guide
end Pattern
end
end SCG.Graph
