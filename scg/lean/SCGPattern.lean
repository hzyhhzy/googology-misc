import SCGAssemble

/-!
A finite term describes a tree of cubic parts. Each child plugs its upward
socket into one numbered socket on the root part of its parent. Both the
socket numbers and the labels may come from infinite sets.
-/
namespace SCG.Graph
open scoped Classical

variable {A : Type} {X : A → Type}

structure Kit (X : A → Type) [∀ a, Fintype (X a)] where
  part : ∀ a, Graph (X a)
  up : ∀ a, X a
  pin : ∀ a, ℕ → X a
  openAt : A → ℕ → Prop
  full : ∀ a, (part a).Full
  cyclic : ∀ a, (part a).Cyclic
  free : ∀ a, Bulk {x | x ≠ up a ∧ ∀ k, openAt a k → x ≠ pin a k}
  separate : ∀ a k, openAt a k → pin a k ≠ up a
  distinguish : ∀ a k l, openAt a k → openAt a l → pin a k = pin a l → k = l

inductive Pattern (A : Type) where
  | atom (a : A)
  | add (t : Pattern A) (k : ℕ) (s : Pattern A)
  deriving Repr

namespace Pattern

def Pos : Pattern A → Type
  | .atom _ => Unit
  | .add t _ s => t.Pos ⊕ s.Pos

noncomputable instance (t : Pattern A) : Fintype t.Pos := by
  induction t with
  | atom => exact inferInstanceAs (Fintype Unit)
  | add t k s ht hs =>
    letI := ht
    letI := hs
    exact inferInstanceAs (Fintype (t.Pos ⊕ s.Pos))

def label : (t : Pattern A) → t.Pos → A
  | .atom a, _ => a
  | .add t _ s, z => Sum.elim t.label s.label z

def root : (t : Pattern A) → t.Pos
  | .atom _ => ()
  | .add t _ _ => Sum.inl t.root

abbrev head (t : Pattern A) := t.label t.root

def UsedAt : Pattern A → ℕ → Prop
  | .atom _, _ => False
  | .add t k _, l => l = k ∨ t.UsedAt l

/-- Edges oriented towards the children, citing the port on the parent. -/
def Child : (t : Pattern A) → t.Pos → ℕ → t.Pos → Prop
  | .atom _, _, _, _ => False
  | .add t k s, i, l, j =>
    match (i : t.Pos ⊕ s.Pos), (j : t.Pos ⊕ s.Pos) with
    | .inl x,.inl y => t.Child x l y
    | .inl x,.inr y => x = t.root ∧ l = k ∧ y = s.root
    | .inr _,.inl _ => False
    | .inr x,.inr y => s.Child x l y

/-- First downward direction. None means up or equality. -/
noncomputable def dir : (t : Pattern A) → t.Pos → t.Pos → Option ℕ
  | .atom _, _, _ => none
  | .add t k s, i, j =>
    match (i : t.Pos ⊕ s.Pos), (j : t.Pos ⊕ s.Pos) with
    | .inl x,.inl y => t.dir x y
    | .inl x,.inr _ => if x = t.root then some k else none
    | .inr _,.inl _ => none
    | .inr x,.inr y => s.dir x y

variable {s t : Pattern A} {k l : ℕ}

@[simp] theorem label_left (t s : Pattern A) (k : ℕ) (i : t.Pos) :
    (add t k s).label (Sum.inl i) = t.label i := rfl
@[simp] theorem label_right (t s : Pattern A) (k : ℕ) (j : s.Pos) :
    (add t k s).label (Sum.inr j) = s.label j := rfl
@[simp] theorem head_add : (add t k s).head = t.head := rfl
@[simp] theorem head_atom (a : A) : (atom a).head = a := rfl
@[simp] theorem used_atom (a : A) : ¬ (atom a).UsedAt k := id
@[simp] theorem used_add : (add t k s).UsedAt l ↔ l = k ∨ t.UsedAt l := Iff.rfl

@[simp] theorem dir_self (t : Pattern A) (i : t.Pos) : t.dir i i = none := by
  induction t with
  | atom => rfl
  | add t k s h g =>
    cases i with
    | inl x => exact h x
    | inr x => exact g x

@[simp] theorem dir_root (t : Pattern A) (i : t.Pos) : t.dir i t.root = none := by
  induction t with
  | atom => rfl
  | add t k s h g =>
    cases i with
    | inl x => exact h x
    | inr => rfl

theorem from_root (t : Pattern A) (i : t.Pos) (ne : i ≠ t.root) :
    ∃ k, t.dir t.root i = some k ∧ t.UsedAt k := by
  induction t with
  | atom => exact (ne rfl).elim
  | add t k s h g =>
    cases i with
    | inl x =>
      obtain ⟨l,hl,u⟩ := h x (fun e => ne (congrArg Sum.inl e))
      exact ⟨l,hl,Or.inr u⟩
    | inr => exact ⟨k,if_pos rfl,Or.inl rfl⟩

variable [∀ a, Fintype (X a)] (D : Kit X)

def Good (D : Kit X) : Pattern A → Prop
  | .atom _ => True
  | .add t k s => Good D t ∧ Good D s ∧ D.openAt t.head k ∧ ¬ t.UsedAt k

abbrev Points (X : A → Type) (t : Pattern A) (i : t.Pos) := X (t.label i)
abbrev Graphs (t : Pattern A) (i : t.Pos) := D.part (t.label i)

def dirVertex (t : Pattern A) (i : t.Pos) : Option ℕ → X (t.label i)
  | none => D.up (t.label i)
  | some k => D.pin (t.label i) k

variable {D}

theorem Good.used (g : Good D t) (h : t.UsedAt k) : D.openAt t.head k := by
  induction t with
  | atom => exact (used_atom _ h).elim
  | add t l s ih _ =>
    rcases h with rfl|h
    · exact g.2.2.1
    exact ih g.1 h

theorem Good.direction (g : Good D t) {i j : t.Pos} (h : t.dir i j = some k) :
    D.openAt (t.label i) k := by
  induction t with
  | atom => cases h
  | add t l s ih jh =>
    cases i with
    | inl x =>
      cases j with
      | inl y => exact ih g.1 (i := x) (j := y) h
      | inr y =>
        change (if x = t.root then some l else none) = some k at h
        split at h
        · cases h
          subst x
          exact g.2.2.1
        contradiction
    | inr x =>
      cases j with
      | inl => cases h
      | inr y => exact jh g.2.1 (i := x) (j := y) h

end Pattern
end SCG.Graph
