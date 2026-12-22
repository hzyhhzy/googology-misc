import SCGScheme

namespace SCG.Graph
noncomputable section
open Pattern
open scoped Classical
variable {A : Type} {X : A → Type} [∀ a, Fintype (X a)] {D : Kit X}
namespace Scheme
variable {T : Scheme D} {a b c d : A} {k l : ℕ} {s t : Pattern A}
inductive Path (T : Scheme D) : A → A → Prop
  | refl {a : A} : Path T a a
  | cons {a b c : A} {k : ℕ} : T.edge a k b → Path T b c → Path T a c

namespace Path
theorem single (g : T.edge a k b) : T.Path a b := .cons g .refl

theorem trans (g : T.Path a b) (h : T.Path b c) : T.Path a c := by
  induction g with
  | refl => exact h
  | cons l _ ih => exact .cons l (ih h)

theorem le (h : T.Path a b) : T.rank b ≤ T.rank a := by
  induction h with
  | refl => exact le_rfl
  | cons l _ ih => exact ih.trans (T.less l).le

theorem smaller (h : T.Path b c) (e : T.edge a k b) : T.rank c < T.rank a :=
  h.le.trans_lt (T.less e)
end Path

namespace Follows

theorem left (h : T.Follows (s.add k t)) : T.Follows s :=
  fun i l j c => h (Sum.inl i) l (Sum.inl j) c

theorem right (h : T.Follows (s.add k t)) : T.Follows t :=
  fun i l j c => h (Sum.inr i) l (Sum.inr j) c

theorem first (h : T.Follows (s.add k t)) : T.edge s.head k t.head :=
  h (Sum.inl s.root) k (Sum.inr t.root) ⟨rfl,rfl,rfl⟩

theorem below (h : T.Follows s) (i : s.Pos) : T.Path s.head (s.label i) :=
  all_from_root s (fun i => T.Path s.head (s.label i)) .refl
    (fun _ _ _ c v => v.trans (.single (h _ _ _ c))) i

theorem walk {i j : s.Pos} (h : T.Follows s) (u : s.dir i j = some k) :
    ∃ b, T.edge (s.label i) k b ∧ T.Path b (s.label j) := by
  induction s with
  | atom => cases u
  | add s l t ih it =>
    cases i with
    | inl x =>
      cases j with
      | inl y => exact ih (i := x) (j := y) h.left u
      | inr y =>
        change (if x = s.root then some l else none) = some k at u
        split at u
        · cases u
          subst x
          exact ⟨_,h.first,h.right.below y⟩
        contradiction
    | inr x =>
      cases j with
      | inl => cases u
      | inr y => exact it (i := x) (j := y) h.right u
end Follows

theorem at_tree (T : Scheme D) (a : A) (i : (T.tree a).Pos) :
    T.Path a ((T.tree a).label i) := by
  have h := (T.chart a).follows.below i
  rwa [(T.chart a).head] at h

theorem reverse_none {i j : s.Pos} (u : s.dir i j = some k) : s.dir j i = none := by
  induction s with
  | atom => cases u
  | add s l t ih it =>
    cases i with
    | inl x =>
      cases j with
      | inl y => exact ih (i := x) (j := y) u
      | inr y => rfl
    | inr x =>
      cases j with
      | inl => cases u
      | inr y => exact it (i := x) (j := y) u

#print axioms Follows.walk
#print axioms at_tree

end Scheme
end
end SCG.Graph
