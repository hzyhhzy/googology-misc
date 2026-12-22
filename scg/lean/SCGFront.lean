import SCGHelly

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I L : Type} [Fintype I] {d : Axis I L} {l r : L} {i j : I}
namespace Axis

def Front (d : Axis I L) (u : Set I) (l : L) :=
  d.src l ∈ u ∧ d.src (d.rev l) ∉ u

variable {u v : Set I}

omit [Fintype I] in
theorem Front.avoids (h : d.Front u l) (c : Joined d.Adj u)
    (k : i ∈ u) : i ∉ d.side l :=
  fun p => h.2 (exit c h.1 k (d.self l) p).2

theorem front_cover (c : Joined d.Adj u) (e : i ∉ u) :
    ∃ l, d.Front u l ∧ i ∈ d.side l := by
  obtain ⟨v,z⟩ := c.some
  let P (i : I) := i ∈ u ∨ ∃ l, d.Front u l ∧ i ∈ d.side l
  have step (r : L) (g : P (d.src r)) : P (d.src (d.rev r)) := by
    by_cases t : d.src (d.rev r) ∈ u
    · exact Or.inl t
    rcases g with g|⟨l,h,m⟩
    · exact Or.inr ⟨r,⟨g,t⟩,d.end_in _⟩
    right
    refine ⟨l,h,?_⟩
    by_contra no
    have k : l = d.rev r := d.cut no (by rwa [rev_rev])
    exact t (k ▸ h.1)
  exact (d.along P step (i := v) (Or.inl z) i).resolve_left e

theorem front_same (c : Joined d.Adj u) (p : d.Front u l) (q : d.Front u r)
    (x : i ∈ d.side l) (y : i ∈ d.side r) : l = r := by
  have e : d.src (d.rev r) ∈ d.side l := by
    by_contra h
    exact q.avoids c p.1 (exit (d.joined r) (d.end_in r) y h x).1
  exact d.cut (p.avoids c q.1) e

omit [Fintype I] in
theorem Front.inside (h : d.Front u l)
    (j : Joined d.Adj v) (out : ∀ x ∈ v, x ∉ u) (m : i ∈ v) (n : i ∈ d.side l) :
    v ⊆ d.side l := by
  intro x k
  by_contra b
  exact out _ (exit j k m b n).1 h.1

omit [Fintype I] in
theorem unique_link (p : d.src r ∈ u) (q : d.src (d.rev r) ∈ v)
    (left : Joined d.Adj u) (right : Joined d.Adj v)
    (dis : Disjoint u v) (x : d.src l ∈ u) (y : d.src (d.rev l) ∈ v) : r = l := by
  have g : d.Front u r := ⟨p,fun e => Set.disjoint_left.mp dis e q⟩
  apply d.cut (g.avoids left x)
  by_contra b
  exact Set.disjoint_left.mp dis p (exit right y q b (d.end_in _)).1

omit [Fintype I] in
theorem front_union (left : Joined d.Adj u) (right : Joined d.Adj v)
    (p : d.src l ∈ u) (q : d.src (d.rev l) ∈ v) (dis : Disjoint u v) :
    d.Front (u ∪ v) r ↔ d.Front u r ∧ r ≠ l ∨ d.Front v r ∧ r ≠ d.rev l := by
  constructor
  · rintro ⟨x|y,h⟩
    · exact Or.inl ⟨⟨x,fun e => h (Or.inl e)⟩,by rintro rfl; exact h (Or.inr q)⟩
    exact Or.inr ⟨⟨y,fun e => h (Or.inr e)⟩,by
      rintro rfl
      exact h (Or.inl (by simpa using p))⟩
  rintro (⟨x,h⟩|⟨y,k⟩)
  · exact ⟨Or.inl x.1,fun w => x.2 (w.resolve_right
      (fun m => h (unique_link x.1 m left right dis p q)))⟩
  exact ⟨Or.inr y.1,fun w => y.2 (w.resolve_left
    (fun m => k (unique_link y.1 m right left dis.symm q (by simpa using p))))⟩

#print axioms front_union
#print axioms front_same
end Axis

end
end SCG.Graph
