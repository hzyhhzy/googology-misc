import SCGLift
import Mathlib.Data.Fintype.Sigma

/-!
A finite tree specified by oriented edges and their two sides. The
incidences of a vertex will be the edge sockets used in its cubic graph.
-/
namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I L : Type}

structure Axis (I L : Type) where
  src : L → I
  rev : L → L
  inv : Function.Involutive rev
  side : L → Set I
  self : ∀ l, src l ∉ side l
  flip : ∀ l i, i ∈ side (rev l) ↔ i ∉ side l
  first : ∀ {i j}, i ≠ j → ∃ l, src l = i ∧ j ∈ side l
  fork : ∀ {l r i}, src l = src r → i ∈ side l → i ∈ side r → l = r
  cut : ∀ {l r}, src r ∉ side l → src (rev r) ∈ side l → l = r

namespace Axis
variable {d : Axis I L} {l r : L} {i j : I}

@[simp] theorem rev_rev (d : Axis I L) (l : L) : d.rev (d.rev l) = l := d.inv l
@[simp] theorem end_in (d : Axis I L) (l : L) : d.src (d.rev l) ∈ d.side l :=
  by_contradiction fun h => d.self _ ((d.flip l _).mpr h)

theorem apart (d : Axis I L) (l : L) : d.src (d.rev l) ≠ d.src l :=
  fun h => d.self _ (h ▸ d.end_in l)

theorem proper (h : d.src r = d.src (d.rev l)) (ne : r ≠ d.rev l) :
    d.side r ⊂ d.side l := by
  constructor
  · intro i u
    exact by_contradiction fun v => ne (d.fork h u ((d.flip l i).mpr v))
  · intro c
    exact d.self r (c (h.symm ▸ d.end_in l))

theorem same (h : r ≠ l) (k : r ≠ d.rev l) :
    d.src (d.rev r) ∈ d.side l ↔ d.src r ∈ d.side l := by
  constructor
  · intro a
    exact by_contradiction fun b => h (d.cut b a).symm
  · intro a
    exact by_contradiction fun b =>
      k (d.cut (l := d.rev l) (r := r) (not_not.mpr a ∘ (d.flip l _).mp) ((d.flip l _).mpr b)).symm

def size [Fintype I] (d : Axis I L) (l : L) : ℕ := (Finset.univ.filter (· ∈ d.side l)).card

theorem shorter [Fintype I] (h : d.src r = d.src (d.rev l)) (ne : r ≠ d.rev l) :
    d.size r < d.size l := by
  apply Finset.card_lt_card
  constructor
  · intro i m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(proper h ne).1 (Finset.mem_filter.mp m).2⟩
  · intro bad
    apply d.self r
    exact (Finset.mem_filter.mp (bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm ▸ d.end_in l⟩))).2

theorem walk [Fintype I] (P : I → Prop)
    (go : ∀ l, P (d.src l) → P (d.src (d.rev l))) (l : L) (p : P (d.src l))
    (x : j ∈ d.side l) : P j := by
  by_cases e : d.src (d.rev l) = j
  · exact e ▸ go l p
  obtain ⟨r,u,v⟩ := d.first e
  have ne : r ≠ d.rev l := by
    rintro rfl
    exact (d.flip _ _).mp v x
  exact walk P go r (u.symm ▸ go l p) v
termination_by d.size l
decreasing_by exact shorter u ne

theorem along [Fintype I] (P : I → Prop)
    (go : ∀ l, P (d.src l) → P (d.src (d.rev l))) (h : P i) (j : I) : P j := by
  by_cases e : i = j
  · exact e ▸ h
  obtain ⟨l,u,v⟩ := d.first e
  exact walk P go l (u.symm ▸ h) v

end Axis
end
end SCG.Graph
