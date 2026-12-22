import SCGAxis
import SCGConnected

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I L : Type} [fi : Fintype I] {d : Axis I L} {l r : L} {i j : I}
namespace Axis

def Adj (d : Axis I L) (i j : I) := ∃ r, d.src r = i ∧ d.src (d.rev r) = j

omit [Fintype I] in
theorem Adj.symm (h : d.Adj i j) : d.Adj j i := by
  obtain ⟨l,rfl,rfl⟩ := h
  exact ⟨d.rev l,rfl,by simp⟩

-- Finiteness is needed for termination by the cardinality of the remaining side.
set_option linter.unusedSectionVars false in
include fi in
theorem withinSide {l : L} (P : I → Prop)
    (go : ∀ i ∈ d.side l, ∀ j ∈ d.side l, d.Adj i j → P i → P j)
    (p : P (d.src (d.rev l))) (x : j ∈ d.side l) : P j := by
  by_cases e : d.src (d.rev l) = j
  · exact e ▸ p
  obtain ⟨r,u,v⟩ := d.first e
  have ne : r ≠ d.rev l := by
    rintro rfl
    exact (d.flip _ _).mp v x
  have sub := (proper u ne).1
  exact withinSide (l := r) P (fun _ a _ b => go _ (sub a) _ (sub b))
    (go _ (d.end_in l) _ (sub (d.end_in r)) ⟨_,u,rfl⟩ p) v
termination_by d.size l
decreasing_by exact shorter u ne

theorem joined (d : Axis I L) (l : L) : Joined d.Adj (d.side l) := by
  refine ⟨⟨_,d.end_in l⟩,?_⟩
  intro P step i x h j y
  refine withinSide P step ?_ y
  by_contra n
  exact withinSide (fun j => ¬P j) (fun _ a _ b e g t => g (step _ b _ a e.symm t)) n x h

omit [Fintype I] in
theorem exit {s : Set I} (q : Joined d.Adj s)
    (x : i ∈ s) (y : j ∈ s) (a : i ∉ d.side l) (b : j ∈ d.side l) :
    d.src l ∈ s ∧ d.src (d.rev l) ∈ s := by
  obtain ⟨u,h,v,k,⟨r,rfl,rfl⟩,g,m⟩ :=
    q.across (P := fun z => z ∉ d.side l) x y a (not_not.mpr b)
  obtain rfl := d.cut g (not_not.mp m)
  exact ⟨h,k⟩

theorem nested (u : i ∈ d.side l) (v : i ∈ d.side r)
    (n : d.src (d.rev l) ∉ d.side r) : d.side r ⊂ d.side l := by
  constructor
  · intro j m
    exact by_contradiction fun h => n (exit (d.joined r) m v h u).2
  · exact fun h => n (h (d.end_in _))

theorem size_lt (h : d.side r ⊂ d.side l) : d.size r < d.size l := by
  apply card_lt_card
  refine ⟨fun i m => mem_filter.mpr ⟨mem_univ _,h.1 (mem_filter.mp m).2⟩,?_⟩
  exact fun c => h.2 (fun i z => (mem_filter.mp (c (mem_filter.mpr ⟨mem_univ _,z⟩))).2)

/-- Pairwise intersecting half-trees have a common vertex. The index
type of edges needs no enumeration. -/
theorem helly [Nonempty I] (d : Axis I L) (P : L → Prop)
    (pair : ∀ l r, P l → P r → ∃ i, i ∈ d.side l ∧ i ∈ d.side r) :
    ∃ i, ∀ l, P l → i ∈ d.side l := by
  by_cases e : ∃ n, ∃ l, P l ∧ d.size l = n
  · obtain ⟨l,h,k⟩ := Nat.find_spec e
    refine ⟨d.src (d.rev l),?_⟩
    intro r m
    obtain ⟨i,u,v⟩ := pair l r h m
    by_contra no
    have t := size_lt (nested u v no)
    rw [k] at t
    exact Nat.find_min e t ⟨_,m,rfl⟩
  exact ⟨Classical.arbitrary _,fun l h => (e ⟨_,l,h,rfl⟩).elim⟩

#print axioms helly
end Axis

end
end SCG.Graph
