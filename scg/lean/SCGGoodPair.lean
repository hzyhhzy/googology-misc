import SCGNext
import Mathlib.Order.WellFounded

namespace SCG
variable {A : Type} {R : A → A → Prop}

def GoodPairs (R : A → A → Prop) :=
  ∀ f : ℕ → A, ∃ i j, i < j ∧ R (f i) (f j)

theorem GoodPairs.wf (h : GoodPairs R) : IsWellFounded _ (Next R) := by
  refine ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩⟩
  rintro ⟨s,k⟩
  unfold Next at k
  choose f e a using k
  obtain ⟨i,j,l,r⟩ := h f
  apply a j (f i) _ r
  clear r
  induction j, l using Nat.le_induction with
  | base => rw [e]; simp
  | succ j _ ih => rw [e]; exact List.mem_cons_of_mem _ ih

theorem goodPairs_iff : GoodPairs R ↔ IsWellFounded _ (Next R) := by
  refine ⟨GoodPairs.wf,fun h f => ?_⟩
  let t := fun n => ((List.range n).map f).reverse
  by_contra! e
  refine (wellFounded_iff_isEmpty_descending_chain.mp h.wf).false ⟨t,?_⟩
  intro i
  refine ⟨f i,by simp [t,List.range_succ],?_⟩
  intro y hy
  obtain ⟨j,l,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
  exact e j i (List.mem_range.mp l)

#print axioms goodPairs_iff
end SCG
