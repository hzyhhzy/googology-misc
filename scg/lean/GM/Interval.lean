import GM.Blocks

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

namespace Maximum
open Buchholz Upper Ordinal
open scoped Ordinal
variable {X : Type} {R : X → X → Prop} {a b c d : O}

structure Block (R : X → X → Prop) (x y : X) (a : O) (f : O → X) : Prop where
  larger : R x y
  copy : Copy R a f
  above : ∀ i < a, R x (f i)
  below : ∀ i < a, ¬R y (f i)

variable [IsWellFounded _ (Next R)]

theorem interval (x : X) (h : SliceRealization R) (l : a < candidate)
    (e : mot R = candidate) : ∃ y f, Block R x y a f := by
  let d := WellFounded.rank (Next R) [x]
  have v : d < candidate := by
    rw [← e]
    exact WellFounded.rank_lt_of_rel (show Next R [x] [] from ⟨x,rfl,by simp⟩)
  let b := a+1
  let c := d+1
  obtain ⟨g,u⟩ := short_copy h x (mul_closed (next_closed l) (next_closed v))
  have sep {s t i : O} (k : s < t) (r : i < b) : b*s+i < b*t := by
    have q : s+1 ≤ t := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_iff.mpr k
    calc b*s+i < b*s+b := add_lt_add_right r _
         _ = b*(s+1) := by rw [mul_add,mul_one]
         _ ≤ b*t := mul_le_mul_right q _
  have all : ∃ t < c, ∀ i < b, R x (g (b*t+i)) := by
    by_contra! z
    have select (t : O) : ∃ i < b, t < c → ¬ R x (g (b*t+i)) := by
      by_cases k : t < c
      · obtain ⟨i,r,u⟩ := z t k
        exact ⟨i,r,fun _ => u⟩
      exact ⟨a,lt_add_of_pos_right _ zero_lt_one,fun l => (k l).elim⟩
    choose w r p using select
    have bad : Copy R c (fun t => g (b*t+w t)) := by
      intro i j vi vj t
      exact le_of_not_gt fun k =>
        (u (sep vi (r _)) (sep vj (r _)) t).not_gt ((sep k (r _)).trans_le le_self_add)
    have large : c ≤ d := bad.rank_le [x] (by
      intro t l y m
      obtain rfl := List.mem_singleton.mp m
      exact p t l)
    exact (lt_add_of_pos_right d zero_lt_one).not_ge large
  obtain ⟨t,k,w⟩ := all
  have r : a < b := lt_add_of_pos_right _ zero_lt_one
  refine ⟨g (b*t+a),fun j => g (b*t+j),w a r,?_,fun j v => w j (v.trans r),?_⟩
  · intro i j vi vj rel
    apply (add_le_add_iff_left (b*t)).mp
    exact u (sep k (vi.trans r)) (sep k (vj.trans r)) rel
  exact fun i vi rel => (u (sep k r) (sep k (vi.trans r)) rel).not_gt
    (add_lt_add_right vi _)

#print axioms interval

end Maximum

end
end SCG.GMT
