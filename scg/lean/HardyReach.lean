import HardyRegular

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y : Trees} {n : ℕ}

/-- Strict regularity at limits prevents the computation from passing
over a target that fits the current input bound. -/
theorem step_covers {a b : F} {f : ℕ → F} (p : Plan a f)
    (r : Rooted a) (s : Rooted b) (h : b < a) (t : b.count ≤ n) : b ≤ f n := by
  cases p with
  | zero => exact lt_cat_leaf0 h
  | copy u => exact (sweep_regular u r.1 s.1 h t).le

theorem stop_at (l : y ≤ x) (h : y.val.count ≤ n) :
    ∃ m, n ≤ m ∧ stage x n = stage y m := by
  induction x using (inferInstance : IsWellOrder _ treeLT).wf.induction generalizing n with
  | h x ih =>
    rcases l.lt_or_eq with d|rfl
    · have v : x.val ≠ nil := (nil_le.trans_lt (show y.val < x.val from d)).ne'
      have k : y ≤ go x v n := step_covers (picked x v) x.property y.property d h
      obtain ⟨m,t,g⟩ := ih (go x v n) (go_lt x v n) (n := n+tick x.val) k
        (h.trans (Nat.le_add_right ..))
      exact ⟨m,(Nat.le_add_right ..).trans t,by rw [stage_rec,dif_neg v,g]⟩
    exact ⟨n,le_rfl,rfl⟩

theorem input_le (x : Trees) (n : ℕ) : n ≤ stage x n := by
  let z : Trees := ⟨nil,norm_nil,all_nil⟩
  obtain ⟨m,h,p⟩ := stop_at (x := x) (y := z) nil_le (Nat.zero_le n)
  rw [p,stage_floor rfl]
  exact h

theorem enter_hardy (x : Trees) (p : x.val.count ≤ n) :
    ∃ m, n ≤ m ∧ hardy n = stage x m :=
  stop_at (x := ⟨first n,first_rooted n⟩) (y := x) (regular_first x.property p).le p

#print axioms stop_at
#print axioms input_le

end
end SCG.Hardy
