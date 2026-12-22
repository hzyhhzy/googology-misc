import HardyGM.NativeFGH
import HardyScaleOrder

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

variable {x y : Trees} {f P : ℕ → ℕ} {k b n p m j s : ℕ} {l : List Trees}

theorem shift_pred (h : y < x) (s : ℕ) : shift y (s+1) ≤ shift x s := by
  change bump s y.val ++ leaf 0 ≤ bump s x.val
  exact le_of_not_gt (fun d => ((bump_strict s) (show y.val < x.val from h)).not_ge
    (lt_cat_leaf0 d))

theorem shift_floor (x : Trees) (h : s ≤ m) : pulse s m ≤ fast (shift x s) m := by
  rw [← finite_eq]
  exact descend (show finiteIndex s ≤ shift x s from
    (bump_strict s).monotone (show nil ≤ x.val from nil_le))
    (by change (bump s nil).count ≤ m; rwa [bump_count,count_nil,zero_add])

/-- The first application supplies the budget for the next term.
The second application continues below that term. -/
theorem pay (h : y < x) (e : 1 ≤ m)
    (a : y.val.count+(s+1) ≤ fast (shift x s) m) :
    fast (shift y (s+1)) (fast (shift x s) m) ≤ fast (shift x (s+1)) m := by
  rw [shift_succ x s m]
  have t : (shift y (s+1)).val.count ≤ fast (shift x s) m := by
    change (bump _ _).count ≤ _
    rwa [bump_count]
  exact (descend (shift_pred h _) t).trans
    (repeatFrom.long (above _) (show 2 ≤ m+1 by omega) m)

theorem follow (u : ∀ t, f t ≤ pulse k (t+1)) (r : Route f b x.val l)
    (floor : k+6 ≤ m) (d : b ≤ m) (t : j ≤ m) :
    j+l.length < fast (shift x (k+5)) m := by
  induction l generalizing x j b m with
  | nil => exact t.trans_lt (above ..)
  | cons y l ih =>
    obtain ⟨v,w,c,h,g⟩ := r
    let z := fast (shift x (k+4)) m
    have q : (k+6)*f b + (k+5) + (j+1) ≤ z :=
      (pulse.cover u floor d t).trans (shift_floor x (by omega))
    have l' := Nat.le_mul_of_pos_left (f b) (by omega : 0 < k+6)
    have a : y.val.count+(k+4+1) ≤ z := by omega
    have mz : m < z := above ..
    rw [List.length_cons,show j+(l.length+1) = j+1+l.length by omega]
    exact (ih (x := y) (j := j+1) (m := z) g (by omega) (by omega) (by omega)).trans_le
      (pay (show y < x from v) (by omega) a)

theorem route (u : ∀ t, f t ≤ pulse k (t+1)) (r : Route f n (first p) l)
    (floor : 3*p+12+(k+5) ≤ m) (size : n ≤ m) :
    n+l.length < endpoint m := by
  let x : Trees := ⟨first p,first_rooted p⟩
  have room : (shift x (k+5)).val.count ≤ m := by
    change (bump _ (first p)).count ≤ _
    rwa [bump_count,first_count]
  exact (follow (x := x) u r (by omega) size size).trans_le (enter _ room)

/-- Everything paid on later steps contributes only an additive
constant to the input of the fast-growing hierarchy. -/
theorem via_flexible (h : Flexible P) :
    ∃ C, ∀ n m, 3*P n+C ≤ m → n ≤ m →
      ∀ t, Multi (n+1) t → n+t.length < endpoint m := by
  obtain ⟨f,z,a⟩ := h
  obtain ⟨k,u⟩ := z.markup
  refine ⟨k+41,fun n m i b t d => ?_⟩
  obtain ⟨l,v,w⟩ := a n t d
  obtain ⟨y,o,j⟩ := v.enter
  exact (Nat.add_le_add_left (w.trans_eq j.symm) n).trans_lt (route u o (by omega) b)

#print axioms follow
#print axioms via_flexible

end Native
end
end SCG.Hardy
