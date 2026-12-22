import HardyUpper
import HardyLower

namespace SCG.Hardy
open scoped Classical
noncomputable section


open F
variable {x y : F} {n b k h p j m : ℕ} {P : ℕ → ℕ}

theorem zeros_fit (r : Rooted x) (k : ℕ) : Rooted (x ++ tiles lo nil k) := by
  induction k with
  | zero => simpa using r
  | succ k ih =>
    rw [repeat_last]
    exact ⟨next_phys ih.1,all_cat.mpr ⟨ih.2,all_one.mpr le_rfl⟩⟩

theorem zeros_cost (x : F) (k : ℕ) : (x ++ tiles lo nil k).count = x.count+k := by
  rw [count_cat,tile_count,count_nil,zero_add,one_mul]

theorem pace_mono : Monotone pace := by
  intro x y l
  unfold pace
  exact (Nat.pow_le_pow_left (by omega : 3*x+12 ≤ 3*y+12) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ l))

def slack (h j : ℕ) := tower h j+j
def chalk (h j : ℕ) := pace (slack h j)

theorem slack_step (h j : ℕ) : slack h j+1 ≤ slack h (j+1) := by
  unfold slack
  have : tower h j ≤ tower h (j+1) := tower.rise h (Nat.le_succ j)
  omega

theorem chalk_elem (h : ℕ) : Elementary (chalk h) :=
  pace_elem.comp ((show Elementary (tower h) from ⟨h,fun _ => le_rfl⟩).add Elementary.var)

theorem trace_run (x : Trees) (d : x.val < y) (e : x.val.count ≤ chalk h j)
    (r : m ≤ slack h j) :
    ∃ l, Below (chalk h) j y l ∧ stage x m ≤ m+l.length := by
  induction x using (inferInstance : IsWellOrder _ treeLT).wf.induction generalizing y j m with
  | h x ih =>
    by_cases z : x.val = nil
    · exact ⟨[],trivial,by rw [stage_floor z];simp⟩
    have p := slack_step h j
    have c : (go x z m).val.count ≤ chalk h (j+1) :=
      (step_size (picked x z) m).trans
        ((Nat.mul_le_mul e (Nat.succ_le_succ r)).trans ((pace_step _).trans (pace_mono p)))
    have t := tick_le x.val
    obtain ⟨l,v,w⟩ := ih (go x z m) (go_lt x z m) (m := m+tick x.val)
      (go_lt x z m) c (by omega)
    refine ⟨x::l,⟨d,e,v⟩,?_⟩
    rw [stage_rec,dif_neg z,List.length_cons]
    omega

theorem trace_hardy (e : 4*p+12 ≤ tower h n) :
    ∃ l, Below (chalk h) n (first (4*p+12)) l ∧ hardy p ≤ l.length := by
  let x := first p ++ tiles lo nil p
  have r : Rooted x := zeros_fit (first_rooted p) p
  have c : x.count = 4*p+12 := by unfold x; rw [zeros_cost,first_count]; omega
  have m : x.count ≤ chalk h n := c.le.trans (e.trans
    ((show tower h n ≤ 3*slack h n+12 by unfold slack;omega).trans (pace_base _)))
  obtain ⟨l,v,w⟩ := trace_run ⟨x,r⟩ (regular_first r c.le) m (Nat.zero_le _)
  have u : stage ⟨x,r⟩ 0 = hardy p := by
    rw [← value_eq r,many r,Nat.zero_add,value_eq (first_rooted p)]
    rfl
  rw [u,Nat.zero_add] at w
  exact ⟨l,v,w⟩

theorem needed (a : Elementary P) (u : ∀ n t, Multi (n+1) t → t.length ≤ hardy (P n)) :
    Controlled (fun n => 4*P n+12) := by
  obtain ⟨h,d⟩ := ((Elementary.const 4).mul a).add (Elementary.const 12)
  refine ⟨chalk h,chalk_elem h,fun n t v => ?_⟩
  obtain ⟨l,w,z⟩ := trace_hardy (p := P n) (d n)
  exact ⟨l,w,(u n t v).trans z⟩

#print axioms trace_hardy
#print axioms needed

end
end SCG.Hardy
