import HardyReach
import HardyElementary

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y a : F} {n m k : ℕ} {i : Idx} {f : ℕ → F}

def value (x : F) (n : ℕ) := if h : Rooted x then stage ⟨x,h⟩ n else n

theorem value_eq (h : Rooted x) (n : ℕ) : value x n = stage ⟨x,h⟩ n :=
  dif_pos h

theorem prefix_root (h : Rooted (x ++ y)) : Rooted x :=
  ⟨(norm_cat h.1).1,(all_cat.mp h.2).1⟩

theorem value_one (h : Rooted (x ++ leaf 0)) (n : ℕ) :
    value (x ++ leaf 0) n = value x (n+1) := by
  rw [value_eq h,successor h,value_eq (preserve_delete h)]

theorem value_lim (h : Rooted x) (s : Sweep x f) (n : ℕ) :
    value x n = value (f n) n := by
  rw [value_eq h,limit h s,value_eq (s.rooted h n)]

abbrev lo : Idx := ↑(0 : ℕ)

theorem repeat_last (i : Idx) (a x : F) (k : ℕ) :
    x ++ tiles i a (k+1) = (x ++ tiles i a k) ++ one i a := by
  rw [cat_assoc]
  apply congrArg (fun t : F => x ++ t)
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (node i a) ih

theorem many (h : Rooted (x ++ tiles lo nil k)) (n : ℕ) :
    value (x ++ tiles lo nil k) n = value x (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [repeat_last] at h ⊢
    change value ((x ++ tiles lo nil k) ++ leaf 0) n = _
    rw [value_one h,ih (prefix_root h),show n+1+k = n+(k+1) by omega]

theorem horiz (x a : F) :
    Sweep (x ++ one lo (a ++ leaf 0)) (fun m => x ++ tiles lo a (m+1)) := by
  simpa only [F.Path.run_before] using Sweep.horizontal (.before x) lo a

theorem twice (h : Rooted (x ++ one lo (leaf 0))) (n : ℕ) :
    value (x ++ one lo (leaf 0)) n = value x (2*n+1) := by
  have u := horiz x nil
  rw [value_lim h u,many (u.rooted h n),show n+(n+1) = 2*n+1 by omega]

def loop : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => loop k (2*n+1)

theorem loop_eq (k n : ℕ) : loop k n + 1 = 2^k*(n+1) := by
  induction k generalizing n with
  | zero => simp [loop]
  | succ k ih =>
    rw [loop,ih,Nat.pow_succ,Nat.mul_assoc,show 2*n+1+1 = 2*(n+1) by omega]

theorem loop_ge (n : ℕ) : 2^n ≤ loop (n+1) n := by
  have h := loop_eq (n+1) n
  rw [Nat.pow_succ] at h
  have p : 2^n*2 ≤ 2^n*2*(n+1) := Nat.le_mul_of_pos_right (2^n*2) (Nat.succ_pos n)
  have := Nat.two_pow_pos n
  omega

theorem repeat_twice (h : Rooted (x ++ tiles lo (leaf 0) k)) (n : ℕ) :
    value (x ++ tiles lo (leaf 0) k) n = value x (loop k n) := by
  induction k generalizing n with
  | zero => simp [loop]
  | succ k ih =>
    rw [repeat_last] at h ⊢
    rw [twice h,ih (prefix_root h),loop]

def small := leaf 0 ++ leaf 0
abbrev padTail (k : ℕ) := tiles lo small k

theorem delay (h : Rooted (x ++ one lo small)) (n : ℕ) :
    value (x ++ one lo small) n = value x (loop (n+1) n) := by
  have u := horiz x (leaf 0)
  rw [value_lim h u,repeat_twice (u.rooted h n)]

theorem wait_many (h : Rooted (x ++ padTail k)) (n : ℕ) :
    ∃ m, tower k n ≤ m ∧ value (x ++ padTail k) n = value x m := by
  unfold padTail at h ⊢
  induction k generalizing n with
  | zero => exact ⟨n,le_rfl,by simp⟩
  | succ k ih =>
    rw [repeat_last] at h ⊢
    obtain ⟨m,p,q⟩ := ih (prefix_root h) (loop (n+1) n)
    refine ⟨m,?_,(delay h n).trans q⟩
    have e : tower k (2^n) = tower (k+1) n := by
      rw [← Nat.add_comm 1 k,← tower.compose]
      rfl
    exact e.symm.le.trans ((tower.rise k (loop_ge n)).trans p)

#print axioms delay
#print axioms wait_many

end
end SCG.Hardy
