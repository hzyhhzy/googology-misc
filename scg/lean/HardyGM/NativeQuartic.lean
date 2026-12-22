import HardyGM.NativeUnroll
import HardyGM.SCGHeight
import Mathlib.Tactic.Ring

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

theorem known_schedule {h n : ℕ} {l : List Code} {g : Code}
    (s : Explicit.Stack h charge) (v : ∀ y ∈ l, ¬subcubic g y)
    (q : l.Pairwise fun x y => ¬subcubic x y) (r : Quota charge n l) :
    ∃ t, Hardy.Plain (initial g (h+1) n) t ∧ n+l.length ≤ t.length := by
  obtain ⟨u,b,m,d⟩ := service (h := h+1)
    (fun i => (s.bound i).trans (tower.step h _).le) q r
  have p := b.mono (j := allowance g (h+1) (h+1) n) (Nat.le_add_left ..)
  obtain ⟨t,k,_,_,z⟩ := boost (d := h+1) (j := 0) (Nat.zero_add _) p (protect_zero m v)
  exact ⟨_,k,(Nat.add_le_add_left d n).trans (z (Nat.succ_pos _))⟩

theorem first_pace (n : ℕ) : (3*n+12)+(3*n+12) ≤ pace (n+1) := by
  have e : (3*(n+1)+12)^2 ≤ pace (n+1) :=
    Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n+1+1)
  rw [sq] at e
  exact le_trans (show _ ≤ (3*(n+1)+12)*2 by omega)
    ((Nat.mul_le_mul_left _ (by omega : 2 ≤ 3*(n+1)+12)).trans e)

theorem fast_certificate (n : ℕ) :
    ∃ t, Hardy.Plain (initial (guard n) 154 (n+1)) t ∧ endpoint n < t.length := by
  obtain ⟨B,fit⟩ := builder n
  let u : Trees := ⟨first n,first_rooted n⟩
  have e : u.val ≤ first n := le_rfl
  let x : Slice n := ⟨⟨job n u,job_normal e⟩,job_ceiling e⟩
  have q : x.val.val.count ≤ pace (n+1) := by
    change (job n u).count ≤ _
    rw [job_count,show u.val.count = 3*n+12 from first_count n]
    exact first_pace n
  have pen : Pending n x.val.val (fast u) := .add u e .done
  obtain ⟨t,a,_,c,d⟩ := landing_fast fit x (Nat.le_succ _) (Nat.le_succ n) q pen
  have ex : ∀ y ∈ t.map B.encode, ¬subcubic (guard n) y := by
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact B.excludes z
  obtain ⟨s,f,p⟩ := known_schedule Explicit.charge_elem ex (falls_bad a) c
  rw [List.length_map] at p
  refine ⟨s,f,?_⟩
  change fast u n < _
  omega

theorem quadratic (n : ℕ) : initial (guard n) 154 (n+1) ≤ (384*(n+42))^2 := by
  let t := n+42
  have g : gauge n = 66*t+17 := by unfold gauge t; omega
  have l : 42 ≤ t := by unfold t; omega
  have k : t ≤ t*t := Nat.le_mul_of_pos_right _ (by omega)
  have u : (gauge n+64)*gauge n ≤ (68*t)*(67*t) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_mul_mul_comm] at u
  rw [initial,guard_exact,Nat.mul_pow,sq (n+42)]
  unfold t at *
  omega

theorem quartic (n : ℕ) : initial (guard n) 154 (n+1) ≤ (66*(n+42))^4 := by
  apply (quadratic n).trans
  rw [show 4 = 2*2 from rfl,pow_mul]
  apply Nat.pow_le_pow_left
  have h : n+42 ≤ (n+42)^2 := Nat.le_pow (by decide)
  rw [Nat.mul_pow]
  omega

#print axioms quadratic

theorem lower_bound (n m : ℕ) (h : (66*(n+42))^4 ≤ m) :
    ∃ t, Hardy.Plain (m+1) t ∧ endpoint n < t.length := by
  obtain ⟨t,u,q⟩ := fast_certificate n
  exact ⟨_,u.mono ((quartic n).trans (h.trans (Nat.le_succ _))),q⟩

#print axioms fast_certificate
#print axioms quartic
#print axioms lower_bound

end Native
end
end SCG.Hardy
