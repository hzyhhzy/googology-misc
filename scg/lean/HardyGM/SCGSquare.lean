import HardyGM.SCGFast
import HardyGM.DirectLower

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

open FGH

namespace FGH

def root (n : ℕ) : ℕ := n.sqrt / 94 - 43

theorem affordable (n : ℕ) (p : 20 ≤ n) : (94*(n+43))^2 ≤ finite 2 n := by
  change _ ≤ pulse 2 n
  induction n, p using Nat.le_induction with
  | base =>
    have h := Native.pulse_two 20
    omega
  | succ n _ ih =>
    have t : 4*(94*(n+1+43)) ≤ 5*(94*(n+43)) := by omega
    have s := Nat.pow_le_pow_left t 2
    rw [Nat.mul_pow,Nat.mul_pow 5] at s
    have z := Native.pulse_twice n
    omega

end FGH

theorem fgh_square (n m : ℕ) (h : (94*(n+43))^2 ≤ m+1) :
    alpha n < lengthSSCG m := by
  obtain ⟨l,a,b⟩ := Start.certificate n
  exact b.trans_le (@sscg_max wf_subcubic m l (a.mono h))

theorem fgh_sqrt (m : ℕ) : alpha (root m) < lengthSSCG m := by
  by_cases e : root m = 0
  · rw [e,alpha,Native.endpoint_zero]
    exact sscg_two _
  have w : 94*(root m+43) ≤ m.sqrt := by unfold root at *; omega
  exact fgh_square _ _ ((Nat.pow_le_pow_left w 2).trans ((Nat.sqrt_le' _).trans (Nat.le_succ _)))

theorem fgh_two (n : ℕ) (p : 20 ≤ n) : alpha n < lengthSSCG (finite 2 n) :=
  fgh_square _ _ ((affordable n p).trans (Nat.le_succ _))

theorem fgh_twenty (n : ℕ) : alpha n < lengthSSCG (finite 2 (n+20)) :=
  fgh_square _ _ ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 94
    (Nat.add_le_add_right (Nat.le_add_right n 20) 43)) 2).trans
    ((affordable _ (Nat.le_add_left ..)).trans (Nat.le_succ _)))

theorem fgh_sqrt_bounds : ∃ d, ∀ n, alpha (root n) < lengthSSCG n ∧
    lengthSSCG n ≤ lengthSCG n ∧ n+lengthSCG n < alpha (finite 3 (d*(n+1)^16)) := by
  obtain ⟨d,h⟩ := fgh_right
  exact ⟨d,fun n => ⟨fgh_sqrt _,@simple_le wf_subcubic _,h _ _ le_rfl⟩⟩

#print axioms fgh_square
#print axioms fgh_sqrt
#print axioms fgh_sqrt_bounds
#print axioms fgh_two
#print axioms fgh_twenty

end
end SCG.GMT
