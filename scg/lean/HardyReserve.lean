import HardyWide
import HardyTame

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace pulse
variable {k b m j : ℕ} {f : ℕ → ℕ}

theorem exp_step (d : 2 ≤ k) (p : 0 < m) : 2^pulse k m ≤ pulse (k+1) m :=
  (exp d _).trans (twice k p)

theorem double (t : ℕ) : t+t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have q := Nat.lt_two_pow_self (n := n)
    omega

theorem square (d : 2 ≤ k) (p : 0 < m) :
    (pulse k m+1)*(pulse k m+1) ≤ pulse (k+2) m := by
  let x := pulse k m
  have a : x+1 ≤ 2^x := Nat.lt_two_pow_self
  apply le_trans (Nat.mul_le_mul a a)
  rw [← Nat.pow_add]
  have t := (double x).trans (exp_step d p)
  exact (Nat.pow_le_pow_right Nat.zero_lt_two t).trans (exp_step (by omega) p)

theorem cover (r : ∀ t, f t ≤ pulse k (t+1)) (p : k+6 ≤ m) (d : b ≤ m) (e : j ≤ m) :
    (k+6)*f b + (k+5) + (j+1) ≤ pulse (k+4) m := by
  have u : 0 < m := by omega
  let x := pulse (k+2) m
  have a : m < x := above _ _
  have c : f b ≤ x := (r b).trans ((mono k (Nat.succ_le_succ d)).trans
    ((next k u).trans (step ..)))
  have q := Nat.mul_le_mul (show k+6 ≤ x by omega) c
  apply le_trans _ (square (k := k+2) (by omega) u)
  change _ ≤ (x+1)*(x+1)
  rw [Nat.mul_add, Nat.add_mul x 1 x,Nat.one_mul,Nat.mul_one]
  omega

end pulse

#print axioms pulse.cover

end
end SCG.Hardy
