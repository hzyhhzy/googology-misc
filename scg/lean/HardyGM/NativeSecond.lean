import HardyGM.NativeFGH
import Mathlib.Tactic.Ring

namespace SCG.Hardy
open scoped Classical
noncomputable section
open F
namespace Native

theorem repeat_one (k n : ℕ) :
    repeatFrom (pulse 1) k n + 1 = 2^k*(n+1) := by
  induction k with
  | zero => simp [repeatFrom]
  | succ k ih =>
    rw [repeatFrom.last,pulse.initial,Nat.pow_succ]
    rw [show 2*repeatFrom (pulse 1) k n + 1 + 1 =
      2*(repeatFrom (pulse 1) k n+1) by omega,ih]
    ring

theorem pulse_two (n : ℕ) : pulse 2 n + 1 = 2^(n+1)*(n+1) :=
  repeat_one (n+1) n

theorem two_elementary : Elementary (pulse 2) := by
  have a := Elementary.var.add (Elementary.const 1)
  exact (a.exp.mul a).of_le fun n => (Nat.le_succ _).trans_eq (pulse_two n)

theorem pulse_twice (n : ℕ) : 2*(pulse 2 n+1) ≤ pulse 2 (n+1)+1 := by
  rw [pulse_two,pulse_two,Nat.pow_succ _ (n+1),← Nat.mul_assoc,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem quartic_double (n : ℕ) : (66*(n+1+42))^4 ≤ 2*(66*(n+42))^4 := by
  have t : 8*(66*(n+1+42)) ≤ 9*(66*(n+42)) := by omega
  have s := Nat.pow_le_pow_left t 4
  rw [Nat.mul_pow,Nat.mul_pow 9] at s
  omega

theorem lower_two (n : ℕ) (p : 44 ≤ n) : (66*(n+42))^4 ≤ pulse 2 n := by
  induction n, p using Nat.le_induction with
  | base =>
    have s := pulse_two 44
    omega
  | succ n _ ih =>
    have a := quartic_double n
    have z := pulse_twice n
    omega

#print axioms pulse_two
#print axioms lower_two

end Native
end
end SCG.Hardy
