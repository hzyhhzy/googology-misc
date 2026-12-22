import HardyGM.Basic
import GraphMinor.GM17.Section13b

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor.GM17

def sigmaCost (_ _ _ p _ : ℕ) := 2*p+7

theorem max_constant (c n : ℕ) : maxRange (n+1) (fun _ => c) = c := by
  induction n with
  | zero => change max 0 c = c;omega
  | succ n ih =>
    change max (maxRange (n+1) (fun _ => c)) c = c
    rw [ih,max_self]

theorem sigma_value (p h z : ℕ) :
    sigmaBoundExplicit sigmaCost p h z = 2*p+7 := by
  simp only [sigmaBoundExplicit,sigmaCost,max_constant]

def excess (p : ℕ) := max 3 (2*p+2) + 1

theorem iter_sigma (p h z m : ℕ) :
    let st := (theorem_13_3_step sigmaCost p h)^[m] (0,z)
    st.2 = z + m*(2*p+7) ∧ st.1 ≤ st.2 + excess p := by
  induction m with
  | zero =>
    change z = z + 0*(2*p+7) ∧ 0 ≤ _
    rw [Nat.zero_mul,Nat.add_zero]
    exact ⟨rfl,Nat.zero_le _⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [theorem_13_3_step,sigma_value,excess] at ih ⊢
    rw [Nat.succ_mul m (2*p+7)]
    omega

theorem sigma_formula (p h z : ℕ) :
    theorem_13_3_bound sigmaCost p h z =
    (z+h*(2*p+7)+(2*p+7)+excess p,z+h*(2*p+7)) := by
  have t := iter_sigma p h z h
  simp only [theorem_13_3_bound,theorem_13_3_iter,sigma_value,excess] at t ⊢
  exact Prod.ext (by omega) t.1

theorem sigma_upper (p h z : ℕ) :
    (theorem_13_3_bound sigmaCost p h z).1 ≤ z+h*(2*p+7)+(4*p+13) := by
  rw [sigma_formula]
  unfold excess
  dsimp
  omega

#print axioms sigma_formula
#print axioms sigma_upper
end Rates

end
end SCG.Hardy
