import HardyGM.SCGGrowth

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

namespace FGH

/-- The n+1 iteration convention, starting at n. -/
abbrev finite (k n : ℕ) := pulse k n

def omega (n : ℕ) := finite n n

theorem finite_zero (n : ℕ) : finite 0 n = n+1 := rfl

theorem repeat_iterate (f : ℕ → ℕ) (k x : ℕ) : repeatFrom f k x = f^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem finite_succ (k n : ℕ) :
    finite (k+1) n = (finite k)^[n+1] n :=
  repeat_iterate (pulse k) (n+1) n

end FGH

/-- One *fixed* finite subscript works for both comparisons, for all n ≥ 1. -/
theorem scg_fixed_fgh :
    ∃ k, ∀ n ≥ 1, ∀ m ≥ FGH.finite k n,
      (lengthSSCG n ≤ lengthSCG n ∧ n+lengthSCG n ≤ hardy m) ∧
      (hardy n ≤ lengthSSCG m ∧ lengthSSCG m ≤ lengthSCG m) := by
  obtain ⟨k,h⟩ := Flex.joint_scale
  refine ⟨k+1,fun n e m a => ?_⟩
  obtain ⟨b,c⟩ := h n m ((pulse.next k e).trans a)
  exact ⟨⟨@simple_le wf_subcubic n,b.1⟩,c⟩

theorem scg_omega_fgh :
    ∃ N, ∀ n ≥ N,
      (lengthSSCG n ≤ lengthSCG n ∧ lengthSCG n ≤ hardy (FGH.omega n)) ∧
      (hardy n ≤ lengthSSCG (FGH.omega n) ∧
        lengthSSCG (FGH.omega n) ≤ lengthSCG (FGH.omega n)) := by
  obtain ⟨k,h⟩ := scg_fixed_fgh
  refine ⟨k+1,fun n e => ?_⟩
  have a := h n (by omega) (FGH.omega n) (pulse.height (by omega : k ≤ n) _)
  exact ⟨⟨a.1.1,(Nat.le_add_left ..).trans a.1.2⟩,a.2⟩

#print axioms FGH.finite_succ
#print axioms scg_fixed_fgh
#print axioms scg_omega_fgh

end
end SCG.GMT
