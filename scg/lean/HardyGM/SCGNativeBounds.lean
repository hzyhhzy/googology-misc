import HardyGM.NativeLeft
import HardyGM.NativePolynomial
import HardyGM.SCGSandwich

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

open FGH

theorem fgh_right_tower : ∃ d, ∀ n m, tower (d*(n+1)^16) n ≤ m →
    n+lengthSCG n < alpha m := by
  obtain ⟨d,h⟩ := Native.height_bound
  refine ⟨d,fun n m v => ?_⟩
  obtain ⟨l,w,r⟩ := @scg_has wf_subcubic n
  change n+@scg wf_subcubic n < _
  rw [←r]
  exact h n m v l w

theorem fgh_right : ∃ d, ∀ n m, finite 3 (d*(n+1)^16) ≤ m →
    n+lengthSCG n < alpha m := by
  obtain ⟨d,h⟩ := Native.polynomial_bound
  refine ⟨d,fun n m v => ?_⟩
  obtain ⟨l,w,r⟩ := @scg_has wf_subcubic n
  change n+@scg wf_subcubic n < _
  rw [←r]
  exact h n m v l w

/-- The same native BMS hierarchy on both sides. No lower threshold. -/
theorem fgh_all : ∃ d, ∀ n, alpha (lowerInput n) < lengthSSCG n ∧
    lengthSSCG n ≤ lengthSCG n ∧ n+lengthSCG n < alpha (finite 3 (d*(n+1)^16)) := by
  obtain ⟨d,h⟩ := fgh_right
  exact ⟨d,fun n => ⟨fgh_root _,@simple_le wf_subcubic _,h _ _ le_rfl⟩⟩

theorem fgh_left_two (n : ℕ) (p : 44 ≤ n) :
    alpha n < lengthSSCG (finite 2 n) := fgh_quartic _ _ (Native.lower_two n p)

#print axioms fgh_right_tower
#print axioms fgh_all
#print axioms fgh_left_two

end
end SCG.GMT
