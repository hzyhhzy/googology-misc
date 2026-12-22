import HardyGM.FlexPrimitive

namespace SCG.GMT
open SCG.Hardy
open scoped Classical
noncomputable section

/-- SCG, SSCG and the native Hardy hierarchy at the BM4 endpoint agree
under primitive recursive rescaling of their inputs. -/
theorem scg_growth :
    ∃ P : ℕ → ℕ, Nat.Primrec P ∧ ∀ n,
      (lengthSSCG n ≤ lengthSCG n ∧ lengthSCG n ≤ hardy (P n)) ∧
      (hardy n ≤ lengthSSCG (P n) ∧ lengthSSCG (P n) ≤ lengthSCG (P n)) := by
  obtain ⟨P,r,h⟩ := Flex.primitive_scale
  refine ⟨P,r,fun n => ?_⟩
  obtain ⟨a,b⟩ := h n (P n) le_rfl
  exact ⟨⟨@simple_le wf_subcubic n,(Nat.le_add_left ..).trans a⟩,
    b,@simple_le wf_subcubic (P n)⟩

#print axioms scg_growth

end
end SCG.GMT
