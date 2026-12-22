import HardyGM.FlexGrowth
import HardyScaleRec

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz
namespace Flex

variable {A B : Type} {R : A → A → Prop} {N : A → ℕ} {l : List A}
  {f g P : ℕ → ℕ} {m n k r j p b d : ℕ}

open GMT
open scoped Ordinal

theorem primitive_scale :
    ∃ V, Nat.Primrec V ∧ ∀ n m, V n ≤ m →
      n+lengthSCG n ≤ hardy m ∧ hardy n ≤ lengthSSCG m := by
  obtain ⟨k,h⟩ := joint_scale
  exact ⟨_,(pulse_prim k).comp Nat.Primrec.succ,
    fun n m b => ⟨(h n m b).1.1,(h n m b).2.1⟩⟩

theorem epsilon :
    (ω ^ scgOrdinal = scgOrdinal) ∧ (ω ^ sscgOrdinal = sscgOrdinal) ∧
    (ω ^ bmsOrdinal = bmsOrdinal) := by
  rw [← scg_eq_sscg,growth.1,bms_eq_psi]
  exact ⟨candidate_epsilon,candidate_epsilon,candidate_epsilon⟩

#print axioms primitive_scale
#print axioms epsilon

end Flex
end
end SCG.Hardy
