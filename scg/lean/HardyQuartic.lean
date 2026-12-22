import HardyLengths
import HardyLower

namespace SCG.Hardy
open Graph
open scoped Classical
noncomputable section

open Relay

def gauge (n : ℕ) := 11*(6*n+252)+17
def parameter (h n : ℕ) := 32*(23+(gauge n+64)*gauge n)+4*h+64*(n+1)-1

theorem rows (n : ℕ) : (palette n).M = gauge n := by
  change Loom.compact (startBudget n)+1 = _
  have m : Cylinder.Scale.m (startBudget n) = 6*n+252 := by
    change 3*(64+2*(3+(n+3)+3))+6 = _
    omega
  unfold Loom.compact gauge
  rw [m]

theorem guard_exact (n : ℕ) : (guard n).1 = 2*(23+(gauge n+64)*gauge n) := by
  rw [guard_size,Drum.Palette.n,rows,table_size]
  rfl

theorem first_budget (h n : ℕ) : beginAt h n = parameter h n + 1 := by
  unfold beginAt initial parameter
  rw [guard_exact]
  omega

/-- An explicit lower bound expressed without using well-quasi-ordering. -/
theorem lower_certificate : ∃ h, ∀ n, ∃ t, Plain (parameter h n+1) t ∧ hardy n ≤ t.length := by
  obtain ⟨h,g⟩ := lower_run
  exact ⟨h,fun n => by rw [← first_budget]; exact g n⟩

theorem lower [IsWellFounded _ (Next subcubic)] :
    ∃ h, ∀ n, hardy n ≤ sscg (parameter h n) ∧ sscg (parameter h n) ≤ scg (parameter h n) := by
  obtain ⟨h,g⟩ := lower_certificate
  refine ⟨h,fun n => ?_⟩
  obtain ⟨t,p,q⟩ := g n
  exact ⟨q.trans (sscg_max _ t p),simple_le _⟩

#print axioms lower_certificate
#print axioms lower

end
end SCG.Hardy
