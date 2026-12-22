import HardyPeakSchedule
import GM.Hardy

namespace SCG.Hardy
open scoped Classical
noncomputable section


open SCG.GMT
variable {P : ℕ → ℕ}

/-- Conditional exact order and polynomial input equivalence after restricting
    the quantitative hypothesis to size records in the large cores. -/
theorem PeakCores.actual (e : PeakCores P) (u : Poly P) :
    scgOrdinal = bmsOrdinal ∧ PolyEq lengthSCG hardy ∧ PolyEq lengthSSCG hardy := by
  obtain ⟨t,_,a,b⟩ := e.growth u
  exact ⟨equality_iff.mpr t,a,b⟩

theorem PeakCores.actual_scale (e : PeakCores P) (u : Tame P) :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy := by
  obtain ⟨t,_,a,b⟩ := (e.convert u).scale_growth (u.add (Tame.const 7))
  exact ⟨equality_iff.mpr t,a,b⟩

theorem PeakSchedule.actual {B : ℕ → ℕ} (v : Tame B) (e : PeakSchedule P B) (u : Poly P) :
    scgOrdinal = bmsOrdinal ∧ PolyEq lengthSCG hardy ∧ PolyEq lengthSSCG hardy :=
  (PeakSchedule.cores v e).actual u

theorem PeakSchedule.actual_scale {B : ℕ → ℕ}
    (v : Tame B) (e : PeakSchedule P B) (u : Tame P) :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy :=
  (PeakSchedule.cores v e).actual_scale u

#print axioms PeakSchedule.actual
#print axioms PeakSchedule.actual_scale
#print axioms PeakCores.actual
#print axioms PeakCores.actual_scale

end
end SCG.Hardy
