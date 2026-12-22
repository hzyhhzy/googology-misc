import GM.Unconditional
import HardyNormal
import HardyFree

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Hardy

def lengthSCG := @Hardy.scg wf_subcubic
def lengthSSCG := @Hardy.sscg wf_subcubic

theorem hardy_lower : ∃ h, ∀ n,
    hardy n ≤ lengthSSCG (parameter h n) ∧ lengthSSCG (parameter h n) ≤ lengthSCG (parameter h n) :=
  @Hardy.lower wf_subcubic

theorem length_equiv : PolyEq lengthSSCG lengthSCG := @Hardy.simple_equiv wf_subcubic

theorem hh_criterion :
    (PolyEq lengthSCG hardy ↔ StandardPoly) ∧
    (PolyEq lengthSSCG hardy ↔ StandardPoly) :=
  ⟨@growth_names_iff wf_subcubic,(@growth_simple_iff wf_subcubic).trans standard_iff⟩

theorem joint_result {P r} (e : FreeControl P r) (m : Poly P) :
    scgOrdinal = bmsOrdinal ∧ PolyEq lengthSCG hardy ∧ PolyEq lengthSSCG hardy := by
  obtain ⟨t,w,a,b⟩ := e.growth m
  exact ⟨equality_iff.mpr t,a,b⟩

#print axioms hardy_lower
#print axioms length_equiv
#print axioms hh_criterion
#print axioms joint_result

end
end SCG.GMT
