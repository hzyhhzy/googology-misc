import HardyGM.Shells
import GraphMinor.GM07.ExplicitWProof

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph
open Set Topology
variable {A B : Type} {H : Hypergraph A B} {p q v e : ℕ} {r : Quad}

open GraphMinor.GM20 SCG.GMT

theorem v_cert (a b c k) : GM07.vModel a b c k ≤ GM07.vModelExplicit a b c k :=
  GM07.vModel_le_vModelExplicit_of GM07.wExplicitStatement_holds a b c k

theorem shells_tame (p : ℕ) :
    ∃ T : Set GradedSurface, 1 ≤ shellThreshold p ∧ T.Finite ∧ T.ncard ≤ shellCount p ∧
      (∀ K ∈ T, SurfaceBudget (shellSurface p) K) ∧ Shells p (shellThreshold p) T := shell_bound_of_V v_cert p

theorem shells_common :
    ∃ k, ∀ p, ∃ (θ : ℕ) (T : Set GradedSurface), 1 ≤ θ ∧ θ ≤ pulse k (p+1) ∧
      T.Finite ∧ T.ncard ≤ pulse k (p+1) ∧ (∀ K ∈ T, SurfaceBudget (pulse k (p+1)) K) ∧
      Shells p θ T := by
  obtain ⟨k,t,c⟩ := shellThreshold_tame.both (shellCount_tame.max shellSurface_tame)
  refine ⟨k,fun p => ?_⟩
  obtain ⟨T,w,g,e,cap,d⟩ := shells_tame p
  exact ⟨_,T,w,t p,g,e.trans ((le_max_left ..).trans (c p)),
    fun K y => (cap K y).more ((le_max_right ..).trans (c p)),d⟩

#print axioms shells_tame
#print axioms shells_common
end Rates

end
end SCG.Hardy
