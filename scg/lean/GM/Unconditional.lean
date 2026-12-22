import GM.WellFounded
import SCGOrdinalCuts
import GM.CubicPatch

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Buchholz
open scoped Cardinal Ordinal

/-- Both definitions include the graph minor theorem proof. -/
def scgOrdinal := @mot Code subcubic wf_subcubic
def sscgOrdinal := @mot SimpleCode simple wf_simple

theorem scg_eq_sscg : scgOrdinal = sscgOrdinal := ranks_equal

theorem bms_le_scg : bmsOrdinal ≤ scgOrdinal := by
  letI := wf_subcubic
  exact Relay.lower

theorem candidate_le_sscg : candidate ≤ sscgOrdinal := by
  letI := wf_simple
  exact Relay.simple_lower

theorem certified :
    bmsOrdinal = psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) ∧
    bmsOrdinal ≤ scgOrdinal ∧ scgOrdinal = sscgOrdinal :=
  ⟨explicit_endpoint,bms_le_scg,scg_eq_sscg⟩

theorem equality_iff : scgOrdinal = bmsOrdinal ↔ Exact := by
  letI := wf_subcubic
  rw [exact_iff_subcubic,bounded_iff]
  exact ⟨fun h => h.le,fun h => le_antisymm h bms_le_scg⟩

theorem equality_of_patches (h : ∀ p, 5 ≤ p → BoundInput p) :
    scgOrdinal = bmsOrdinal :=
  equality_iff.mpr (Upper.of_cores_above_four (fun p l => toCore (h p l)))

theorem equality_iff_cuts :
    scgOrdinal = bmsOrdinal ↔ ∀ p : ℕ, 5 ≤ p →
      ∃ n, Bounded (excluded p) (ψ 0 (Upper.budget (n+1))) :=
  equality_iff.trans Upper.exact_iff_finite_cut

#print axioms certified
#print axioms candidate_le_sscg
#print axioms equality_of_patches
#print axioms equality_iff_cuts

end
end SCG.GMT
