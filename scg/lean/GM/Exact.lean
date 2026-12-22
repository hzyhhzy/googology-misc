import GM.GlobeBound

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Buchholz
open scoped Cardinal Ordinal

/-- Lean certificate for the original three-way equality. Neither
well-foundedness nor a bound for any excluded-minor class is assumed. -/
theorem exact_order : SCG.Exact :=
  exact_of_plane (fun p _ => Restored.plane_bound p)

theorem scg_eq_bm4 : scgOrdinal = bmsOrdinal := equality_iff.mpr exact_order

theorem sscg_eq_bm4 : sscgOrdinal = bmsOrdinal := scg_eq_sscg.symm.trans scg_eq_bm4

theorem scg_eq_psi :
    scgOrdinal = psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) :=
  scg_eq_bm4.trans explicit_endpoint

theorem sscg_eq_psi : sscgOrdinal = ψ 0 (Λ * (Ω₃ + 1)) :=
  sscg_eq_bm4.trans bms_eq_psi

/-- A bound at a strictly earlier cut for each finite exclusion. -/
theorem scg_cuts : ∀ p : ℕ, 5 ≤ p →
    ∃ n, Bounded (excluded p) (ψ 0 (Upper.budget (n+1))) :=
  equality_iff_cuts.mp scg_eq_bm4

/-- The displayed array is a genuine BM4 notation. Its strict
initial segment, the two graph ranks and the collapse have the same type. -/
theorem answer :
    Endpoint.matrix.val.raw =
      [[0,0,0],[1,1,1],[2,1,0],[1,1,0],[2,2,1],[3,2,0],[2,2,0],
       [3,3,1],[4,3,0],[3,3,0],[4,4,1],[5,3,0],[4,4,1]] ∧
    scgOrdinal = sscgOrdinal ∧ sscgOrdinal = Ordinal.type earlier ∧
    Ordinal.type earlier =
      psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) :=
  ⟨rfl,scg_eq_sscg,sscg_eq_bm4,explicit_endpoint⟩

#print axioms exact_order
#print axioms scg_eq_bm4
#print axioms sscg_eq_bm4
#print axioms scg_eq_psi
#print axioms sscg_eq_psi
#print axioms scg_cuts
#print axioms answer

end
end SCG.GMT
