import GM.Maximize

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Maximum Buchholz
open scoped Cardinal Ordinal

/-- The maximum really occurs on the quotient by mutual topological embedding. -/
theorem scg_maximum : IsGreatest (extensions subcubic) bmsOrdinal := by
  let _ := wf_subcubic
  exact maximum (fun x => Graph.Top.refl x.2)
    (fun _ _ _ u v => Graph.Top.trans u v) Relay.graphs scg_eq_psi
    ⟨0,id,fun _ => rfl⟩

theorem sscg_maximum : IsGreatest (extensions simple) bmsOrdinal := by
  let _ := wf_simple
  exact maximum (fun x => Graph.Top.refl x.val.2)
    (fun _ _ _ u v => Graph.Top.trans u v) Relay.simpleGraphs sscg_eq_psi
    (stars ⟨0,id,fun _ => rfl⟩)

/-- Both senses of order type, actual BM4 initial segment, and explicit collapse. -/
theorem maximal_answer :
    IsGreatest (extensions subcubic) scgOrdinal ∧
    IsGreatest (extensions simple) sscgOrdinal ∧
    scgOrdinal = sscgOrdinal ∧ sscgOrdinal = Ordinal.type earlier ∧
    Ordinal.type earlier =
      psi ↑(0 : ℕ) ((Cardinal.aleph ω).ord * ((Cardinal.aleph 3).ord + 1)) :=
  ⟨scg_eq_bm4.symm ▸ scg_maximum,sscg_eq_bm4.symm ▸ sscg_maximum,
    scg_eq_sscg,sscg_eq_bm4,explicit_endpoint⟩

#print axioms scg_maximum
#print axioms sscg_maximum
#print axioms maximal_answer

end
end SCG.GMT
