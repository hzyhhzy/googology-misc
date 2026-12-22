import GM.PortModel
import GraphMinor.GM20.Assembled

/-! A direct application of the ordinary graph minor theorem.
No ordinal upper bound is inferred from termination here. -/

namespace SCG.GMT

theorem good : GoodPairs simple := by
  intro x
  obtain ⟨i,j,l,h⟩ := GraphMinor.GM20.graph_minor_theorem_assembled
    (fun n => chart (x n)) (fun _ => finite_nodes _) (fun _ => finite_edges _)
  exact ⟨i,j,l,reflects _ _ h⟩

theorem wf_simple : IsWellFounded _ (Next simple) := good.wf
theorem wf_subcubic : IsWellFounded _ (Next subcubic) := wf_iff.mpr wf_simple

theorem ranks_equal :
    letI := wf_subcubic
    letI := wf_simple
    mot subcubic = mot simple := mot_simple wf_subcubic

#print axioms wf_subcubic
#print axioms ranks_equal

end SCG.GMT
