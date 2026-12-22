import GM.Atom

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM18 GraphMinor.GM20
namespace Cells
variable {A B : Part} {W : Set ℕ} {L : Set Part}
theorem connected_iff {H : (⊤ : SimpleGraph ℕ).Subgraph} {a b} (z : a ∈ H.verts) :
    ConnectedIn H a b ↔ H.spanningCoe.Reachable a b := by
  constructor
  · intro h
    obtain ⟨u,v,r⟩ := connectedIn_iff.mp h
    let m : H.coe →g H.spanningCoe := ⟨Subtype.val, fun e => e⟩
    exact r.map m
  intro h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ConnectedIn.refl z
  | tail _ e ih => exact ih.trans (connectedIn_of_adj e)

theorem fills_of_free {U : Plain} (f : (feasibleGroupings (U.restrict A)).IsFree) :
    Fills A A.rootSet := by
  intro K k e
  obtain ⟨_,_,H,h,r⟩ : IsFeasibleGrouping (U.restrict A) K := f K k e
  refine ⟨H.spanningCoe, fun _ _ g => h.adj_imp_skeleton_adj g,?_⟩
  rw [e]
  intro a u b v n
  have z : a ∈ H.verts := by rw [h.verts_eq]; exact A.roots_subset _ u
  exact (connected_iff z).symm.trans (r a u b v n)

#print axioms fills_of_free

end Cells

end
end SCG.GMT
