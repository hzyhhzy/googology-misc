import HardyGM.Arbitrary
import GraphMinor.GM19.FreeFrame
import GraphMinor.GM19.Section5o

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Φ : Frame S} {Γ : GM19.Painting S}
/-- The exact number of boundary arcs among finite marks, allowing marks
    strictly inside the surface as well as marks on the cuffs. -/
theorem arcs_count (hS : IsSurface S) {N : Set S} (hN : N.Finite)
    (h2 : ∀ C : cuffs S, ∃ p ∈ N ∩ C.1, ∃ q ∈ N ∩ C.1, p ≠ q) :
    (arcComponentsIn (bd S \ N)).ncard = (N ∩ bd S).ncard := by
  have hf : (N ∩ bd S).Finite := hN.inter_of_left _
  have hh : ∀ C : cuffs S, ∃ p ∈ (N ∩ bd S) ∩ C.1,
      ∃ q ∈ (N ∩ bd S) ∩ C.1, p ≠ q := by
    intro C
    obtain ⟨p,hp,q,hq,h⟩ := h2 C
    exact ⟨p,⟨⟨hp.1,cuff_subset_bd C hp.2⟩,hp.2⟩,q,
      ⟨⟨hq.1,cuff_subset_bd C hq.2⟩,hq.2⟩,h⟩
  have ha : ∀ s ∈ arcComponentsIn (bd S \ (N ∩ bd S)),
      IsArcMarch hS false s (arcMarch hS false s) := by
    intro s hs
    obtain ⟨C,a,b,hab,hba,he,-⟩ := exists_arc_of_mem hS (cuffPar hS) hf hh hs
    exact arcMarch_spec _ _ hab hba he
  let Φ : Frame S := {
    V := N ∩ bd S, γ := arcMarch hS false, isLong := fun _ => False
    V_subset := inter_subset_right, finite_V := hf
    finite_sides := finite_arcComponentsIn_bd hS hf hh
    side_shape := fun _ h => arc_shape hS hf hh h
    γ_nodup := fun s h => (ha s h).nodup, γ_set := fun s h => (ha s h).set_eq
    long_disjoint := fun _ _ _ _ _ h => h.elim }
  have hd : bd S \ N = bd S \ (N ∩ bd S) := by ext x; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [hd]
  exact Frame.ncard_sides hS Φ

/-- No restriction is imposed on isolated vertices away from the boundary. -/
theorem border_count (hS : IsSurface S) (h : Γ.Fits Φ) :
    (Γ.V ∩ bd S).ncard ≤ Γ.E.ncard := by
  have ht : ∀ C : cuffs S, ∃ p ∈ Γ.V ∩ C.1, ∃ q ∈ Γ.V ∩ C.1, p ≠ q := by
    intro C
    obtain ⟨p,hp,q,hq,hn⟩ := Frame.two_on_cuff hS Φ C
    exact ⟨p,⟨h.V_subset hp.1,hp.2⟩,q,⟨h.V_subset hq.1,hq.2⟩,hn⟩
  rw [← arcs_count hS Γ.finite_V ht]
  refine ncard_le_ncard ?_ Γ.finite_edges
  intro e he
  obtain ⟨x,hx⟩ := he.1
  have hs : e ⊆ Γ.U \ Γ.V := fun _ hw =>
    ⟨Γ.bd_subset (he.2.1 hw).1,(he.2.1 hw).2⟩
  have hp := GM07.pathComponentIn_mem_arcComponentsIn (hs hx)
  have hu := he.2.2.1.subset_pathComponentIn hx hs
  have hb := (Γ.border_edge _ hp ⟨x,hu hx,(he.2.1 hx).1⟩).2
  have heq := he.2.2.2 _ (fun y hy => ⟨hb hy,(hp.2.1 hy).2⟩) hp.2.2.1 hu
  exact heq ▸ hp

end Rates.Features
end
end SCG.Hardy
