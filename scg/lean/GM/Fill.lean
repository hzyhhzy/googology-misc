import GM.NoLargeSide
import GraphMinor.GM20.Section9f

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


def Fills (A : Part) (V : Set ℕ) : Prop :=
  ∀ K : (⊤ : SimpleGraph ℕ).Subgraph, IsGrouping V K → K.verts = V →
    ∃ C : SimpleGraph ℕ, C ≤ A.toHypergraph.skeleton ∧ ∀ x ∈ K.verts, ∀ y ∈ K.verts, x ≠ y →
      (C.Reachable x y ↔ K.Adj x y)

theorem Fills.inc {v : ℕ} {V : Set ℕ} (h : Fills A V) (d : 2 ≤ V.ncard)
    (u : v ∈ V) : ∃ e, A.Inc e v := by
  obtain ⟨C,c,p⟩ := h _ (completeSubgraph_isGrouping V) rfl
  have f : ∃ y ∈ V, y ≠ v := by
    by_contra t
    have k : V ⊆ {v} := fun y a => Classical.byContradiction fun b => t ⟨y,a,b⟩
    have z := Set.ncard_le_ncard k
    simp at z
    omega
  obtain ⟨y,w,n⟩ := f
  have r := (p _ w _ u n).mpr ⟨w,u,n⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at r
  cases r with
  | refl => exact (n rfl).elim
  | tail _ a =>
    obtain ⟨_,e,_,b⟩ := c a
    exact ⟨e,b⟩

theorem card_of_march {X : GradedSurface} {Γ : Painting X.S} {c : Set X.S}
    {f : X.S → ℕ} (m : c ∈ Γ.C) (e : A.roots = (Γ.γ c).map f) :
    2 ≤ A.rootSet.ncard ∧ A.roots.length ≤ 3 := by
  rw [RootedHypergraph.ncard_rootSet,e,List.length_map,Side.length_γ (X := X) m]
  rcases (Γ.cell_size _ m).2 with a|a <;> omega

#print axioms Fills.inc
#print axioms card_of_march

end Cells

end
end SCG.GMT
