import HardyGM.Portray
import GM.Surfaces

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
/- Quantitative adaptation of GraphMinor, GM20 §10.
   See ../GM/LICENSE-GraphMinor for attribution and licence. -/
open GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph
open Set Topology
variable {A B : Type} {H : Hypergraph A B} {p q v e : ℕ} {r : Quad}

open GraphMinor.GM20 GraphMinor.GM20.GM17 SCG.GMT

theorem ContainsGrades.carries {T : Set GradedSurface} (c : ContainsGrades H p q T)
    {X Y : Type} {G : Hypergraph X Y} (P : Portrayal G)
    (small : P.warp ≤ p) (few : (cuffs P.S).encard ≤ q) (avoid : ¬CanBeDrawn P.S H) :
    ∃ K ∈ T, ∃ j : P.S ≃ₜ K.S, ∀ C ∈ cuffs P.S, K.ρ (j '' C) = P.warpAt C := by
  obtain ⟨U,⟨j⟩,all⟩ := c P.S P.isSurface P.connected few avoid
  let f (s : Set U.S) := if s ∈ cuffs U.S then P.warpAt (j.symm '' s) else 0
  have valid (s : Set U.S) : f s ≤ p ∧ (s ∉ cuffs U.S → f s = 0) := by
    by_cases h : s ∈ cuffs U.S
    · have g : j.symm '' s ∈ cuffs P.S := by
        rw [image_cuffs j.symm]
        exact ⟨s,h,rfl⟩
      exact ⟨(ite_eq_left h).le.trans ((P.warpAt_le_warp_of_mem g).trans small),
        fun k => (k h).elim⟩
    simp [f,h]
  refine ⟨U.withGrading f,all ⟨f,valid,rfl⟩,j,fun C h => ?_⟩
  have k : j '' C ∈ cuffs U.S := by
    rw [image_cuffs j]
    exact ⟨C,h,rfl⟩
  change f (j '' C) = _
  simp only [f,ite_eq_left k,symm_image_image]

def surfBudget (e : ℕ) (r : Quad) := Draw.drawBound e+r.2.1+r.1
def shellSurface (p : ℕ) := surfBudget (edgeCeiling p) (portrayalAt p)

theorem shellSurface_tame : Tame shellSurface :=
  ((draw edge_tame).add portrayal_tame.right.left.entry).add portrayal_tame.left.entry

theorem shells_of_portrait (u : Portrays (completeHypergraph (cliqueSize p)) r) :
    ∃ T : Set GradedSurface, 1 ≤ wrapThreshold (cliqueSize p) r ∧ T.Finite ∧
      T.ncard ≤ gradeCount (edgeCeiling p) r ∧
      (∀ K ∈ T, SurfaceBudget (surfBudget (edgeCeiling p) r) K) ∧
      Shells p (wrapThreshold (cliqueSize p) r) T := by
  have room : r.2.2.1 + 6*r.1 + 9 ≤ wrapThreshold (cliqueSize p) r := le_max_right _ _
  obtain ⟨T,finite,count,d,cap⟩ := catalog (isGraph_completeHypergraph _)
    (complete_edges (cliqueSize p)) r.1 r.2.1
  refine ⟨T,by omega,finite,count,cap,?_⟩
  intro x i S ht h
  obtain ⟨Z,a,b,P,c,q,m,t,w⟩ := lift_portrait (complete_vertices _) u ht h (avoids x S)
  let G := plain x
  let F : Portrayal (G.slash Z).G.toHypergraph := P
  let R := quotientTangle G.G.toHypergraph S Z
  have standing : Standing R (i-Z.ncard) r.1 (2*r.1+4) (6*r.1+8) F := by
    refine ⟨GM10.theorem_6_2_proof ht a (by omega),t,?_,c,by omega⟩
    exact ⟨by have l := w.1;omega,fun Y j h => w.2 Y j (h.trans (by omega))⟩
  have root : (G.slash Z).G.rootSet = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have m := (mem_slash_rootSet.mp hy).1
    change y ∈ ([] : List ℕ) at m
    simp at m
  obtain ⟨K,k,j,l⟩ := d.carries P c q m
  have reduced := standing.mono (r' := 2*r.1+3) (t' := 4*r.1+5) (by omega) (by omega)
  have shell := Portrayal.isShelled_of_standing root reduced
  exact ⟨Z,a,by omega,F.cellLocation,Portrayal.isFine_cellLocation,
    ⟨K,k,IsShelled.map (X := F.gradedOf) (Y := K) (ψ := j) l shell⟩,
      Portrayal.isLinkedTo_of_standing root standing⟩

theorem shell_bound_of_V
    (hV : ∀ a b c k, GM07.vModel a b c k ≤ GM07.vModelExplicit a b c k) (p : ℕ) :
    ∃ T : Set GradedSurface, 1 ≤ shellThreshold p ∧ T.Finite ∧ T.ncard ≤ shellCount p ∧
      (∀ K ∈ T, SurfaceBudget (shellSurface p) K) ∧ Shells p (shellThreshold p) T :=
  shells_of_portrait (r := portrayalAt p)
    (portray_explicit hV (isGraph_completeHypergraph _)
      (complete_vertices _) (complete_edges _))

#print axioms shells_of_portrait
#print axioms shell_bound_of_V
end Rates

end
end SCG.Hardy
