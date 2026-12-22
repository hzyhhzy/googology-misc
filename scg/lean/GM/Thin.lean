import GM.FreeFills
import GraphMinor.GM20.Section10c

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
/-- The restriction holds on any hulled heart, so a choice of heart
by the structural theorem does not discard the one-edge information. -/
def Thin (x : LargeCore p) (W : Set ℕ) (L : Set Part) :=
  (dirty x W L).ncard ≤ 2*W.ncard ∧
    ∀ {X : GradedSurface} {P' : Plain} {newEdge : Part → Option ℕ}
      {Γ : Painting X.S} {h : Hull Γ P'.G.toHypergraph},
      IsPatchworkHeart ((plain x).slash W) L newEdge P' → IsHulledBy P' h →
      ∀ c ∈ Γ.C, ¬Painting.IsBorder c → ∀ A ∈ L, h.cell c = newEdge A →
        A ∉ dirty x W L → Atom x A

theorem thin {k : ℕ} {𝒯 : PairSet} (w : W.Finite)
    (d : IsRootedLocation ((plain x).G.slash W) L)
    (g : GM10.IsTangle ((plain x).G.slash W).toHypergraph k 𝒯)
    (e : GM20.IsLinkedTo ((plain x).G.slash W) 𝒯 L) : Thin x W L := by
  refine ⟨dirty_count d w,?_⟩
  intro X P' newEdge Γ h a b c u j A m z y
  have n : clean x W A := Classical.byContradiction (fun v => y ⟨m,v⟩)
  have t := b.μ_internal c u j
  rw [z,a.μ_newEdge m] at t
  obtain ⟨r,f⟩ := card_of_march (X := X) u t
  have l := b.free_internal c u j
  rw [z,a.Δ_newEdge m] at l
  exact atom (d.isComplemented m) n (singleton_cell d g e m n f) r (fills_of_free l)

theorem to_hull {X : GradedSurface} (a : IsShelled X ((plain x).slash W) L) :
    ∃ P', HasPatchworkHeart ((plain x).slash W) L P' ∧ IsHulled X P' :=
  theorem_10_2_proof (isFree_slash (P := plain x) (fun e l => (plate x).free e l) W) rfl a

#print axioms thin
#print axioms to_hull

end Cells

end
end SCG.GMT
