import GM.CoreTangles
import GraphMinor.GM20.Section10l

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM20 GraphMinor.GM10

abbrev Plain := GM18.UnlabeledPatchwork ℕ (Option ℕ)
abbrev Part := RootedHypergraph ℕ (Option ℕ)
abbrev PairSet := Set (Hypergraph ℕ (Option ℕ) × Hypergraph ℕ (Option ℕ))

abbrev plain (x : LargeCore p) : Plain := (patch x).relabel (fun _ => ())

theorem avoids (x : LargeCore p) (𝒯 : PairSet) :
    ¬GM17.ControlsMinor (plain x).G.toHypergraph 𝒯 (completeHypergraph (lineLimit p)) :=
  fun h => no_clique x (hasCliqueMinor_of_controlsMinor h)

def Shells (p θ : ℕ) (S : Set GradedSurface) : Prop :=
  ∀ (x : LargeCore p) (k : ℕ) (𝒯 : PairSet),
    IsTangle (plain x).G.toHypergraph k 𝒯 → θ ≤ k →
    ∃ W ⊆ (plain x).G.vertexSet, W.ncard < θ ∧ ∃ L : Set Part,
      IsFine ((plain x).G.slash W) L ∧ (∃ X ∈ S, IsShelled X ((plain x).slash W) L) ∧
      IsLinkedTo ((plain x).G.slash W) (quotientTangle (plain x).G.toHypergraph 𝒯 W) L

/-- One threshold and one finite set of graded surfaces work for all
cores at this forbidden clique, independently of all label choices. -/
theorem shells (p : ℕ) : ∃ θ S, 1 ≤ θ ∧ S.Finite ∧ Shells p θ S := by
  obtain ⟨θ,S,h,g,d⟩ := GM20.theorem_10_3_proof.{0,0}
    (completeHypergraph (lineLimit p)) (isGraph_completeHypergraph _)
  exact ⟨θ,S,h,g,fun x k L c a =>
    d (plain x) (fun e l => (plate x).free e l) rfl k L c a (avoids x L)⟩

#print axioms avoids
#print axioms shells

end
end SCG.GMT
