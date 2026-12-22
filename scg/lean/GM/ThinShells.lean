import GM.Thin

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
open GM10

/-- Uniform version for the entire fixed-clique stratum. The quantitative
conclusion concerns original edges, before any labelling of the heart. -/
theorem thin_shells (p : ℕ) : ∃ (θ : ℕ) (S : Set GradedSurface), 1 ≤ θ ∧ S.Finite ∧
    ∀ (x : LargeCore p) (k : ℕ) (𝒯 : PairSet),
      IsTangle (plain x).G.toHypergraph k 𝒯 → θ ≤ k →
      ∃ W ⊆ (plain x).G.vertexSet, W.ncard < θ ∧ ∃ L : Set Part,
        IsFine ((plain x).G.slash W) L ∧
        GM20.IsLinkedTo ((plain x).G.slash W) (quotientTangle (plain x).G.toHypergraph 𝒯 W) L ∧
        Thin x W L ∧ ∃ X ∈ S, ∃ P', HasPatchworkHeart ((plain x).slash W) L P' ∧
          IsHulled X P' := by
  obtain ⟨θ,S,t,f,u⟩ := shells p
  refine ⟨θ,S,t,f,?_⟩
  intro x k 𝒯 g a
  obtain ⟨W,w,z,L,m,⟨X,v,b⟩,l⟩ := u x k 𝒯 g a
  obtain ⟨P',⟨q,r⟩,s⟩ := to_hull b
  have o := GM10.theorem_6_2_proof g w (z.trans_le a)
  have d := thin (x := x) ((plain x).G.vertexSet_finite.subset w) r.isRootedLocation o l
  exact ⟨W,w,z,L,m,l,d,X,v,P',⟨q,r⟩,s⟩

#print axioms thin_shells

end Cells

end
end SCG.GMT
