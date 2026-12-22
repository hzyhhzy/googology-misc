import GM.MarkedCells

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
open Set Halls.Marked
variable {Hot : Set (Option ℕ)} {θ K : ℕ} {X : GradedSurface}

theorem marked_shells (p K : ℕ) :
    ∃ (θ : ℕ) (𝓕 : Set (Form ℕ (Option ℕ))), 1 ≤ θ ∧ Rated 𝓕 ∧
      ∀ x : LargeCore p, ∀ Hot, ((plain x).G.edgeSet \ Hot).ncard ≤ K →
        Covers 𝓕 θ (plain x) Hot := by
  obtain ⟨θ,S,u,f,a⟩ := thin_shells p
  refine ⟨θ,_,u,types f (2*θ+K),?_⟩
  intro x Hot c t 𝒯 g b
  obtain ⟨W,w,z,L,m,v,h,X,q,Q,⟨e,d⟩,r⟩ := a x t 𝒯 g b
  obtain ⟨B,y,j⟩ := mark_heart m h d r z c
  exact ⟨W,w,z,L,m,v,B,mem_biUnion q y,j⟩

/-- A sufficient condition on the labels of the original quotient, before
any tangle, surface, or representation of a patchwork heart is selected. -/
def Ready (U : Family P (Ink p)) (K : ℕ) (s : P.Pt) (x : LargeCore p) :=
  ∃ Hot : Set (Option ℕ), ((patch x).G.edgeSet \ Hot).ncard ≤ K ∧
    ∀ e ∈ Hot, U.on s ((patch x).φ e)

theorem price [WellQuasiOrderedLE (Ink p)] {D : Family P (LargeCore p)}
    {A : Motion (Ink p)} {Z U : Family P (Ink p)} (a : Offer A Z U)
    (g : ∀ s x, D.on s x → uses Z s (patch x))
    (h : ∀ s x, D.on s x → Ready U K s x) :
    Fixed D (A.sim patch) := by
  obtain ⟨θ,𝓕,l,c,q⟩ := marked_shells p K
  apply high_iff.mp
  refine c.linked l a g (fun _ x _ => (plate x).free) (fun _ _ _ => by
    ext v
    change v ∈ ([] : List ℕ) ↔ v ∈ (∅ : Set ℕ)
    simp)
    (fun _ _ _ => rfl) (fun _ x _ => ⟨_,(plate x).edge none⟩) ?_ ?_
  · rintro s x _ v ⟨i,k,rfl⟩
    exact ⟨key i,i,k,rfl,rfl⟩
  intro s x d
  obtain ⟨Hot,n,t⟩ := h s x d
  exact ⟨Hot,sparse x Hot,t,q _ _ n⟩

#print axioms price

end Cells

end
end SCG.GMT
