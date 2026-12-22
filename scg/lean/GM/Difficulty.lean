import GM.Reserve
import GraphMinor.Surface.ModelCriterion
import GraphMinor.GM19.Defs2

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint

-- Adapted from GraphMinor/Surface/ModelCriterion.lean (simplerWellFounded).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

def difficulty (X : Type) [TopologicalSpace X] :=
  sInf {n | ∃ a b c : ℕ, 4*a + 2*b + c = n ∧ Nonempty (X ≃ₜ SurfaceModel a b c)}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem difficulty_eq {a b c : ℕ} (e : X ≃ₜ SurfaceModel a b c) :
    difficulty X = 4*a+2*b+c := by
  refine le_antisymm (Nat.sInf_le ⟨a,b,c,rfl,⟨e⟩⟩) ?_
  refine le_csInf ⟨_,a,b,c,rfl,⟨e⟩⟩ ?_
  rintro _ ⟨a',b',c',rfl,⟨e'⟩⟩
  obtain ⟨u,v,_⟩ := (modelCriterion.2 a b c a' b' c').mp ⟨e.symm.trans e'⟩
  omega

theorem difficulty_lt (h : IsSimplerThan X Y) : difficulty X < difficulty Y := by
  obtain ⟨a,b,c,u,v,w,⟨e⟩,⟨f⟩,_,_,d⟩ := h
  rw [difficulty_eq e,difficulty_eq f]
  exact d

theorem difficulty_same (e : X ≃ₜ Y) : difficulty X = difficulty Y := by
  unfold difficulty
  congr 1
  ext n
  exact ⟨by rintro ⟨a,b,c,d,⟨f⟩⟩; exact ⟨a,b,c,d,⟨e.symm.trans f⟩⟩,
    by rintro ⟨a,b,c,d,⟨f⟩⟩; exact ⟨a,b,c,d,⟨e.trans f⟩⟩⟩

#print axioms difficulty_lt

end Paint

end
end SCG.GMT
