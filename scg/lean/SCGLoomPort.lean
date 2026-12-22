import SCGLoomPin

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}
variable {W : Type}

def spanAt (z : ℕ) (p : Portrait W) : ℕ :=
  if h : z < p.1 then p.2.1.width ⟨z,h⟩ else 0

def wiresAt (z : ℕ) (p : Portrait W) : Set (Dart W) :=
  {q | ∃ e : p.2.1.Outer, e.1.val = z ∧ (p.2.2 (.inr (.inr e)),2) = q}

theorem spanAt_eq (A : Loom I L) (i : I) (a : (A.stamp i).Space → W) (z : ℕ) :
    spanAt z ⟨_,A.stamp i,a⟩ = A.slots i z := by
  by_cases h : z < A.budget i
  · rw [spanAt,dif_pos h]; rfl
  have u : ¬∃ l, A.Active i z l := by
    rintro ⟨l,rfl,rfl⟩
    exact h (A.number l)
  rw [spanAt,dif_neg h,slots,dif_neg u]

theorem wiresAt_eq (A : Loom I L) (l : L) (a : A.Pt → W) :
    wiresAt (A.port l) ⟨_,A.stamp (A.src l),a ∘ A.cell (A.src l)⟩ =
    liftDart a '' {q | q ∈ A.seam.run l} := by
  ext p
  constructor
  · rintro ⟨⟨x,t⟩,eq,rfl⟩
    obtain rfl : A.place l = x := Fin.ext eq.symm
    let k := Fin.cast (A.slots_at l) t
    refine ⟨A.board.fabric.socket (A.wire l k),List.mem_map.mpr
      ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,rfl⟩,?_⟩
    rfl
  rintro ⟨q,h,rfl⟩
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp b
  exact ⟨_,rfl,rfl⟩

theorem Pinned.slots (g : A.Pinned B f i j') (z : ℕ) : A.slots i z = B.slots j' z :=
  (A.spanAt_eq _ (f ∘ A.cell i) z).symm.trans
    ((congrArg (spanAt z) g).trans (B.spanAt_eq _ _ z))

theorem Pinned.port (g : A.Pinned B f i j') (e : A.src l = i) :
    ∃ r, B.src r = j' ∧ B.port r = A.port l ∧ B.weight r = A.weight l := by
  subst i
  have t := (A.slots_at l).symm.trans (g.slots (A.port l))
  unfold Loom.slots at t
  split at t
  · rename_i h
    exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,t.symm⟩
  have := A.four l
  omega

theorem Pinned.runs (g : A.Pinned B f (A.src l) (B.src r')) (e : B.port r' = A.port l) :
    liftDart f '' {q | q ∈ A.seam.run l} = {q | q ∈ B.seam.run r'} := by
  have h := congrArg (wiresAt (A.port l)) g
  rw [A.wiresAt_eq,← e] at h
  have r := B.wiresAt_eq r' id
  change wiresAt (B.port r') ⟨_,B.stamp (B.src r'),B.cell (B.src r')⟩ = _ at r
  have eq : liftDart (id : B.Pt → B.Pt) = id := rfl
  rw [eq,Set.image_id] at r
  exact h.trans r

#print axioms Pinned.port
#print axioms Pinned.runs

end Loom

end
end SCG.Graph
