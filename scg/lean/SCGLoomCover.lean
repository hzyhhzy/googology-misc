import SCGLoomPlain

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {u : Set I} {s : ℕ}
structure Plain (A : Loom I L) (u : Set I) (s : ℕ) : Prop where
  joined : Joined A.toAxis.Adj u
  clear : ∀ j ∈ u, A.special j = false
  small : ∀ l, A.toAxis.Front u l → A.weight l ≤ s

def Cover (A : Loom I L) (s : ℕ) :=
  ∀ i, A.budget i = s ∨ ∃ u, i ∈ u ∧ A.Plain u s

variable [Fintype I] [Fintype L]
omit [Fintype L] in
theorem Plain.around (p : A.Plain u s) (m : i ∈ u) :
    Around A.graph A.toAxis Sigma.fst i s (A.seam.area u) :=
  A.seam.around p.joined m (fun l h => (A.seam_w l).le.trans (p.small l h))

theorem Plain.enclosure (p : A.Plain u s) :
    Nonempty (A.graph.Enclosure (A.seam.area u) s) :=
  Board.enclosure p.joined (fun j h => A.plain _ (p.clear j h))
    (fun l h => (A.seam_w l).le.trans (p.small l h))

omit [Fintype I] in
theorem Cover.board (h : A.Cover s) :
    A.board.Cover A.seam (2*Scale.cap s) (Scale.cap s) := by
  have z : s ≤ 2*Scale.cap s := by
    have := Scale.grid_large s
    unfold Scale.cap
    omega
  intro i
  rcases h i with e|⟨u,m,p⟩
  · have v : Fintype.card (A.T i) ≤ Scale.cap s :=
      (A.stamp i).count.trans_eq (congrArg Scale.cap e)
    refine Or.inl ⟨Nat.mul_le_mul_left _ v,v,fun l t => ?_⟩
    rw [A.seam_w]
    exact (A.fits l).trans ((congrArg A.budget t).le.trans (e.le.trans z))
  refine Or.inr ⟨u,m,p.joined,fun j g => A.plain j (p.clear j g),?_⟩
  exact fun l t => (A.seam_w l).le.trans ((p.small l t).trans z)

def threshold (s : ℕ) := 3*(2*Scale.cap s)+5+Scale.cap s

theorem Cover.exclude [Nonempty I] {C : Type} (h : A.Cover s)
    (D : Drum.Palette C) (a : C) (b : threshold s < D.M) : ¬(D.control a).Top A.graph :=
  h.board.exclude D a b

#print axioms Plain.enclosure
#print axioms Cover.exclude

end Loom

end
end SCG.Graph
