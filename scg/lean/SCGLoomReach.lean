import SCGLoomArc

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}
def Reach (A : Loom I L) (l : L) (i : I) :=
  i ∈ A.side l ∧ ∀ r, A.src l ∉ A.side r → i ∈ A.side r → A.weight l ≤ A.weight r

theorem outside (A : Loom I L) (l : L) : A.weight l ≤ A.budget (A.src (A.rev l)) :=
  (A.same l).symm.le.trans (A.fits _)

variable [Fintype I] [Fintype U]

omit [Fintype I] in
theorem Lands.side (z : A.Lands B f (A.src (A.rev l)) j')
    (e : B.weight r' = A.weight l) (v : Set.MapsTo f (A.seam.branch l) (B.seam.branch r')) :
    j' ∈ B.side r' := by
  by_contra h
  have w := z.small h (e.le.trans (A.outside l))
  have all : (f ∘ A.old (A.src (A.rev l))) ⁻¹' B.seam.branch r' = Set.univ :=
    Set.eq_univ_of_forall (fun _ => v (A.toAxis.end_in l))
  rw [all,mass.all] at w
  have := enough (A.budget (A.src (A.rev l)))
  unfold extent at *
  omega

theorem Pinned.gap (u : A.Pinned B f (A.src l) j') (g : Routing A.graph B.graph f)
    {v : U} (z : A.Lands B f (A.src (A.rev l)) v)
    (a : j' ∉ B.side r') (b : v ∈ B.side r') : A.weight l ≤ B.weight r' := by
  by_contra! h
  have t := z.small (r' := B.rev r') (fun e => (B.flip _ _).mp e b)
    ((B.same _).le.trans (h.le.trans (A.outside _)))
  have y (i : I) : allowance (A.budget i) < A.extent i :=
    (Scale.cost_lt _).trans (Scale.defects_lt _)
  obtain ⟨c⟩ := A.cable l (y _) (y _)
  have bound : mass ((f ∘ A.old (A.src l)) ⁻¹' B.seam.branch (B.rev r'))ᶜ ≤
      allowance (A.budget (A.src l)) := by
    have e : (f ∘ A.old (A.src l)) ⁻¹' B.seam.branch (B.rev r') = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      change (f (A.cell _ (.inl x))).1 ∈ B.side (B.rev r')
      rw [u.atPt]
      exact (B.flip _ _).mpr a
    rw [e]
    simp
  have r := c.transfer g bound t
  rw [B.seam.width,B.seam_w,B.same] at r
  exact h.not_ge r

theorem Pinned.step (u : A.Pinned B f i j') (g : Routing A.graph B.graph f) (e : A.src l = i) :
    ∃ r v, B.src r = j' ∧ B.port r = A.port l ∧ B.weight r = A.weight l ∧
      B.Reach r v ∧ A.Lands B f (A.src (A.rev l)) v := by
  subst i
  letI : Nonempty U := ⟨j'⟩
  obtain ⟨r,rfl,p,w⟩ := u.port (l := l) rfl
  obtain ⟨v,z⟩ := lands g (A.src (A.rev l))
  exact ⟨r,v,rfl,p,w,⟨z.side w (u.trace p g),fun _ a b => w.le.trans (u.gap g z a b)⟩,z⟩

#print axioms Pinned.step

end Loom

end
end SCG.Graph
