import SCGLoomReach

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
variable {U R : Type} {B : Loom U R} {j' : U} {r' : R} {f : A.Pt → B.Pt}
variable {s : ℕ} {P : I → Prop}

inductive Region (A : Loom I L) (i : I) (s : ℕ) : I → Prop
  | start : Region A i s i
  | step (l : L) : Region A i s (A.src l) → s < A.weight l → Region A i s (A.src (A.rev l))

theorem Region.joined (A : Loom I L) (i : I) (s : ℕ) :
    Joined A.toAxis.Adj {j | A.Region i s j} := by
  refine ⟨⟨i,.start⟩,?_⟩
  intro P step x hx px y hy
  have f (P : I → Prop) (e : ∀ x, A.Region i s x → ∀ y, A.Region i s y →
      A.toAxis.Adj x y → P x → P y) (k : P i) (x) (h : A.Region i s x) : P x := by
    induction h with
    | start => exact k
    | step l m t ih => exact e _ m _ (.step _ m t) ⟨l,rfl,rfl⟩ ih
  refine f P step ?_ y hy
  exact by_contradiction fun k => f (fun j => ¬ P j)
    (fun _ m _ n u v w => v (step _ n _ m u.symm w)) k _ hx px

theorem Region.holds (h : A.Region i s j) (k : P i)
    (small : ∀ l, P (A.src l) → ¬P (A.src (A.rev l)) → A.weight l ≤ s) : P j := by
  induction h with
  | start => exact k
  | step l _ t ih => exact by_contradiction fun m => t.not_ge (small l ih m)

theorem region_plain (k : P i)
    (small : ∀ l, P (A.src l) → ¬P (A.src (A.rev l)) → A.weight l ≤ s)
    (ordinary : ∀ j, P j → A.special j = false) :
    A.Plain {j | A.Region i s j} s := by
  refine ⟨Region.joined ..,fun j h => ordinary j (Region.holds h k small),?_⟩
  exact fun l m => le_of_not_gt (fun t => m.2 (Region.step l m.1 t))

variable [Fintype I] [Fintype U] [Fintype R]

theorem Lands.barrier (z : A.Lands B f i j') (g : Routing A.graph B.graph f)
    {Q : U → Prop} (k : Q j')
    (small : ∀ l, Q (B.src l) → ¬Q (B.src (B.rev l)) → B.weight l ≤ A.budget i)
    (ordinary : ∀ j, Q j → B.special j = false) :
    A.special i = false ∧ ∃ x : Cell (Scale.m (A.budget i)),
      Q (f (A.cell i ((A.stamp i).pay (.inl x)))).1 := by
  have c := region_plain k small ordinary
  obtain ⟨d⟩ := c.enclosure
  have v := c.around (i := j') .start
  constructor
  · exact Bool.eq_false_iff.mpr (fun e => Stamp.clique_blocks (A.view i) g (A.wired i) e z v d)
  obtain ⟨x,h⟩ := Stamp.grid_meets (A.view i) g z v d
  exact ⟨x,Region.holds h k small⟩

#print axioms Lands.barrier

end Loom

end
end SCG.Graph
