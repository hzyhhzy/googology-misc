import SCGLoomOrder

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
theorem extract (A : Loom I L) (i : I) (q : List A.Term) (h : ∀ p ∈ q, p.1 = i) :
    ∃ c : List (A.T i), q = c.map (Sigma.mk i) := by
  induction q with
  | nil => exact ⟨[],rfl⟩
  | cons p q ih =>
    obtain ⟨c,e⟩ := ih (fun x m => h x (List.mem_cons_of_mem p m))
    obtain ⟨j,t⟩ := p
    obtain rfl : j = i := h ⟨j,t⟩ (by simp)
    exact ⟨t::c,by simp [e]⟩

theorem ascending (A : Loom I L) (i : I) (x y : A.T i)
    (u : A.coord ⟨i,x⟩ < A.coord ⟨i,y⟩) :
    (A.stamp i).panel.pos x < (A.stamp i).panel.pos y := by
  let S := A.stamp i
  change Scale.stride (A.budget i) * (S.zone x).val <
    Scale.stride (A.budget i) * (S.zone y).val
  apply Nat.mul_lt_mul_of_pos_left _ (by have := Scale.stride_pos (A.budget i); omega)
  exact Nat.add_lt_add_left u _

theorem plain [Fintype L] (A : Loom I L) (i : I) (e : A.special i = false) :
    A.board.Plain A.seam i := by
  obtain ⟨c,h⟩ := A.ordered i
  have g (p : A.Term) (m : p ∈ c.flatMap A.rows) : p.1 = i := by
    obtain ⟨l,w,u⟩ := List.mem_flatMap.mp m
    exact (A.seam.src l p u).trans ((h.1 _).mp w)
  obtain ⟨v,t⟩ := A.extract i _ g
  refine ⟨c,v,h.nd,h.1,?_,?_,t⟩
  · have s := h.sorted
    rw [t,List.pairwise_map] at s
    exact List.Pairwise.imp (A.ascending i _ _) s
  intro x
  have k := h.all e x
  rw [t] at k
  obtain ⟨y,m,f⟩ := List.mem_map.mp k
  exact (eq_of_heq (Sigma.mk.inj f).2) ▸ m

abbrev Pt (A : Loom I L) := A.board.Pt
abbrev graph (A : Loom I L) : Graph A.Pt := A.board.graph
abbrev cell (A : Loom I L) (i : I) : (A.stamp i).Space → A.Pt := A.board.cell i
abbrev old (A : Loom I L) (i : I) := A.board.old i

theorem wired (A : Loom I L) (i : I) :
    (A.stamp i).Wired A.graph (A.cell i) := by
  intro x y
  refine ⟨2,?_⟩
  have z := A.board.fabric.terminal2 ⟨i,.inl (x,y,false)⟩
  exact z.trans (congrArg A.board.fabric.tip (A.peer_cord i x y false))

theorem view (A : Loom I L) (i : I) : View (A.stamp i).panel.graph A.graph (A.cell i) :=
  A.board.view _

theorem full (A : Loom I L) : A.graph.Full := A.board.fabric.full

theorem cable (A : Loom I L) (l : L) {r t : ℕ}
    (x : r < A.extent (A.src l)) (y : t < A.extent (A.src (A.rev l))) :
    Nonempty (A.graph.Cable (A.old (A.src l)) (A.old (A.src (A.rev l))) (A.weight l) r t) :=
  A.seam_w l ▸ A.board.link A.seam l x y

variable [Fintype I]

theorem cyclic (A : Loom I L) [Nonempty I] : A.graph.Cyclic := A.board.cyclic A.seam

theorem tight (A : Loom I L) (i : I) :
    Tight A.graph (A.budget i) (allowance (A.budget i)) (A.old i) :=
  A.board.tight i (Scale.cut_lt _)

#print axioms plain
#print axioms wired
#print axioms cyclic

end Loom

end
end SCG.Graph
