import SCGStampFixed

namespace SCG.Graph.Cylinder
noncomputable section
open Finset
open scoped Classical
variable {s : ℕ}
open Scale

namespace Stamp
variable {S : Stamp s}
variable {V W I L : Type} {G : Graph V} {H : Graph W} {f : V → W}
  {a : S.Space → V} {d : Axis I L} {π : W → I} {i : I} {t : Set W}

def gridSlot (x : Cell (m s)) : Fin (span s) :=
  ⟨stride s*x.1.val,Nat.mul_lt_mul_of_pos_left x.1.isLt (by have := stride_pos s; omega)⟩

theorem grid_eq (S : Stamp s) (x : Cell (m s)) :
    S.pay (.inl x) = Sum.inl (((bands s).cell x (gridSlot x)),0) := by
  apply congrArg Sum.inl
  refine Prod.ext (Prod.ext rfl ?_) rfl
  apply Fin.ext
  change stride s * (m s * x.2.val + x.1.val) = span s * x.2.val + stride s * x.1.val
  rw [Nat.mul_add,← Nat.mul_assoc,span]

def blocks (u : View S.panel.graph G a) : Minor (Grid (n := m s)) G.Adj :=
  (bands s).rectangles (Panel.mesh u)

theorem grid_marker (u : View S.panel.graph G a) (x : Cell (m s)) :
    a (S.pay (.inl x)) ∈ (blocks u).part x := by
  rw [S.grid_eq]
  exact ⟨_,⟨gridSlot x,rfl⟩,0,rfl⟩

theorem blocks_large (u : View S.panel.graph G a) (x : Cell (m s)) :
    allowance s < mass ((a ∘ Sum.inl) ⁻¹' (blocks u).part x) :=
  (span_big s).trans_le ((bands s).large (Panel.mesh u) x)

variable [Fintype V] [Fintype W]

theorem grid_meets (u : View S.panel.graph G a) (v : Routing G H f)
    (k : Faces H d π i s (allowance s) (f ∘ (a ∘ Sum.inl)))
    (h : Around H d π i s t) (e : H.Enclosure t s) :
    ∃ x : Cell (m s), f (a (S.pay (.inl x))) ∈ t := by
  by_contra! no
  have c := k.grid h e v (blocks u) (blocks_large u)
    (fun x => ⟨_,grid_marker u x,no x⟩)
  have := m_big s
  omega

#print axioms grid_meets

end Stamp

end
end SCG.Graph.Cylinder
