import SCGLoom

namespace SCG.Graph
noncomputable section
open Finset Cylinder
open scoped Classical
variable {I L : Type}
namespace Loom
variable {A : Loom I L} {i j : I} {l r : L}
def index (A : Loom I L) : A.Ch ⊕ A.Edge ≃ A.Term := Equiv.ofBijective _ A.bijective
def reflect (A : Loom I L) (l : L) (i : Fin (A.weight l)) : Fin (A.weight (A.rev l)) :=
  Fin.cast (A.same l).symm i.rev

def exchange (A : Loom I L) : A.Ch ⊕ A.Edge → A.Ch ⊕ A.Edge
  | .inl ⟨i,x,y,b⟩ => .inl ⟨i,y,x,!b⟩
  | .inr ⟨l,k⟩ => .inr ⟨A.rev l,A.reflect l k⟩

theorem exch_twice (A : Loom I L) : Function.Involutive A.exchange := by
  rintro (⟨i,x,y,b⟩|⟨l,k⟩)
  · simp [exchange]
  simp only [exchange,reflect,Fin.cast_rev,Fin.rev_rev,Fin.cast_cast]
  apply congrArg Sum.inr
  apply Sigma.ext (A.inv l)
  have h (r : L) (e : r = l) : HEq (Fin.cast (congrArg A.weight e).symm k) k := by
    subst r; rfl
  exact h _ (A.inv _)

theorem exch_ne (A : Loom I L) (v) : A.exchange v ≠ v := by
  rcases v with ⟨i,x,y,b⟩|⟨l,k⟩
  · cases b <;> simp [exchange]
  exact fun h => A.toAxis.apart l (congrArg (A.src ∘ Sigma.fst) (Sum.inr.inj h))

def peer (A : Loom I L) : A.Term → A.Term := A.index ∘ A.exchange ∘ A.index.symm

theorem peer_at (A : Loom I L) (v : A.Ch ⊕ A.Edge) :
    A.peer (A.load v) = A.load (A.exchange v) := by
  change A.index (A.exchange (A.index.symm (A.index v))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem peer_flip (A : Loom I L) : Function.Involutive A.peer := by
  intro p
  obtain ⟨v,rfl⟩ := A.bijective.2 p
  rw [peer_at,peer_at,A.exch_twice v]

theorem peer_ne (A : Loom I L) (p : A.Term) : A.peer p ≠ p := by
  obtain ⟨v,rfl⟩ := A.bijective.2 p
  rw [peer_at]
  exact fun e => A.exch_ne v (A.bijective.1 e)

theorem peer_wire (A : Loom I L) (l : L) (x : Fin (A.weight l)) :
    A.peer (A.wire l x) = A.wire (A.rev l) (A.reflect l x) := A.peer_at (.inr ⟨l,x⟩)

theorem peer_cord (A : Loom I L) (i : I) (x y : Fin (A.stamp i).chords) (b : Bool) :
    A.peer ⟨i,.inl (x,y,b)⟩ = ⟨i,.inl (y,x,!b)⟩ := A.peer_at (.inl ⟨i,x,y,b⟩)

theorem peer_exit (A : Loom I L) (p : A.Term) (e : (A.peer p).1 ≠ p.1) :
    ∃ l, ∃ i, A.wire l i = p := by
  obtain ⟨⟨i,x,y,b⟩|⟨l,k⟩,rfl⟩ := A.bijective.2 p
  · rw [peer_at] at e
    exact (e rfl).elim
  exact ⟨_,_,rfl⟩

abbrev extent (A : Loom I L) (i : I) := Scale.size (A.budget i)

def board (A : Loom I L) : Board A.extent A.T where
  panel i := (A.stamp i).panel
  peer := A.peer
  flip := A.peer_flip
  apart := A.peer_ne

def rows (A : Loom I L) (l : L) : List A.Term := List.ofFn (A.wire l)

theorem backwards (A : Loom I L) (l : L) :
    (A.rows l).reverse.map A.peer = A.rows (A.rev l) := by
  apply List.ext_getElem (by simp [rows,A.same])
  intro i x y
  have hi : i < A.weight l := by simpa [rows] using x
  simp only [rows,List.getElem_map,List.getElem_reverse,List.getElem_ofFn,A.peer_wire]
  apply congrArg (A.wire (A.rev l))
  apply Fin.ext
  simp [reflect,Fin.rev,List.length_ofFn]
  omega

def seam (A : Loom I L) : Seam A.board.fabric A.toAxis where
  links := A.rows
  nd l := List.nodup_ofFn.mpr fun _ _ h => eq_of_heq (wire_inj h).2
  thick l := by simpa [rows] using A.four l
  src := by
    intro l p h
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp h
    rfl
  orientation := A.backwards
  all p e := (A.peer_exit p e).imp fun _ h => List.mem_ofFn.mpr h

@[simp] theorem seam_w (A : Loom I L) (l : L) : A.seam.w l = A.weight l := List.length_ofFn

#print axioms seam

end Loom

end
end SCG.Graph
