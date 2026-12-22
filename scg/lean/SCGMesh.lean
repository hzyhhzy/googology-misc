import SCGCylinderCut

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
variable {a : Site n → V}

/-- Only the ordinary horizontal and vertical edges are used to
witness grid minors. Cap edges can be modified independently. -/
structure Mesh (G : Graph V) (a : Site n → V) : Prop where
  inj : Function.Injective a
  cell : ∀ p k, G.Adj (a (p,k)) (a (p,next k))
  right : ∀ {i j l : Fin n}, j.val+1 = l.val → G.Adj (a ((i,j),1)) (a ((i,l),3))
  down : ∀ {i j l : Fin n}, i.val+1 = l.val → G.Adj (a ((i,j),2)) (a ((l,j),0))

theorem mesh (n : ℕ) [Size n] : Mesh (quad n).graph id := by
  refine ⟨Function.injective_id,fun _ _ => ⟨0,rfl⟩,?_,?_⟩
  · intro i j l h
    exact ⟨2,by simp [next_of_val h]⟩
  intro i j l h
  exact ⟨2,by rw [id_eq,Quad.edge2,vertical j h]; rfl⟩

def block (a : Site n → V) (s : Set (Cell n)) : Set V :=
  {v | ∃ p ∈ s, ∃ k, a (p,k) = v}

namespace Mesh
variable (m : Mesh G a)

include m
theorem square (p : Cell n) : Joined G.Adj (Set.range (fun k => a (p,k))) := by
  refine ⟨⟨_,0,rfl⟩,?_⟩
  rintro P step _ ⟨k,rfl⟩ u _ ⟨l,rfl⟩
  exact close_next (P := fun i => P (a (p,i)))
    (fun i => step _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ (m.cell _ i)) k u l

theorem edge (p q : Cell n) (h : Grid p q) :
    Touches G.Adj (Set.range (fun k => a (p,k))) (Set.range (fun k => a (q,k))) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨l,t⟩ := q
  change i = l ∧ Consecutive j.val t.val ∨ j = t ∧ Consecutive i.val l.val at h
  rcases h with ⟨rfl,w|w⟩|⟨rfl,w|w⟩
  · exact ⟨_,⟨1,rfl⟩,_,⟨3,rfl⟩,Or.inr (m.right w)⟩
  · exact ⟨_,⟨3,rfl⟩,_,⟨1,rfl⟩,Or.inr (m.right w).symm⟩
  · exact ⟨_,⟨2,rfl⟩,_,⟨0,rfl⟩,Or.inr (m.down w)⟩
  exact ⟨_,⟨0,rfl⟩,_,⟨2,rfl⟩,Or.inr (m.down w).symm⟩

def minor : Minor (Grid (n := n)) G.Adj where
  part p := Set.range (fun k => a (p,k))
  connected := m.square
  apart := by
    rintro p q _ ⟨k,rfl⟩ ⟨l,e⟩
    exact (Prod.mk.inj (m.inj e)).1.symm
  edge := m.edge

theorem connected {s : Set (Cell n)} (h : Joined Grid s) : Joined G.Adj (block a s) :=
  h.combine (U := m.minor.part) (fun _ _ => m.minor.connected _) (fun _ _ _ _ => m.minor.edge _ _)

theorem rows (i : Fin n) : Joined G.Adj (a '' {p | p.1.1 = i}) := by
  have e : (a '' {p | p.1.1 = i}) = block a (Grid.row i) := by
    ext v
    constructor
    · rintro ⟨⟨x,k⟩,l,rfl⟩; exact ⟨x,l,k,rfl⟩
    rintro ⟨x,l,k,rfl⟩; exact ⟨(x,k),l,rfl⟩
  rw [e]
  exact m.connected (Grid.row_connected _)

theorem cols (j : Fin n) : Joined G.Adj (a '' {p | p.1.2 = j}) := by
  have e : (a '' {p | p.1.2 = j}) = block a (Grid.col j) := by
    ext v
    constructor
    · rintro ⟨⟨x,k⟩,l,rfl⟩; exact ⟨x,l,k,rfl⟩
    rintro ⟨x,l,k,rfl⟩; exact ⟨(x,k),l,rfl⟩
  rw [e]
  exact m.connected (Grid.col_connected _)

#print axioms minor
#print axioms cols
end Mesh

end Cylinder

end
end SCG.Graph
