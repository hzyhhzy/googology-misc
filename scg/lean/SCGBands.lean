import SCGMeshCut

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
variable {a : Site n → V} {m t : ℕ}

/-- m columns of width t. Row i uses a different marked column
within each of the m intervals. -/
structure Bands (n m t : ℕ) : Prop where
  pos : 0 < t
  fit : t*m ≤ n

namespace Bands
variable (b : Bands n m t)

theorem height (b : Bands n m t) : m ≤ n :=
  (Nat.le_mul_of_pos_left m b.pos).trans b.fit

def x (b : Bands n m t) (j : Fin m) (l : Fin t) : Fin n :=
  ⟨t*j.val + l.val,(Drum.Layout.block_lt j.isLt l.isLt).trans_le b.fit⟩

def y (b : Bands n m t) (i : Fin m) : Fin n := ⟨i.val,i.isLt.trans_le b.height⟩

def cell (b : Bands n m t) (p : Cell m) (l : Fin t) := (b.y p.1,b.x p.2 l)
def line (b : Bands n m t) (p : Cell m) (a : Site n → V) :=
  block a (Set.range (b.cell p))

theorem x_inj {j k : Fin m} {l r : Fin t} (e : b.x j l = b.x k r) :
    j = k ∧ l = r := by
  have u := Drum.Layout.block_inj l.isLt r.isLt (x := j.val) (z := k.val) (congrArg Fin.val e)
  exact ⟨Fin.ext u.1,Fin.ext u.2⟩

theorem disj {p q : Cell m} {l r : Fin t} (e : b.cell p l = b.cell q r) :
    p = q ∧ l = r := by
  obtain ⟨i,j⟩ := Prod.mk.inj e
  obtain ⟨k,t⟩ := b.x_inj j
  exact ⟨Prod.ext (Fin.ext (congrArg (@Fin.val n) i)) k,t⟩

theorem horizontal_edge {j k : Fin m} (e : j.val+1 = k.val) :
    ∃ l r, (b.x j l).val+1 = (b.x k r).val := by
  have u := b.pos
  refine ⟨⟨t-1,by omega⟩,⟨0,u⟩,?_⟩
  simp only [x,← e,Nat.mul_add,Nat.mul_one]
  omega

theorem joined (b : Bands n m t) (p : Cell m) : Joined Grid (Set.range (b.cell p)) := by
  rw [← Set.image_univ]
  refine (line_connected (⟨0,b.pos⟩ : Fin t)).image _ ?_
  intro l _ r _ e
  refine Or.inr (Or.inl ⟨rfl,?_⟩)
  simp only [cell,x,Consecutive] at *
  omega

theorem neighbor {p q : Cell m} (g : Grid p q) :
    ∃ l r, Grid (b.cell p l) (b.cell q r) := by
  have z : Fin t := ⟨0,b.pos⟩
  rcases g with ⟨e,u|u⟩|⟨e,u⟩
  · obtain ⟨l,r,w⟩ := b.horizontal_edge u
    exact ⟨l,r,Or.inl ⟨congrArg b.y e,Or.inl w⟩⟩
  · obtain ⟨r,l,w⟩ := b.horizontal_edge u
    exact ⟨l,r,Or.inl ⟨congrArg b.y e,Or.inr w⟩⟩
  exact ⟨z,z,Or.inr ⟨congrArg (fun x => b.x x z) e,u⟩⟩

def rectangles (b : Bands n m t) (g : Mesh G a) :
    Minor (Grid (n := m)) G.Adj where
  part p := b.line p a
  connected p := g.connected (b.joined p)
  apart := by
    rintro p q _ ⟨_,⟨l,rfl⟩,i,rfl⟩ ⟨_,⟨r,rfl⟩,j,k⟩
    exact (b.disj (Prod.mk.inj (g.inj k)).1).1.symm
  edge := by
    intro p q h
    obtain ⟨l,r,u⟩ := b.neighbor h
    obtain ⟨x,hx,y,hy,k⟩ := g.edge _ _ u
    exact ⟨_,⟨_,⟨l,rfl⟩,hx⟩,_,⟨_,⟨r,rfl⟩,hy⟩,k⟩

theorem large (b : Bands n m t) (g : Mesh G a) (p : Cell m) :
    t ≤ mass (a ⁻¹' (b.rectangles g).part p) := by
  refine (Fintype.card_fin t).symm.le.trans ?_
  apply mass.lift (fun l => (b.cell p l,(0 : Corner)))
  · exact fun _ _ e => (b.disj (Prod.mk.inj e).1).2
  exact fun l => ⟨_,⟨l,rfl⟩,0,rfl⟩

#print axioms large
end Bands

end Cylinder

end
end SCG.Graph
