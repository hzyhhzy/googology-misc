import SCGCylinder

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}
namespace Cylinder
open Drum
variable {n : ℕ}
variable [Size n] {s : Set (Cell n)} {a b i j : Fin n}

theorem row_edges (x : (i,a) ∈ s) (y : (i,b) ∉ s) :
    ∃ p q, (quad n).Out s ((i,p),1) ∧ (quad n).Out s ((i,q),3) := by
  have a' : ∃ p, (i,p) ∈ s ∧ (i,next p) ∉ s := by
    by_contra! h
    exact y (close_next (P := fun p => (i,p) ∈ s) h a x b)
  have b' : ∃ q, (i,q) ∉ s ∧ (i,next q) ∈ s := by
    by_contra! h
    exact close_next (P := fun p => (i,p) ∉ s) h b y a x
  obtain ⟨p,h,k⟩ := a'
  obtain ⟨q,t,u⟩ := b'
  exact ⟨p,next q,⟨h,k⟩,⟨u,by simpa⟩⟩

theorem col_edge (x : (a,j) ∈ s) (y : (b,j) ∉ s) :
    ∃ p l, (l = 0 ∨ l = 2) ∧ (quad n).Out s ((p,j),l) := by
  obtain ⟨p,_,q,_,e,h,k⟩ := (line_connected a).across (P := fun p => (p,j) ∈ s)
    (Set.mem_univ a) (Set.mem_univ b) x y
  rcases e with e|e
  · exact ⟨p,2,Or.inr rfl,h,by rw [vertical j e]; exact k⟩
  have v := congrArg (quad n).other (vertical j e)
  rw [Quad.double] at v
  exact ⟨p,0,Or.inl rfl,h,by rw [← v]; exact k⟩

theorem no_three (z : (quad n).cost s ≤ 3) {p q r}
    (x : (quad n).Out s p) (y : (quad n).Out s q) (t : (quad n).Out s r)
    (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) : False := by
  have l : ({p,q,r} : Finset _) ⊆ (quad n).rim s := by
    intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact Quad.mem_rim.mpr (by assumption)
  have h : 3 ≤ (quad n).cost s := by simpa [a,b,c,Quad.cost] using card_le_card l
  exact (quad n).not_three s (z.antisymm h)

theorem flat_row (z : (quad n).cost s ≤ 3) (x : (i,a) ∈ s) (b : Fin n) : (i,b) ∈ s := by
  by_contra y
  obtain ⟨p,q,l,r⟩ := row_edges x y
  have uniform {j u v : Fin n} (e : (u,j) ∈ s) : (v,j) ∈ s := by
    by_contra f
    obtain ⟨w,t,vt,k⟩ := col_edge e f
    exact no_three z l r k (by simp) (by rcases vt with rfl|rfl <;> simp)
      (by rcases vt with rfl|rfl <;> simp)
  obtain ⟨w,_,k,_⟩ := row_edges (i := next i) (uniform x) (b := b) (fun e => y (uniform e))
  have ne := next_ne (show 2 ≤ n by have := low n; omega) i
  exact no_three z l r k (by simp) (by simp [ne.symm]) (by simp)

theorem strong (n : ℕ) [Size n] : (quad n).Strong := by
  intro s z
  by_contra! bad
  obtain ⟨⟨a,i⟩,x⟩ := bad.1
  obtain ⟨⟨b,j⟩,y⟩ := bad.2
  have e (u : Fin n) : ∃ p l, (quad n).Out s ((p,u),l) := by
    obtain ⟨p,l,_,k⟩ := col_edge (flat_row z x u) (b := b) (fun h => y (flat_row z h j))
    exact ⟨_,_,k⟩
  have n4 := low n
  obtain ⟨p,l,t⟩ := e ⟨0,by omega⟩
  obtain ⟨q,m,g⟩ := e ⟨1,by omega⟩
  obtain ⟨r,k,h⟩ := e ⟨2,by omega⟩
  exact no_three z t g h (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

theorem cyclic (n : ℕ) [Size n] : (quad n).graph.Cyclic := (strong n).cyclic

#print axioms cyclic

end Cylinder

end
end SCG.Graph
