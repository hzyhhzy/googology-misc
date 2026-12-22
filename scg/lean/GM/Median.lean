import GM.PrunedTree

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
def wide (G : SCG.Graph V) (r : V) (D : Set V) : Prop :=
  ∃ i j, i ≠ j ∧ near G (N G r i) D ∧ near G (N G r j) D

def outer (G : SCG.Graph V) (r : V) (A : Set V) (x : V) : Prop :=
  ∃ y D, Gate G A x y D ∧ wide G r D

omit [Fintype V] in
theorem wide.mono (h : wide G r D) (u : D ⊆ E) : wide G r E := by
  obtain ⟨i,j,d,k,m⟩ := h
  exact ⟨i,j,d,k.mono u,m.mono u⟩

theorem Gate.wide_side (e : Gate G A x y D) (p : Pruned G r A) (g : Sound G) :
    wide G r D ∨ wide G r (A \ D) := by
  by_cases k : wide G r D
  · exact Or.inl k
  obtain ⟨i,h⟩ := e.forced p g
  obtain ⟨j,l,a,b,d⟩ := other i
  have t : ∀ j, i ≠ j → near G (N G r j) (A \ D) := by
    intro j m
    obtain ⟨w,u,v⟩ := p.hit j
    exact ⟨_,⟨u,fun n => k ⟨_,_,m,h,_,n,v⟩⟩,v⟩
  exact Or.inr ⟨_,_,d,t _ a,t _ b⟩

theorem Pruned.towards (p : Pruned G r A) (g : Sound G) (a : x ∈ A) (b : y ∈ A) (d : x ≠ y) :
    ∃ z D, Gate G A x z D ∧ y ∈ D := by
  have c := branch (G := G) b d.symm
  obtain ⟨z,h,u⟩ := c.hit p.join a
  obtain ⟨D,e⟩ := p.gate g a (c.sub h).1 u
  exact ⟨_,_,e,e.close c.join (c.sub.trans sdiff_subset) (fun k => (c.sub k).2 rfl)
    h e.dst (cluster_self ⟨b,d.symm⟩)⟩

theorem Pruned.unique_middle (p : Pruned G r A) (g : Sound G)
    (a : x ∈ A) (b : y ∈ A) (m : ¬outer G r A x) (n : ¬outer G r A y) : x = y := by
  by_contra e
  obtain ⟨z,D,t,h⟩ := p.towards g a b e
  obtain ⟨w,E,l,k⟩ := p.towards g b a (Ne.symm e)
  rcases t.wide_side p g with u|u
  · exact m ⟨_,_,t,u⟩
  exact n ⟨_,_,l,u.mono (l.close (t.swap.side p.join) sdiff_subset (fun q => q.2 h) t.src k)⟩

theorem Gate.indices (e : Gate G A x y D) (p : Pruned G r A) (g : Sound G)
    (h : wide G r D) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ near G (N G r i) (A \ D) ∧
      near G (N G r j) D ∧ near G (N G r k) D := by
  obtain ⟨j,k,d,u,v⟩ := h
  obtain ⟨i,m⟩ := e.swap.forced p g
  have t (l : Slot) (h : near G (N G r l) D) : i ≠ l := by
    rintro rfl
    obtain ⟨a,b,c⟩ := m
    obtain ⟨z,y,n⟩ := h
    exact b.2 ((p.one _ _ (e.sub y) _ b.1 n c) ▸ y)
  exact ⟨_,_,_,t _ u,t _ v,d,m,u,v⟩

#print axioms Pruned.unique_middle

end Cubic

end
end SCG.GMT
