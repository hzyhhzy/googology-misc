import GM.Gate

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- A component after removing x has either a single edge to x, or
two distinct neighbours of x. -/
structure Branch (G : SCG.Graph V) (A : Set V) (x : V) (D : Set V) : Prop where
  sub : D ⊆ A \ {x}
  join : Joined G.Adj D
  only : ∀ w ∈ A \ D, ∀ y ∈ D, G.Adj w y → w = x

section
omit [Fintype V]

theorem branch (h : y ∈ A) (n : y ≠ x) :
    Branch G A x (cluster G.Adj (A \ {x}) y) := by
  refine ⟨cluster_sub ..,joined_cluster ⟨h,n⟩,?_⟩
  intro w b z k d
  exact by_contradiction fun e => b.2 (cluster_add sym k d.symm ⟨b.1,e⟩)

theorem Branch.hit (b : Branch G A x D) (c : Joined G.Adj A) (e : x ∈ A) :
    near G x D := by
  obtain ⟨z,t⟩ := b.join.some
  have n : x ∉ D := fun m => (b.sub m).2 rfl
  obtain ⟨y,_,w,h,a,u,v⟩ := c.across (P := (· ∈ D)) (b.sub t).1 e t n
  obtain rfl := b.only _ ⟨h,v⟩ _ u a.symm
  exact ⟨y,u,a.symm⟩

theorem Branch.two (b : Branch G A x D) (c : Joined G.Adj A) (e : x ∈ A)
    (d : ∀ y, ¬Gate G A x y D) :
    ∃ u ∈ D, ∃ v ∈ D, G.Adj x u ∧ G.Adj x v ∧ u ≠ v := by
  obtain ⟨u,h,a⟩ := b.hit c e
  by_contra! p
  refine d u ⟨b.sub.trans sdiff_subset,⟨e,fun h => (b.sub h).2 rfl⟩,h,a,?_⟩
  intro w k y t l
  obtain rfl := b.only _ k _ t l
  exact ⟨rfl,p y t u h l a⟩

theorem Branch.full (b : Branch G A x D) (c : Joined G.Adj A) (e : x ∈ A)
    (k : ∀ w ∈ A, G.Adj x w → w ∈ D) : A \ {x} = D := by
  apply Subset.antisymm _ b.sub
  intro y a
  refine (c.go (fun w => w = x ∨ w ∈ D) ?_ x e (Or.inl rfl) y a.1).resolve_left a.2
  intro z _ w h l t
  rcases t with rfl|t
  · exact Or.inr (k w h l)
  by_cases q : w ∈ D
  · exact Or.inr q
  exact Or.inl (b.only _ ⟨h,q⟩ _ t l.symm)

end

theorem Pruned.locks (p : Pruned G r A) (g : Sound G)
    (b : Branch G A x D) (e : x ∈ A) (d : ∀ y, ¬Gate G A x y D)
    (h : w ∈ deep G r \ A) (a : G.Adj x w) : False := by
  obtain ⟨u,k,v,l,f,m,n⟩ := b.two p.join e d
  have z : u ≠ w := fun t => h.2 (t ▸ (b.sub k).1)
  have y : v ≠ w := fun t => h.2 (t ▸ (b.sub l).1)
  have t {w' : V} (l' : G.Adj x w') := g.all f m a n z y l'
  have j : Joined G.Adj (A \ {x}) := by
    rw [b.full p.join e]
    · exact b.join
    intro b q r
    rcases t r with rfl|rfl|rfl
    · exact k
    · exact l
    exact (h.2 q).elim
  obtain ⟨i,_,q,c⟩ := p.keep (singleton_subset_iff.mpr e) (Joined.single _) j
    ⟨x,rfl,w,h,Or.inr a⟩
  obtain rfl := mem_singleton_iff.mp q
  rcases t c.symm with eq|eq|eq
  · exact far p.low (adj _ _ _) (eq.symm ▸ (b.sub k).1)
  · exact far p.low (adj _ _ _) (eq.symm ▸ (b.sub l).1)
  exact h.1.2 (eq ▸ adj _ _ _)

#print axioms Pruned.locks

end Cubic

end
end SCG.GMT
