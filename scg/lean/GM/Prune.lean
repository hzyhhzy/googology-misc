import GM.CubicFork

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- A connected side with its three attachments and with connected
complement among the deep vertices. -/
structure Side (G : SCG.Graph V) (r : V) (A : Set V) : Prop where
  low : A ⊆ deep G r
  join : Joined G.Adj A
  far : Joined G.Adj (deep G r \ A)
  hit : ∀ i, near G (N G r i) A

structure Pruned (G : SCG.Graph V) (r : V) (A : Set V)  : Prop extends Side G r A where
  small : ∀ D ⊂ A, ¬ Side G r D
  one : ∀ i, ∀ x ∈ A, ∀ y ∈ A, G.Adj (N G r i) x → G.Adj (N G r i) y → x = y

omit [Fintype V] in
theorem Sides.side (s : Sides G r A B) (e : deep G r = A ∪ B) :
    Side G r A := by
  have b : deep G r \ A = B := by
    rw [e]
    ext x
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,disjoint_left.mp s.diff.symm h⟩⟩
  exact ⟨s.low,s.left,b.symm ▸ s.right,s.hitA⟩

theorem Sides.trim (s : Sides G r A B) (g : Sound G) (e : deep G r = A ∪ B) :
    ∃ C ⊆ A, Pruned G r C := by
  have k : ∃ n, ∃ C ⊆ A, Side G r C ∧ C.ncard = n := ⟨_,A,Subset.rfl,s.side e,rfl⟩
  obtain ⟨C,d,b,m⟩ := Nat.find_spec k
  refine ⟨C,d,⟨b,?_,fun _ _ l _ u => s.unique g (d l) (d u)⟩⟩
  intro D l q
  exact (ncard_lt_ncard l).not_ge (m.le.trans (Nat.find_min' k
    ⟨D,l.1.trans d,q,rfl⟩))

theorem pruned (g : Sound G) (t : Nonempty (Trip G r)) :
    ∃ A B, Sides G r A B ∧ Pruned G r A ∧ Pruned G r B := by
  obtain ⟨U,W,s,e⟩ := halves g t
  obtain ⟨A,m,d⟩ := s.trim g e
  obtain ⟨B,n,b⟩ := s.swap.trim g (e.trans (union_comm ..))
  exact ⟨A,B,⟨d.join,b.join,s.diff.mono m n,d.low,b.low,d.hit,b.hit⟩,d,b⟩

omit [Fintype V] in
theorem Pruned.keep (p : Pruned G r A) (d : D ⊆ A)
    (c : Joined G.Adj D) (e : Joined G.Adj (A \ D))
    (m : Touches G.Adj D (deep G r \ A)) :
    ∃ i, near G (N G r i) D := by
  by_contra! n
  have f : deep G r \ (A \ D) = D ∪ (deep G r \ A) := by
    have u := p.low
    grind
  have h : Joined G.Adj (deep G r \ (A \ D)) := by rw [f];exact c.union p.far sym m
  obtain ⟨x,l⟩ := c.some
  refine p.small (A \ D) ⟨sdiff_subset,fun a => (a (d l)).2 l⟩
    ⟨sdiff_subset.trans p.low,e,h,?_⟩
  intro i
  obtain ⟨z,b,k⟩ := p.hit i
  exact ⟨_,⟨b,fun t => n i ⟨_,t,k⟩⟩,k⟩

#print axioms pruned
#print axioms Pruned.keep

end Cubic

end
end SCG.GMT
