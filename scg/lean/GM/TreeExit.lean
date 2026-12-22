import GM.Median

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- A vertex with a branch containing two attachments has a neighbour
on the far side. Otherwise its three darts would consume all three
marks bijectively, but one of them can receive two different marks. -/
theorem Pruned.extra (p : Pruned G r A) (g : Sound G) (t : outer G r A x) :
    near G x (deep G r \ A) := by
  obtain ⟨y,D,e,i,j,u,a,b⟩ := t
  by_contra no
  have l : ∀ k, ∃ m, mark G r A (x,k) m := by
    intro k
    have d := adj G x k
    by_cases c : G.Adj r (N G x k)
    · obtain ⟨l,h⟩ := c
      exact ⟨l,Or.inl h.symm⟩
    have n : N G x k ≠ r := fun m => (p.low e.src.1).2 (m ▸ d.symm)
    have w : N G x k ∈ A := by_contradiction fun z => no ⟨_,⟨⟨n,c⟩,z⟩,d⟩
    obtain ⟨E,h⟩ := p.gate g e.src.1 w d
    obtain ⟨l,h'⟩ := h.forced p g
    exact ⟨l,Or.inr ⟨_,h,h'⟩⟩
  choose f h using l
  have q : Function.Injective f := by
    intro k l w
    exact congrArg Prod.snd (mark_unique p g (x,k) (x,l) (f k)
      (member e.src.1) (member e.src.1) (h k) (w.symm ▸ h l))
  obtain ⟨k,eq⟩ := e.adj
  have d : ∀ z, near G (N G r z) D → f k = z := by
    intro z v
    obtain ⟨w,h'⟩ := Finite.surjective_of_injective q z
    have m : mark G r A (x,k) z := Or.inr ⟨_,show Gate G A x (N G x k) D from by rw [show N G x k = y from eq]; exact e,v⟩
    have s : (x,k) = (x,w) := mark_unique p g _ _ z
      (member e.src.1) (member e.src.1) m (h' ▸ h w)
    exact (congrArg f (congrArg Prod.snd s)).trans h'
  exact u ((d i a).symm.trans (d j b))

omit [Fintype V] in
theorem start_arm (c : Joined G.Adj E) (h : x ∈ E) (l : y ∈ E) (k : y ≠ x) (m : r ∉ E) :
    ∃ a U, G.Adj x a ∧ U ⊆ E ∧ Arm G x r a y U := by
  have b := branch (G := G) l k
  obtain ⟨a,j,t⟩ := b.hit c h
  exact ⟨a,_,t,b.sub.trans sdiff_subset,fun e => (b.sub e).2 rfl,
    fun e => m (b.sub e).1,Or.inr ⟨j,cluster_self ⟨l,k⟩,b.join⟩⟩

theorem Pruned.exchange (p : Pruned G r A) (g : Sound G) (s : Sides G r A B)
    (t : outer G r A x) : both G x r := by
  have v := p.extra g t
  obtain ⟨y,D,e,u⟩ := t
  obtain ⟨i,j,k,d,l,m,h,o,f⟩ := e.indices p g u
  have a (i) : N G r i ≠ x := fun q => far p.low (adj _ _ _) (q.symm ▸ e.src.1)
  have w : r ∉ insert (N G r i) (A \ D) :=
    fun q => q.elim (g.ne _ _).symm (fun q => away p.low q.1)
  obtain ⟨z,U,q,b,c⟩ := start_arm (h.insert (e.swap.side p.join))
    (Or.inr e.src) (Or.inl rfl) (a i) w
  have incl : B ⊆ deep G r \ A := fun _ n => ⟨s.high n,disjoint_left.mp s.diff.symm n⟩
  have avoid (j) (n : i ≠ j) : N G r j ∉ U := fun t =>
    (b t).elim ((g.inj _).ne n.symm) (fun q => far p.low (adj _ _ _) q.1)
  exact swing g q (adj _ r i) (adj _ r j) (adj _ r k) c (e.sub.trans p.low)
    sdiff_subset (e.side p.join) p.far
    (disjoint_left.mpr (fun _ n t => (b n).elim
      (fun f => far p.low (adj _ _ _) (f ▸ e.sub t)) (fun k => k.2 t)))
    (disjoint_left.mpr (fun _ n t => (b n).elim
      (fun f => t.1.2 (f.symm ▸ adj G r i))
      (fun k => t.2 k.1)))
    (disjoint_left.mpr fun _ n t => t.2 (e.sub n))
    (a j) (a k) (avoid j d) (avoid k l) e.src.2 (fun t => t.2 e.src.1)
    ⟨y,e.dst,e.adj⟩ v o f ((s.hitB j).mono incl) ((s.hitB k).mono incl)
    ((g.inj _).ne d) ((g.inj _).ne l) ((g.inj _).ne m)

#print axioms Pruned.exchange

end Cubic

end
end SCG.GMT
