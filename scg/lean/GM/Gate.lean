import GM.Prune

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
section
omit [Fintype V]

/-- The cut separating D from the rest of A consists of the edge xy,
in the direction from the rest into D. -/
structure Gate (G : SCG.Graph V) (A : Set V) (x y : V) (D : Set V) : Prop where
  sub : D ⊆ A
  src : x ∈ A \ D
  dst : y ∈ D
  adj : G.Adj x y
  cross : ∀ a ∈ A \ D, ∀ b ∈ D, G.Adj a b → a = x ∧ b = y

namespace Gate

theorem swap (e : Gate G A x y D) : Gate G A y x (A \ D) := by
  refine ⟨sdiff_subset,⟨e.sub e.dst,fun b => b.2 e.dst⟩,e.src,e.adj.symm,?_⟩
  intro a h b m d
  exact (e.cross _ m _ (by_contradiction fun l => h.2 ⟨h.1,l⟩) d.symm).symm

theorem side (e : Gate G A x y D) (c : Joined G.Adj A) : Joined G.Adj D := by
  have u : D ⊆ cluster G.Adj D y := by
    intro v h
    have p : ∀ w ∈ A, w ∈ D → w ∈ cluster G.Adj D y := by
      refine c.go (fun w => w ∈ D → w ∈ cluster G.Adj D y) ?_
        _ (e.sub e.dst) (fun _ => cluster_self e.dst)
      intro a b w _ d l z
      by_cases k : a ∈ D
      · exact cluster_add sym (l k) d z
      rw [(e.cross _ ⟨b,k⟩ _ z d).2]
      exact cluster_self e.dst
    exact p _ (e.sub h) h
  exact (Subset.antisymm (cluster_sub ..) u) ▸ joined_cluster e.dst

theorem close (e : Gate G A x y D) (z : Joined G.Adj E)
    (u : E ⊆ A) (n : x ∉ E) (d : w ∈ E) (b : w ∈ D) : E ⊆ D := by
  intro v h
  refine z.go (· ∈ D) ?_ _ d b _ h
  intro l _ j k f p
  exact by_contradiction fun q => n ((e.cross j ⟨u k,q⟩ _ p f.symm).1 ▸ k)

theorem distinct (e : Gate G A x y D) (f : Gate G A x z E)
    (c : Joined G.Adj A) (n : y ≠ z) : Disjoint D E := by
  refine disjoint_left.mpr fun _ d b => ?_
  have l := e.close (f.side c) f.sub f.src.2 b d
  exact n (e.cross x e.src z (l f.dst) f.adj).2.symm

end Gate
end

namespace Gate
theorem forced (e : Gate G A x y D) (p : Pruned G r A) (g : Sound G) :
    ∃ i, near G (N G r i) D := by
  by_contra! no
  have t : ¬Touches G.Adj D (deep G r \ A) := fun m =>
    let ⟨i,h⟩ := p.keep e.sub (e.side p.join) (e.swap.side p.join) m
    no i h
  have l : r ∈ D := by
    apply g.spread (B := {x}) (by simp) (P := (· ∈ D)) _ y
      (fun k => e.src.2 ((show y = x from k) ▸ e.dst)) e.dst r
      (fun k => (p.low e.src.1).1 (show r = x from k).symm)
    intro a _ b k d u
    by_contra m
    have j : b ∉ A := fun h => k (e.cross _ ⟨h,m⟩ _ u d.symm).1
    have z : b ∈ deep G r := by
      refine ⟨?_,?_⟩
      · rintro rfl
        exact (p.low (e.sub u)).2 d.symm
      rintro ⟨i,rfl⟩
      exact no i ⟨_,u,d.symm⟩
    exact t ⟨_,u,_,⟨z,j⟩,Or.inr d⟩
  exact away p.low (e.sub l)

#print axioms forced
end Gate

end Cubic

end
end SCG.GMT
