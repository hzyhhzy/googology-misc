import SCGFlat

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
variable {L : Type} {D : Axis I L} {d : Fabric X T}
namespace Seam
variable {J : Seam d D} {i j : I} {l r : L} {p : Sigma T}
variable {u v : Set I} {c : List L}
variable [Fintype I]
section
variable [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]

theorem Flat.union (a : J.Flat u) (b : J.Flat v)
    (g : Joined D.Adj u) (h : Joined D.Adj v) (p : D.src l ∈ u)
    (q : D.src (D.rev l) ∈ v) (z : Disjoint u v) : J.Flat (u ∪ v) := by
  obtain ⟨t,nt,mt,x⟩ := a.open_at (l := l) ⟨p,fun e => Set.disjoint_left.mp z e q⟩
  obtain ⟨s,ns,ms,y⟩ := b.open_at (l := D.rev l) ⟨q,by
    rw [D.rev_rev]
    exact fun e => Set.disjoint_left.mp z p e⟩
  refine ⟨t ++ s,⟨?_,?_,?_⟩⟩
  · refine List.nodup_append.mpr ⟨nt,ns,?_⟩
    intro i hi j hj e
    subst j
    exact Set.disjoint_left.mp z ((mt i).mp hi).1.1 ((ms i).mp hj).1.1
  · intro r
    rw [List.mem_append,mt,ms,Axis.front_union g h p q z]
  have dis : Disjoint (J.area u) (J.area v) := z.preimage Sigma.fst
  have k := x.rotate.zip y (J.reverse l) dis
  simpa [edges,area] using k

theorem flat (J : Seam d D) (q : Joined D.Adj u) (one : ∀ i ∈ u, J.Flat {i}) :
    J.Flat u := by
  refine Axis.region_induction (d := D) (P := fun v => (∀ i ∈ v, J.Flat {i}) → J.Flat v)
    (fun i h => h i rfl) ?_ u q one
  intro l v w c e p t z a b h
  exact (a (fun i m => h i (Or.inl m))).union (b (fun i m => h i (Or.inr m))) c e p t z

end

def number (J : Seam d D) (u : Set I) (c : List L) (v : d.Pt) : ℕ :=
  if h : ∃ l, D.Front u l ∧ v ∈ J.branch l then c.idxOf h.choose else 0

theorem number_eq (J : Seam d D) (q : Joined D.Adj u)
    (e : D.Front u l) {x : d.Pt} (g : x ∈ J.branch l) :
    J.number u c x = c.idxOf l := by
  have h : ∃ l, D.Front u l ∧ x ∈ J.branch l := ⟨l,e,g⟩
  rw [number,dif_pos h,Axis.front_same q h.choose_spec.1 e h.choose_spec.2 g]

theorem number_step (J : Seam d D) (q : Joined D.Adj u)
    (x y : d.Pt) (a : x ∉ J.area u) (b : y ∉ J.area u)
    (e : d.graph.Adj x y) : J.number u c x = J.number u c y := by
  obtain ⟨l,h,k⟩ := Axis.front_cover q (i := x.1) a
  have t : y ∈ J.branch l := by
    rcases J.step e with r|⟨r,v,w⟩
    · exact (show y.1 ∈ D.side l from r ▸ k)
    change y.1 ∈ D.side l
    rw [← w]
    by_contra no
    have f : l = D.rev r := D.cut no (by rw [D.rev_rev,v]; exact k)
    exact b (show y.1 ∈ u by rw [← w,← f]; exact h.1)
  rw [J.number_eq q h (x := x) k,J.number_eq q h t]

#print axioms flat
#print axioms number_step

end Seam

end
end SCG.Graph
