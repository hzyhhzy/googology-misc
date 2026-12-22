import SCGFlatUnion

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
variable {L : Type} {D : Axis I L} {d : Fabric X T}
namespace Seam
variable {J : Seam d D} {i j : I} {l r : L} {p : Sigma T}
variable {u v : Set I} {c : List L}
variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]
variable {k : ℕ}

theorem Border.ordered (z : J.Border u c) (q : Joined D.Adj u) :
    Bit.Ordered (fun p => J.number u c (d.graph.mate p).1) (J.edges c) := by
  have unit (l : L) (p : l ∈ c) (a) (v : a ∈ J.run l) :
      J.number u c (d.graph.mate a).1 = c.idxOf l := by
    apply J.number_eq q ((z.members l).mp p)
    change (d.graph.mate a).1.1 ∈ D.side l
    rw [(J.first v).2]
    exact D.end_in l
  apply List.pairwise_flatMap.mpr
  constructor
  · intro l p
    apply List.pairwise_iff_get.mpr
    intro i j _
    exact le_of_eq ((unit l p _ (List.get_mem _ i)).trans (unit l p _ (List.get_mem _ j)).symm)
  apply List.pairwise_iff_get.mpr
  intro i j e a ha b hb
  show J.number u c (d.graph.mate a).1 ≤ J.number u c (d.graph.mate b).1
  rw [unit _ (List.get_mem c i) _ ha,unit _ (List.get_mem c j) _ hb,
    List.get_idxOf z.nd,List.get_idxOf z.nd]
  exact e.le

theorem Border.size (z : J.Border u c) (q : Joined D.Adj u)
    (bound : ∀ l, D.Front u l → J.w l ≤ k) (i : ℕ) :
    d.graph.width {x | x ∉ J.area u ∧ J.number u c x = i} ≤ k := by
  let U := {x | x ∉ J.area u ∧ J.number u c x = i}
  have same {x : d.Pt} (a : x ∈ U) : ∃ l, D.Front u l ∧ x ∈ J.branch l ∧ c.idxOf l = i := by
    obtain ⟨l,h,v⟩ := Axis.front_cover q (i := x.1) a.1
    exact ⟨_,h,v,(J.number_eq q h (x := x) v).symm.trans a.2⟩
  by_cases e : U.Nonempty
  · obtain ⟨x,a⟩ := e
    obtain ⟨l,h,_,v⟩ := same a
    have eq : U = J.branch l := by
      ext y
      constructor
      · intro m
        obtain ⟨r,g,b,w⟩ := same m
        have il := List.idxOf_lt_length_iff.mpr ((z.members l).mpr h)
        have ir := List.idxOf_lt_length_iff.mpr ((z.members r).mpr g)
        have er : r = l := (List.getElem_idxOf ir).symm.trans
          ((by simp [w,v] : c[c.idxOf r] = c[c.idxOf l]).trans (List.getElem_idxOf il))
        exact er ▸ b
      intro t
      exact ⟨fun e => h.avoids q e t,(J.number_eq q h t).trans v⟩
    change d.graph.width U ≤ k
    rw [eq,J.width]
    exact bound _ h
  have eq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp e
  change d.graph.width U ≤ k
  have f : d.graph.rim U = ∅ := by ext; simp [eq,Graph.Out]
  simp [Graph.width,f]

def Border.enclose (z : J.Border u c) (q : Joined D.Adj u)
    (bound : ∀ l, D.Front u l → J.w l ≤ k) : d.graph.Enclosure (J.area u) k :=
  ⟨_,z.disc,J.number u c,z.ordered q,J.number_step q,z.size q bound⟩

theorem Flat.enclosure (z : J.Flat u) (q : Joined D.Adj u)
    (bound : ∀ l, D.Front u l → J.w l ≤ k) : Nonempty (d.graph.Enclosure (J.area u) k) := by
  obtain ⟨c,e⟩ := z
  exact ⟨e.enclose q bound⟩

#print axioms Flat.enclosure

end Seam

end
end SCG.Graph
