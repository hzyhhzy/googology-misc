import GM.Fill

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Graph SCG.Upper SCG.Upper.LargeCore
variable {p j : ℕ} {P : Frame j} {Y : Family P (CutNode p)}
  {s : P.Pt} {x y : LargeCore p}

open GraphMinor.GM18 GraphMinor.GM20
namespace Cells
variable {A B : Part} {W : Set ℕ} {L : Set Part}
def Atom (x : LargeCore p) (A : Part) : Prop :=
  A.vertexSet = A.rootSet ∧ A.roots.length = 3 ∧ ∃ i : Option x.index,
    A.edgeSet = {key i} ∧ A.rootSet = Set.range (x.socket i)

theorem atom (c : IsComplemented ((plain x).G.slash W) A) (n : clean x W A)
    (h : A.edgeSet.Subsingleton ∧ A.vertexSet = A.rootSet)
    (d : 2 ≤ A.rootSet.ncard) (u : Fills A A.rootSet) : Atom x A := by
  obtain ⟨v,z⟩ := Set.nonempty_of_ncard_ne_zero (s := A.rootSet) (by omega)
  obtain ⟨e,s⟩ := u.inc d z
  obtain ⟨i,m,rfl⟩ := edge_of_part c (A.edge_mem_of_inc s)
  have r : A.rootSet = Set.range (x.socket i) := by
    ext a
    constructor
    · intro w
      obtain ⟨f,k⟩ := u.inc d w
      have q : f = key i := h.1 (A.edge_mem_of_inc k) m
      subst f
      have b : a ∈ ((plain x).G.slash W).toHypergraph.ends (key i) := by
        rw [c.le.ends_eq _ m]; exact k
      exact ((plate x).at_key i a).mp b.1
    rintro ⟨l,rfl⟩
    rw [← h.2]
    apply A.vertex_mem_of_inc (e := key i)
    change x.socket i l ∈ A.toHypergraph.ends (key i)
    rw [← c.le.ends_eq _ m]
    exact hit (t := (i,l)) (n i m l)
  refine ⟨h.2,?_,i,Set.eq_singleton_iff_unique_mem.mpr ⟨m,fun _ a => h.1 a m⟩,r⟩
  rw [← RootedHypergraph.ncard_rootSet,r,Set.ncard_range_of_injective (show Function.Injective (x.socket i) from (plate x).inj i)]
  simp [Slot]

#print axioms atom

end Cells

end
end SCG.GMT
