import SCGCable

namespace SCG.Graph
noncomputable section
open Finset
open scoped Classical
variable {I : Type} {X T : I → Type}
namespace Fabric
variable {d : Fabric X T} {i j : I}
variable [Fintype I] [∀ i, Fintype (X i)] [∀ i, Fintype (T i)]
variable {s : Set d.Pt}

theorem at_least (c : (d.base i).Cyclic) (a : (d.old i ⁻¹' s).Subsingleton)
    {x} (m : d.old i x ∈ s) : 3 ≤ d.graph.localCost s (Set.range (d.atV i)) := by
  let y := ((d.base i).mate (x,0)).1
  have u : y ∉ d.old i ⁻¹' s := fun v => (d.piece i).reg (x,0) (a v m)
  exact ((c.linked (d.piece i).reg).side (x := x) (s := d.old i ⁻¹' s) m u).trans
    (Seat.bound (d.view i) _)

theorem uniform (c : ∀ i, (d.base i).Cyclic) (k : d.graph.width s ≤ 3)
    (h : ∀ i, (d.old i ⁻¹' s).Subsingleton) : s.Subsingleton := by
  apply d.fringe.small _ k
  rintro _ ⟨a,⟨i,x,rfl⟩⟩ _ ⟨b,⟨j,y,rfl⟩⟩
  by_cases u : i = j
  · subst j
    exact congrArg _ (h i (x := x) (y := y) a b)
  have p := at_least (d := d) (c i) (h i) a
  have q := at_least (d := d) (c j) (h j) b
  have r := local_disjoint (G := d.graph) (s := s) (d.disjoint u)
  omega

variable {L : Type}

def Four (d : Fabric X T) (a : Axis I L) :=
  ∀ l, Nonempty (d.graph.Cable (d.old (a.src l)) (d.old (a.src (a.rev l))) 4 1 1)

theorem Four.small {a : Axis I L} (u : d.Four a) (c : ∀ i, (d.base i).Cyclic)
    (k : d.graph.width s ≤ 3) (h : (d.old i ⁻¹' s).Subsingleton) : s.Subsingleton := by
  apply uniform c k
  refine a.along (P := fun j => (d.old j ⁻¹' s).Subsingleton) ?_ h
  intro l v
  have e := Seat.cyclic (d.view (a.src (a.rev l))) (c _) k
  rcases e with e|e
  · exact e
  obtain ⟨b⟩ := u l
  have w := b.symm.cost (s := s) (mass.small e) (mass.small v)
  omega

theorem Four.cyclic [Nonempty I] {a : Axis I L} (u : d.Four a)
    (c : ∀ i, (d.base i).Cyclic) : d.graph.Cyclic := by
  intro s k
  let v : I := Classical.arbitrary _
  rcases Seat.cyclic (d.view v) (c v) k with e|e
  · exact Or.inl (u.small c k (i := v) e)
  exact Or.inr (u.small c (by simpa) (i := v) e)

#print axioms Four.cyclic

end Fabric

end
end SCG.Graph
