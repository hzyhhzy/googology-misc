import GM.GlobePainting
import GraphMinor.GM11.SphereRegion

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
open GM19
variable {K H J : Set Globe} {s : V → Spin}

theorem arm_U (m : Mosaic G) (l : Link G v r σ L) (i : Slot) : m.arm l i ⊆ m.U := by
  rintro x (⟨d,_,k⟩|⟨w,_,k⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨d,k⟩)
  exact Or.inl (mem_iUnion.mpr ⟨w,k⟩)

/-- A normal curve with at most two hits cannot meet all three arms. -/
theorem free_arm (m : Mosaic G) (l : Link G v r σ L) (n : v ≠ r)
    (a : K ∩ m.U ⊆ m.nodes) (k : (K ∩ m.nodes).ncard ≤ 2) :
    ∃ i, Disjoint (m.arm l i) K := by
  by_contra! h
  choose y b c using fun i => not_disjoint_iff.mp (h i)
  have g : Function.Injective y := by
    intro i j e
    by_contra t
    exact disjoint_left.mp (m.apart l n t) (b i) (e.symm ▸ b j)
  have q : (range y).ncard ≤ (K ∩ m.nodes).ncard :=
    ncard_le_ncard (range_subset_iff.mpr (fun i => ⟨c i,a ⟨c i,m.arm_U l i (b i)⟩⟩))
      ((finite_range m.pt).subset inter_subset_right)
  rw [ncard_range_of_injective g,Nat.card_eq_fintype_card,Fintype.card_fin] at q
  omega

theorem tri_away (m : Mosaic G) (a : K ∩ m.U ⊆ m.nodes) (v : V) :
    m.tri v ⊆ m.D v \ K := by
  rintro x ⟨u,b⟩
  exact ⟨u,fun p => b (a ⟨p,Or.inl (mem_iUnion.mpr ⟨v,u⟩)⟩)⟩

theorem disc_away (m : Mosaic G) (a : K ∩ m.U ⊆ m.nodes) (v : V) :
    IsPreconnected (m.D v \ K) :=
  (m.pc_tri v).isConnected.isPreconnected.subset_closure (m.tri_away a v)
    (by rw [m.cl_tri];exact sdiff_subset)

theorem one_side (m : Mosaic G) (a : K ∩ m.U ⊆ m.nodes) (k : (K ∩ m.nodes).ncard ≤ 2)
    (q : u ∈ m.D v \ K) (w : V) :
    m.D w \ K ⊆ connectedComponentIn Kᶜ u := by
  by_cases n : v = w
  · subst w
    exact (m.disc_away a v).subset_connectedComponentIn q (fun _ h => h.2)
  obtain ⟨σ,L,l⟩ := m.g.paths n
  obtain ⟨i,hi⟩ := m.free_arm l n a k
  obtain ⟨J,h,b⟩ := m.drawn l n i
  have j : J ⊆ Kᶜ := fun _ t => disjoint_left.mp hi (h t)
  have f : IsPreconnected (m.D v \ K ∪ J) := IsPreconnected.union _
    ⟨m.inside (v,i),j b.left_mem⟩ b.left_mem (m.disc_away a v)
    (isPathConnected_of_line b).isConnected.isPreconnected
  have p : IsPreconnected (m.D v \ K ∪ J ∪ (m.D w \ K)) := IsPreconnected.union _
    (Or.inr b.right_mem) ⟨m.inside (w,σ i),j b.right_mem⟩ f (m.disc_away a w)
  exact subset_union_right.trans (p.subset_connectedComponentIn (Or.inl (Or.inl q))
    (union_subset (union_subset (fun _ h => h.2) j) (fun _ h => h.2)))

theorem internally (m : Mosaic G) (s : V → Spin) (v : V) :
    (m.paint s).IsInternallyThreeConnected := by
  refine ⟨⟨_,m.tri_mem s v⟩,?_⟩
  intro K h a _ k
  obtain ⟨u,b⟩ := (m.pc_tri v).nonempty
  have q := m.one_side a ((Nat.le_add_right _ _).trans k) (m.tri_away a v b)
  have : ConnectedSpace Globe := connected
  have c : Disjoint (connectedComponentIn Kᶜ u) K :=
    disjoint_left.mpr fun _ x => connectedComponentIn_subset Kᶜ u x
  obtain ⟨D,d,t,p⟩ := GM11.exists_disc_missing closed sphere h
    isPreconnected_connectedComponentIn c
  refine ⟨D,d,t,?_⟩
  rintro _ ⟨w,⟨e,rfl⟩⟩
  exact by_contra fun z => disjoint_left.mp p w (q e.1 ⟨m.inside e,z⟩)

#print axioms internally

end Mosaic

end Cubic

end
end SCG.GMT
