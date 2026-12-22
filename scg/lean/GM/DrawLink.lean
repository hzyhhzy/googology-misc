import GM.Mosaic

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
/-- The i-th arm consists of the wires on it and the discs of the internal vertices. -/
def arm (m : Mosaic G) (l : Link G v r σ L) (i : Slot) : Set Globe :=
  {u | (∃ d, l.used i d ∧ u ∈ m.wire d) ∨ ∃ x ∈ L i, u ∈ m.D x}

theorem used_pt (m : Mosaic G) (h : l.used i d) : m.pt d ∈ m.arm l i :=
  Or.inl ⟨_,h,m.start d⟩

theorem arm_allowed (m : Mosaic G) (h : m.pt d ∈ m.arm l i) : l.allowed i d := by
  rcases h with ⟨e,h,u⟩|⟨x,k,t⟩
  · rcases m.hit (m.start d) u with rfl|rfl
    · exact h.1
    exact h.2
  exact Or.inr (Or.inr (m.same t (m.inside d) ▸ k))

theorem on_disc (m : Mosaic G) (h : u ∈ m.arm l i) (b : u ∈ m.D x) (k : x ∉ L i) :
    ∃ d, u = m.pt d ∧ x = d.1 ∧ l.allowed i d := by
  rcases h with ⟨d,a,p⟩|⟨y,w,t⟩
  · rcases m.touch b p with ⟨eq,rfl⟩|⟨eq,rfl⟩
    · exact ⟨_,rfl,eq,a.1⟩
    exact ⟨_,rfl,eq,a.2⟩
  exact (k (m.same t b ▸ w)).elim

theorem apart (m : Mosaic G) (l : Link G v r σ L) (n : v ≠ r) :
    Pairwise (fun i j => Disjoint (m.arm l i) (m.arm l j)) := by
  intro i j ne
  apply disjoint_left.mpr
  intro u a b
  have no : ∀ d, u = m.pt d → False := by
    rintro d rfl
    exact ne (l.unique n (m.arm_allowed a) (m.arm_allowed b))
  rcases a with ⟨d,k,h⟩|⟨x,h,xu⟩
  · rcases b with ⟨e,w,t⟩|⟨y,_,p⟩
    · rcases m.hit h t with rfl|rfl
      · exact ne (l.unique n k.1 w.1)
      exact ne (l.unique n k.1 w.2)
    rcases m.touch p h with ⟨_,t⟩|⟨_,t⟩ <;> exact no _ t
  obtain ⟨d,e,_⟩ := m.on_disc b xu (fun w => disjoint_left.mp (l.sep ne) h w)
  exact no _ e

theorem on_source (m : Mosaic G) (l : Link G v r σ L) (n : v ≠ r) (i : Slot) :
    m.arm l i ∩ m.D v = {m.pt (v,i)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨m.used_pt (l.ends m.g i).1,m.inside (v,i)⟩)
  rintro u ⟨a,b⟩
  obtain ⟨⟨_,j⟩,rfl,rfl,q⟩ := m.on_disc a b (l.each i).source
  rw [l.allowed_src n q]
  rfl

theorem on_target (m : Mosaic G) (l : Link G v r σ L) (n : v ≠ r) (i : Slot) :
    m.arm l i ∩ m.D r = {m.pt (r,σ i)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨m.used_pt (l.ends m.g i).2,m.inside (r,σ i)⟩)
  rintro u ⟨a,b⟩
  obtain ⟨⟨_,j⟩,rfl,rfl,q⟩ := m.on_disc a b (l.each i).target
  rw [l.allowed_dst n q]
  rfl

#print axioms apart

end Mosaic

end Cubic

end
end SCG.GMT
