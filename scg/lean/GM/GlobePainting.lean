import GM.GlobePieces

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

def port (m : Mosaic G) (s : V → Spin) (v : V) (i : Slot) := m.pt (v,(s v).symm i)

theorem port_diff (m : Mosaic G) (s : V → Spin) (v : V) :
    Function.Injective (m.port s v) := (m.port_inj v).comp (s v).symm.injective

def march (m : Mosaic G) (s : V → Spin) (K : Set Globe) : List Globe :=
  if h : K ∈ range m.tri then
    [m.port s h.choose 0,m.port s h.choose 1,m.port s h.choose 2]
  else anyMarch K

theorem march_tri (m : Mosaic G) (s : V → Spin) (v : V) :
    m.march s (m.tri v) = [m.port s v 0,m.port s v 1,m.port s v 2] := by
  have h : m.tri v ∈ range m.tri := mem_range_self _
  rw [march,dite_eq_left h,m.tri_inj h.choose_spec]

theorem march_bar (m : Mosaic G) (s : V → Spin) (d : Dart V) :
    m.march s (m.bar d) = anyMarch (m.bar d) := by
  have n : m.bar d ∉ range m.tri := by
    rintro ⟨w,h⟩
    have p := m.two d
    rw [← h,m.three] at p
    contradiction
  rw [march,dite_eq_right n]

theorem march_set (m : Mosaic G) (s : V → Spin) (v : V) :
    {u | u ∈ m.march s (m.tri v)} = tilde (m.tri v) := by
  rw [m.march_tri,m.ends_tri]
  ext x
  simp only [mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl) <;> exact mem_range_self _
  rintro ⟨j,rfl⟩
  obtain ⟨k,rfl⟩ := (s v).symm.surjective j
  rcases slot_cases k with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr rfl)

theorem no_bd (x : Globe) : x ∉ bd Globe := fun k => k (closed.2.2 x)

def paint (m : Mosaic G) (s : V → Spin) : GM19.Painting Globe where
  U := m.U
  V := m.nodes
  γ := m.march s
  isClosed_U := m.closedU
  V_subset := m.inU
  finite_V := finite_range _
  bd_subset := fun x a => (no_bd x a).elim
  finite_edges := m.components.symm ▸ m.finiteE
  edge_shape := by
    rw [m.components]
    rintro _ (⟨v,rfl⟩|⟨d,rfl⟩)
    · refine Or.inr ⟨m.three _,?_⟩
      rw [m.ends_tri,m.cl_tri]
      exact ⟨finite_range _,m.disc v,m.ports_bd v⟩
    refine Or.inl ⟨m.two _,?_⟩
    rw [m.ends_bar,m.cl_bar]
    exact ⟨by simp,⟨(m.edge d).choose⟩,GM17.lineEnds_eq (m.edge d)⟩
  γ_nodup := by
    rw [m.components]
    rintro _ (⟨v,rfl⟩|⟨d,rfl⟩)
    · rw [m.march_tri]
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        not_false_eq_true,List.nodup_nil,and_true]
      exact ⟨⟨(m.port_diff s v).ne (by decide),(m.port_diff s v).ne (by decide)⟩,
        (m.port_diff s v).ne (by decide)⟩
    rw [m.march_bar]
    exact anyMarch_nodup _
  γ_set := by
    rw [m.components]
    rintro _ (⟨v,rfl⟩|⟨d,rfl⟩)
    · exact m.march_set s v
    rw [m.march_bar]
    exact anyMarch_set (by rw [m.ends_bar];simp)
  border_edge := by
    rintro _ _ ⟨x,_,h⟩
    exact (no_bd x h).elim

theorem edge_set (m : Mosaic G) (s : V → Spin) : (m.paint s).E = m.E := m.components

theorem tri_mem (m : Mosaic G) (s : V → Spin) (v) : m.tri v ∈ (m.paint s).E :=
  (m.edge_set s).symm ▸ (show m.tri v ∈ m.E from Or.inl (mem_range_self _))

theorem bar_mem (m : Mosaic G) (s : V → Spin) (d) : m.bar d ∈ (m.paint s).E :=
  (m.edge_set s).symm ▸ (show m.bar d ∈ m.E from Or.inr (mem_range_self _))

#print axioms paint

end Mosaic

end Cubic

end
end SCG.GMT
