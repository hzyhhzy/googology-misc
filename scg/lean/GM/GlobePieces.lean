import GM.MarkedDiscs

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

def U (m : Mosaic G) := (⋃ v, m.D v) ∪ (⋃ d, m.wire d)
def E (m : Mosaic G) := range m.tri ∪ range m.bar

theorem inU (m : Mosaic G) : m.nodes ⊆ m.U := by
  rintro _ ⟨d,rfl⟩
  exact Or.inl (mem_iUnion.mpr ⟨d.1,m.inside d⟩)

theorem finiteE (m : Mosaic G) : m.E.Finite := (finite_range _).union (finite_range _)

theorem closedU (m : Mosaic G) : IsClosed m.U :=
  (isClosed_iUnion_of_finite (fun i => (m.disc i).isClosed)).union
    (isClosed_iUnion_of_finite (fun i => (m.edge i).isCompact.isClosed))

theorem unique_disc (m : Mosaic G) (a : u ∈ m.tri v) (b : u ∈ m.bar d) : False := by
  rcases m.touch a.1 b.1 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact a.2 (mem_range_self _)

theorem tri_inj (m : Mosaic G) : Function.Injective m.tri := by
  intro v w h
  obtain ⟨x,b⟩ := (m.pc_tri v).nonempty
  exact m.same b.1 (show x ∈ m.tri w from h ▸ b).1

theorem distinct (m : Mosaic G) (K) (h : K ∈ m.E) (H) (p : H ∈ m.E) (n : K ≠ H) :
    Disjoint K H := by
  apply disjoint_left.mpr
  intro u k l
  rcases h with ⟨v,rfl⟩|⟨d,rfl⟩ <;> rcases p with ⟨w,rfl⟩|⟨e,rfl⟩
  · exact n (congrArg m.tri (m.same k.1 l.1))
  · exact m.unique_disc k l
  · exact m.unique_disc l k
  rcases m.hit k.1 l.1 with rfl|rfl
  · exact n rfl
  exact n (by rw [bar,m.rev,bar])

theorem components (m : Mosaic G) : arcComponentsIn (m.U \ m.nodes) = m.E := by
  refine arcComponentsIn_of_pieces m.finiteE ?_ m.distinct ?_ ?_
  · rintro _ (⟨v,rfl⟩|⟨d,rfl⟩)
    · exact m.pc_tri v
    exact m.pc_bar d
  · rintro _ (⟨v,rfl⟩|⟨d,rfl⟩)
    · rw [m.cl_tri]
      exact fun _ h => ⟨h.1,h.2.2⟩
    rw [m.cl_bar]
    exact fun _ h => ⟨h.1,h.2.2⟩
  ext x
  constructor
  · rintro ⟨h,k⟩
    rcases h with p|p
    · obtain ⟨v,b⟩ := mem_iUnion.mp p
      exact ⟨_,Or.inl (mem_range_self v),b,k⟩
    obtain ⟨d,b⟩ := mem_iUnion.mp p
    exact ⟨_,Or.inr (mem_range_self d),b,k⟩
  rintro ⟨_,(⟨v,rfl⟩|⟨d,rfl⟩),p⟩
  · exact ⟨Or.inl (mem_iUnion.mpr ⟨v,p.1⟩),p.2⟩
  exact ⟨Or.inr (mem_iUnion.mpr ⟨d,p.1⟩),p.2⟩

theorem size_three (m : Mosaic G) (h : K ∈ m.E) (p : (tilde K).ncard = 3) :
    ∃ v, m.tri v = K := by
  rcases h with q|⟨d,rfl⟩
  · exact q
  rw [m.two] at p
  contradiction

theorem size_two (m : Mosaic G) (h : K ∈ m.E) (p : (tilde K).ncard = 2) :
    ∃ d, m.bar d = K := by
  rcases h with ⟨v,rfl⟩|q
  · rw [m.three] at p
    contradiction
  exact q

#print axioms components

end Mosaic

end Cubic

end
end SCG.GMT
