import GM.TrimPorts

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

/-- Three boundary ports on each closed disc, joined in pairs by disjoint arcs. -/
structure Mosaic (G : SCG.Graph V) [Fintype V] where
  g : Sound G
  D : V → Set Globe
  wire : Dart V → Set Globe
  pt : Dart V → Globe
  disc : ∀ v, IsClosedDisc (D v)
  sep : Pairwise (fun v w => Disjoint (D v) (D w))
  rev : ∀ d, wire (G.mate d) = wire d
  hit : ∀ {u d e}, u ∈ wire d → u ∈ wire e → d = e ∨ d = G.mate e
  edge : ∀ d, IsLineWithEnds (wire d) (pt d) (pt (G.mate d))
  onBd : ∀ d, pt d ∈ discBd (D d.1)
  atDisc : ∀ d, wire d ∩ D d.1 = {pt d}
  away : ∀ {v d}, v ≠ d.1 → v ≠ (G.mate d).1 → Disjoint (D v) (wire d)

theorem mosaic {g : Sound G} (q : plane g) : Nonempty (Mosaic G) := by
  obtain ⟨f⟩ := sketch q
  obtain ⟨D⟩ := f.discs
  obtain ⟨C,r⟩ := Sketch.cuts D g
  refine ⟨⟨g,D.D,fun d => (C d).J,fun d => (C d).s,D.disc,D.sep,fun d => (r d).1,
    fun {_ d e} => (C d).hit (C e),?_,?_,fun d => (C d).left,
    fun {_ d} a b => (D.away a b).mono_right (C d).sub⟩⟩
  · intro d
    rw [(r d).2]
    exact (C d).arc
  intro d
  rw [← GM11.IsClosedDisc.frontier_eq_discBd closed (D.disc _)]
  exact (C d).fst

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}

theorem inside (m : Mosaic G) (d) : m.pt d ∈ m.D d.1 := discBd_subset _ (m.onBd d)
theorem start (m : Mosaic G) (d) : m.pt d ∈ m.wire d := (m.edge d).left_mem

theorem same (m : Mosaic G) (a : u ∈ m.D v) (b : u ∈ m.D w) : v = w :=
  by_contra fun h => disjoint_left.mp (m.sep h) a b

theorem inj (m : Mosaic G) : Function.Injective m.pt := by
  intro d e h
  have k : d.1 = e.1 := m.same (m.inside d) (h.symm ▸ m.inside e)
  exact (m.hit (m.start d) (h.symm ▸ m.start e)).resolve_right
    (fun n => m.g.full e ((congrArg Prod.fst n).symm.trans k))

theorem edges (m : Mosaic G) : Link.Edges G m.wire := by
  constructor
  intro d e
  constructor
  · intro h
    exact m.hit (m.start d) (h ▸ m.start d)
  rintro (rfl|rfl)
  · rfl
  exact m.rev _

theorem touch (m : Mosaic G) (a : u ∈ m.D v) (b : u ∈ m.wire d) :
    (v = d.1 ∧ u = m.pt d) ∨ (v = (G.mate d).1 ∧ u = m.pt (G.mate d)) := by
  by_cases k : v = d.1
  · exact Or.inl ⟨k,mem_singleton_iff.mp ((m.atDisc d).subset ⟨b,k ▸ a⟩)⟩
  have k' : v = (G.mate d).1 := by_contra (fun z => disjoint_left.mp (m.away k z) a b)
  exact Or.inr ⟨k',mem_singleton_iff.mp
    ((m.atDisc _).subset ⟨(m.rev _).symm ▸ b,k' ▸ a⟩)⟩

#print axioms mosaic
#print axioms inj
end Mosaic

end Cubic

end
end SCG.GMT
