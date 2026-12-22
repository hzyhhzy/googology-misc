import GM.PlaneOrTripod
import GM.CablePaths
import GraphMinor.GM12.Section4VertexDiscs
import GraphMinor.GM12.Section4ResidualArc

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
abbrev Globe := OnePoint EuclideanPlane

theorem sphere : IsSphere Globe := ⟨Homeomorph.refl _⟩
theorem closed : IsClosedSurface Globe := (GM11.IsSphere.isClosedSurface sphere).1
theorem connected : ConnectedSpace Globe := (GM11.IsSphere.isClosedSurface sphere).2

variable {d e : Dart V}

/-- The three-valent embedding before the vertex discs are excised. -/
structure Sketch (G : SCG.Graph V) where
  pt : V → Globe
  line : Dart V → Set Globe
  inj : Function.Injective pt
  arc : ∀ d, IsLineWithEnds (line d) (pt d.1) (pt (G.mate d).1)
  rev : ∀ d, line (G.mate d) = line d
  avoid : ∀ {v d}, pt v ∈ line d → v = d.1 ∨ v = (G.mate d).1
  meet : ∀ {u d e}, u ∈ line d → u ∈ line e →
    d = e ∨ d = G.mate e ∨ u ∈ range pt

theorem Sound.dart (g : Sound G) (h : d.1 = e.1) (k : (G.mate d).1 = (G.mate e).1) :
    d = e := by
  obtain ⟨v,i⟩ := d
  obtain ⟨w,j⟩ := e
  change v = w at h
  subst w
  exact Prod.ext rfl (g.inj v k)

theorem sketch {g : Sound G} (q : plane g) : Nonempty (Sketch G) := by
  obtain ⟨f⟩ := q
  let ι : ℂ → Globe := fun t => (complexPlane t : EuclideanPlane)
  have h : IsEmbedding ι := OnePoint.isOpenEmbedding_coe.isEmbedding.comp
    complexPlane.toHomeomorph.isEmbedding
  have a : ∀ d : Dart V, (simple g).Adj d.1 (G.mate d).1 := fun d => ⟨d.2,rfl⟩
  refine ⟨⟨ι ∘ f.pt,fun d => ι '' f.line d.1 (G.mate d).1,
    h.injective.comp (injOn_univ.mp f.injOn),fun d =>
      IsLineWithEnds.map_of_embedding h (f.isLine _ (mem_univ _) _ (mem_univ _) (a d)),?_,?_,?_⟩⟩
  · intro d
    rw [G.flip, f.line_comm]
  · rintro v d ⟨z,m,r⟩
    have b : z = f.pt v := h.injective r
    exact f.avoid _ (mem_univ _) _ (mem_univ _) (a d) _ (mem_univ _) (b ▸ m)
  rintro _ d e ⟨z,m,rfl⟩ ⟨y,n,r⟩
  obtain rfl : y = z := h.injective r
  by_cases k : s(d.1,(G.mate d).1) = s(e.1,(G.mate e).1)
  · rcases Sym2.eq_iff.mp k with b|b
    · exact Or.inl (g.dart b.1 b.2)
    exact Or.inr (Or.inl (g.dart b.1 (by rw [G.flip]; exact b.2)))
  obtain ⟨x,_,rfl⟩ := f.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
    _ (mem_univ _) (a d) (a e) k ⟨m,n⟩
  exact Or.inr (Or.inr ⟨x,rfl⟩)

#print axioms sketch

end Cubic

end
end SCG.GMT
