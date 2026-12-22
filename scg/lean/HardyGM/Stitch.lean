import HardyGM.Patch
import GraphMinor.Surface.Dissection
import GraphMinor.Surface.EdgeLens
import GraphMinor.Surface.DiscPolygon

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

local notation "𝕀" => unitInterval
variable {X : Type} [TopologicalSpace X] {f : Fin 2 → ℂ → X}
  {m : ℕ} {i j : Fin 2} {x y : ℂ}

variable {c : ℂ} {L H : Set (Set ℂ)} {e e' : Set ℂ}
namespace Charts
variable (a : Charts m f) (s : Mesh m c L H)
include a s

theorem local_count {u : X} (q : u ∉ twice f (nodes m c)) :
    {G ∈ twice (liftSets f) H | u ∈ G}.encard ≤ 2 := by
  let C := fun i => {G ∈ liftSets f i '' H | u ∈ G}
  have num : {G ∈ twice (liftSets f) H | u ∈ G} = C 0 ∪ C 1 := by
    ext z
    exact or_and_right
  by_cases hi : ∃ i x, x ∈ discInt disk ∧ f i x = u
  · obtain ⟨i,x,k,rfl⟩ := hi
    have small : {G ∈ twice (liftSets f) H | f i x ∈ G} ⊆
        liftSets f i '' {G ∈ H | x ∈ G} := by
      rintro G ⟨h,t⟩
      obtain ⟨j,B,b,rfl⟩ := mem_twice.mp h
      obtain ⟨y,yb,p⟩ := t
      obtain ⟨rfl,rfl⟩ := a.locked i j x y k (s.fan.sub B b yb) p.symm
      exact ⟨B,⟨b,yb⟩,rfl⟩
    have missing : x ∉ nodes m c := fun h => q (mem_twice.mpr ⟨i,x,h,rfl⟩)
    exact (encard_le_encard small).trans ((encard_image_le ..).trans
      (s.fan.count₂ x missing))
  have bound (i) : (C i).encard ≤ 1 := by
    rcases (C i).eq_empty_or_nonempty with h|⟨_,⟨⟨B,b,rfl⟩,x,hx,h⟩⟩
    · simp [h]
    have missing : x ∉ nodes m c := fun v => q (mem_twice.mpr ⟨i,x,v,h⟩)
    have k := s.fan.sub B b hx
    have w : x ∈ discBd disk := by
      by_contra t
      exact hi ⟨i,x,⟨k,t⟩,h⟩
    have r : x ∉ marks m 0 := fun t => missing (Or.inr (Or.inl t))
    have small : C i ⊆ liftSets f i '' {G ∈ H | x ∈ G} := by
      rintro _ ⟨⟨G,g,rfl⟩,y,hy,l⟩
      have eq := a.outside k r (s.fan.sub G g hy) (h.trans l.symm)
      exact ⟨G,⟨g,eq.symm ▸ hy⟩,rfl⟩
    exact (encard_le_encard small).trans ((encard_image_le ..).trans
      (s.fan.count₁ x w missing))
  rw [num]
  exact (encard_union_le ..).trans ((add_le_add (bound 0) (bound 1)).trans (by norm_num))

variable [T2Space X]

theorem stitching : IsGraph (twice f (nodes m c)) (twice (liftSets f) (edges m L)) := by
  refine ⟨(twice_small f s.graph.fin).1,(twice_small (liftSets f) s.graph.fine).1,?_,?_⟩
  · intro g hg
    obtain ⟨i,e,h,rfl⟩ := mem_twice.mp hg
    obtain ⟨u,v,d,l,z⟩ := s.graph.edge e h
    have hj := a.edge_inj s h i
    refine ⟨f i u,f i v,fun k => d (hj l.left_mem l.right_mem k),
      l.image_injOn ((a.cont i).mono (s.lines h)) hj,?_⟩
    rw [← image_pair,← z]
    ext y
    constructor
    · rintro ⟨⟨x,t,rfl⟩,q⟩
      exact ⟨x,⟨t,(a.point s i (s.lines h t)).mp q⟩,rfl⟩
    rintro ⟨x,⟨t,q⟩,rfl⟩
    exact ⟨⟨x,t,rfl⟩,mem_twice.mpr ⟨i,x,q,rfl⟩⟩
  intro g p g' q ne
  obtain ⟨i,e,h,rfl⟩ := mem_twice.mp p
  obtain ⟨j,e',h',rfl⟩ := mem_twice.mp q
  rintro _ ⟨⟨x,w,rfl⟩,⟨y,w',eq⟩⟩
  apply (a.point s i (s.lines h w)).mpr
  exact of_not_not fun t => ne (a.merge s h h' w w' eq.symm t)

theorem lift_face (i : Fin 2) (h : e ∈ H) :
    IsClosedDisc (liftSets f i e) ∧ discBd (liftSets f i e) = f i '' discBd e :=
  (s.fan.disc e h).image_injOn ((a.cont i).mono (s.fan.sub e h))
    (a.faithful (s.fan.sub e h) (s.lonely h) i)

theorem inner_point {z : X} (h : e ∈ H) (w : z ∈ discInt (liftSets f i e)) :
    ∃ t, t ∈ discInt e ∧ t ∈ discInt disk ∧ f i t = z := by
  obtain ⟨⟨t,ht,rfl⟩,r⟩ := w
  have p : t ∈ discInt e := by
    refine ⟨ht,fun q => r ?_⟩
    rw [(a.lift_face s i h).2]
    exact ⟨t,q,rfl⟩
  exact ⟨t,p,⟨s.fan.sub e h ht,fun q => disjoint_left.mp (s.fan.int e h) p (Or.inl q)⟩,rfl⟩

end Charts
#print axioms Charts.stitching
#print axioms Charts.local_count

end Rates.Polygon
end
end SCG.Hardy
