import HardyGM.Stitch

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

variable [T2Space X]

theorem assemble : IsDissection (twice f (nodes m c)) (twice (liftSets f) (edges m L))
    (twice (liftSets f) H) := by
  have k : ⋃₀ (edges m L) = discBd disk ∪ ⋃₀ L := by
    rw [edges,sUnion_union,s.rim.cover]
  refine ⟨a.stitching s,(twice_small (liftSets f) s.fan.finS).1,?_,?_,?_,?_,?_,
    fun _ h => a.local_count s h⟩
  · intro G g
    obtain ⟨i,B,b,rfl⟩ := mem_twice.mp g
    exact (a.lift_face s i b).1
  · refine eq_univ_of_forall (fun z => ?_)
    obtain ⟨i,x,h,rfl⟩ := a.onto z
    rw [←s.fan.cover] at h
    obtain ⟨B,b,h⟩ := h
    exact ⟨_,mem_twice.mpr ⟨i,B,b,rfl⟩,x,h,rfl⟩
  · intro G g
    obtain ⟨i,B,b,rfl⟩ := mem_twice.mp g
    rw [(a.lift_face s i b).2]
    rintro _ ⟨x,h,rfl⟩
    have v : x ∈ ⋃₀ (edges m L) := k.symm ▸ s.fan.bd B b h
    obtain ⟨e,d,t⟩ := v
    exact ⟨_,mem_twice.mpr ⟨i,e,d,rfl⟩,x,t,rfl⟩
  · intro G g
    obtain ⟨i,B,b,rfl⟩ := mem_twice.mp g
    refine disjoint_left.mpr ?_
    rintro z h ⟨E,t,l⟩
    obtain ⟨j,u,v,rfl⟩ := mem_twice.mp t
    obtain ⟨x,r,m,rfl⟩ := a.inner_point s b h
    obtain ⟨y,hy,q⟩ := l
    obtain ⟨rfl,rfl⟩ := a.locked i j x y m (s.lines v hy) q.symm
    have y : x ∈ ⋃₀ (edges _ L) := ⟨_,v,hy⟩
    exact disjoint_left.mp (s.fan.int B b) r (k ▸ y)
  intro G g G' g' ne
  obtain ⟨i,B,b,rfl⟩ := mem_twice.mp g
  obtain ⟨j,B',b',rfl⟩ := mem_twice.mp g'
  refine disjoint_left.mpr ?_
  rintro z h ⟨y,hy,q⟩
  obtain ⟨x,r,p,rfl⟩ := a.inner_point s b h
  obtain ⟨rfl,rfl⟩ := a.locked i j x y p (s.fan.sub B' b' hy) q.symm
  exact disjoint_left.mp (s.fan.disj B b B' b' (fun eq => ne (congrArg _ eq))) r hy

end Charts

def SmallCells (m : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (V : Set X) (E H : Set (Set X)), IsDissection V E H ∧
    V.ncard ≤ 8*m+2 ∧ E.ncard ≤ 12*m ∧ H.ncard ≤ 8*m

variable [T2Space X]

theorem Charts.small (a : Charts m f) : SmallCells m X := by
  obtain ⟨c,L,H,s⟩ := (rim a.pos).slice
  refine ⟨_,_,_,a.assemble s,?_,?_,?_⟩
  · refine (twice_small f s.graph.fin).2.trans ?_
    have k : (insert c (tips m)).ncard ≤ (tips m).ncard+1 := ncard_insert_le _ _
    have d := tips_small m
    omega
  · refine (twice_small (liftSets f) s.graph.fine).2.trans ?_
    have k := ncard_union_le (paths m) L
    have v : (paths m).ncard ≤ 2*m := short_range _
    have d := s.length.le.trans (tips_small m)
    omega
  refine (twice_small (liftSets f) s.fan.finS).2.trans ?_
  have d := s.count.le.trans (tips_small m)
  omega

theorem small_dissection {a b d : ℕ} (e : X ≃ₜ SurfaceModel a b d) :
    SmallCells (2*(2*a+b+d)+2) X := by
  obtain ⟨f,h⟩ := presents_model a b d
  have v : Presents (modelW a b (2*a+b+d)) (e.symm ∘ f) := by
    refine ⟨e.symm.continuous.comp_continuousOn h.1,?_,fun x hx y hy => ?_⟩
    · rw [Set.image_comp,h.2.1,Set.image_univ,Set.range_eq_univ.mpr e.symm.surjective]
    exact e.symm.injective.eq_iff.trans (h.2.2 x hx y hy)
  exact (charts_model v).small

#print axioms small_dissection

end Rates.Polygon
end
end SCG.Hardy
