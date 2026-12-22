import HardyGM.ArcBoundary
import HardyGM.ArcCover

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}


variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

omit [T2Space S] [T2Space Y] [T2Space Z] in
theorem cuff_arc (hY : IsSurface Y) (y : Y)
    (r : AbstractCut b inner φ ξ η) (T : Z → Y) (c : Continuous T)
    (s : Surjective T) (u : ∀ z, T z ∈ bd Y ↔ z ∈ bd Z) :
    numCuffs (connectedComponent y) ≤ 2*m := by
  let A : Bool × Fin m → Set Y := fun i =>
    (T ∘ if i.1 then ξ i.2 else η i.2) '' Icc 0 1
  have q : Nat.card (Bool × Fin m) = 2*m := by simp
  rw [← q]
  refine cuff_cover hY y A ?_ ?_ ?_
  · rintro ⟨j,i⟩
    apply isPreconnected_Icc.image
    apply c.comp_continuousOn
    cases j
    · exact r.cη _
    exact r.cξ _
  · rintro ⟨j,i⟩ _ ⟨t,ht,rfl⟩
    apply (u _).mpr
    cases j
    · exact r.bdη _ _ ht
    exact r.bdξ _ _ ht
  intro x hx
  obtain ⟨z,rfl⟩ := s x
  obtain ⟨i,t,ht,e⟩ := r.cover z ((u z).mp hx)
  rcases e with rfl|rfl
  · exact ⟨(true,i),t,ht,rfl⟩
  exact ⟨(false,i),t,ht,rfl⟩

/-- The number of cuffs after a single topologically simple cut depends
only on the previous number of cuffs, regardless of the size of the
auxiliary graph witnessing the cut. -/
theorem Narrow.delta (a : Narrow F) (hS : IsSurface S) [ConnectedSpace S] (hF : IsClosed F)
    (hY : IsSurface Y) (hψ : IsCutMap ψ F) (y : Y) :
    numCuffs (connectedComponent y) ≤ 4*numCuffs S + 8 := by
  obtain ⟨m,b,i,k,g,e,Z,_,_,φ,ξ,η,hZ,r⟩ := a.realize hS
  obtain ⟨p,l⟩ := doubled_bd e g r
  obtain ⟨T,c,s,u⟩ := factor hZ hY r.cont r.surj p l hψ hF
  refine (cuff_arc hY y r T c s ?_).trans (by unfold numCuffs;omega)
  intro z
  rw [cut_map_bd hY hψ hF, both_sides e g r]
  exact iff_of_eq (congrArg (fun x => x ∈ bd S ∪ F) (congrFun u z))

end Rates.Features
#print axioms Rates.Features.Narrow.delta

end
end SCG.Hardy
