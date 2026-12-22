import GM.Slice
import GM.Phase
import GraphMinor.GM19.Section15p
import GraphMinor.GM19.Section4c

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S] {S' : Type} [TopologicalSpace S']
  [T2Space S'] {K : GM19.Drawing S} {ψ : S' → S} {Γ : GM19.Painting S}
  {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ} {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

open Topology GM11
variable {X Y : Place χ} {l : List S} {n : ℕ}
namespace Slice


theorem loss (hd : χ.IsDisjoint)
    (a : ColouredPainting (fragScheme χ a₀ D₀ hF flip))
    (r : (fragScheme χ a₀ D₀ hF flip).IsRefinement χ) :
    Function.Injective (old (a₀ := a₀) (D₀ := D₀) (hF := hF) (flip := flip)) ∧
    (Function.Surjective (old (a₀ := a₀) (D₀ := D₀) (hF := hF) (flip := flip)) →
      (fragScheme χ a₀ D₀ hF flip).Φ.shortSides.ncard < χ.Φ.shortSides.ncard) := by
  let w := fragScheme χ a₀ D₀ hF flip
  obtain ⟨_,_,_,f,i,m,u,l⟩ := r
  have k : ∀ t : w.Φ.longSides, (old t).val = f t.val := by
    intro t
    obtain ⟨p,z⟩ := exists_isBorderLabels w.isSurface a t.2
    obtain ⟨x,h⟩ := List.exists_mem_of_ne_nil p z.1
    have g := z.2.1 x h
    have b := (m _ t.2).E_subset g
    rw [same t] at g
    by_contra e
    exact disjoint_left.mp (hd.disj_S_S _ (old t).2.1 _ (i t.2).1 e) g b
  constructor
  · intro t z e
    refine Subtype.ext (by_contra fun b => ?_)
    have t' := u _ t.2 _ z.2 b (by rw [← k t,← k z,e])
    exact t'.2 (by rw [same t,k])
  intro onto
  refine l ?_
  intro s h
  obtain ⟨t,e⟩ := onto ⟨s,h⟩
  exact ⟨t.1,t.2,(k t).symm.trans (congrArg Subtype.val e),by rw [same t,e]⟩

theorem saved (m : Account T d) (hd : χ.IsDisjoint)
    (a : ColouredPainting (fragScheme χ a₀ D₀ hF flip))
    (r : (fragScheme χ a₀ D₀ hF flip).IsRefinement χ) :
    ∃ u : Account (palette T a₀ D₀ hF flip) d,
      u.slots.value < m.slots.value ∨ u.slots.value = m.slots.value ∧
        (fragScheme χ a₀ D₀ hF flip).Φ.shortSides.ncard < χ.Φ.shortSides.ncard := by
  obtain ⟨i,h⟩ := loss hd a r
  let w := fragScheme χ a₀ D₀ hF flip
  let g : w.Φ.longSides → χ.Φ.longSides := old
  by_cases o : Function.Surjective g
  · refine ⟨⟨m.main,m.slots.keep g i,fun t => ?_⟩,Or.inr ⟨rfl,h o⟩⟩
    rw [same t]
    exact m.rim (g t)
  unfold Function.Surjective at o
  push Not at o
  obtain ⟨t,z⟩ := o
  have : Finite w.Φ.longSides := w.Φ.finite_longSides.to_subtype
  obtain ⟨L,v,e⟩ := m.slots.shrink t g (fun _ _ a _ => i a) (fun x => m.slots.cost (g x))
    (fun _ _ => rfl) (fun x p => (z x p).elim) (fun x p => (z x p).elim)
  refine ⟨⟨m.main,L,fun t => ?_⟩,Or.inl v⟩
  rw [same t,e t]
  exact m.rim (g t)

#print axioms saved

end Slice

end Paint

end
end SCG.GMT
