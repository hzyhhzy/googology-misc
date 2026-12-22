import GM.PivotArms
import GM.Normalize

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

open Topology
theorem map_spin (p : Spin) (f : α → β) (l : List α) :
    (p.turn l).map f = p.turn (l.map f) := by
  by_cases h : l.length = 3
  · apply List.ext_getElem (by simp)
    intro i a b
    rw [List.getElem_map, Spin.at3 _ h, Spin.at3 _ ((List.length_map ..).trans h),List.getElem_map]
  rw [Spin.out _ h,Spin.out _ (by simpa using h)]

theorem map_word (M : Motion I) (p : Spin) (x : I) (f : α → β) (l : List α) :
    (M.word p x l).map f = M.word p x (l.map f) := by
  unfold Motion.word
  split
  · exact map_spin p f l
  rfl

def shift (g : S ≃ₜ S) (t : Set S → Spin) := fun e => t (g.symm '' e)

theorem shift_at (g : S ≃ₜ S) (t : Set S → Spin) (e : Set S) :
    step (shift g t) (g '' e) = step t e := by
  simp [shift,step,ncard_tilde_image,Set.image_image]

theorem image (M : Pivot χ.Ω3) (t : Set S → Spin) {g : S ≃ₜ S} (v : IsColouredImage g x y) :
    IsColouredImage g (M.rep t x) (M.rep (shift g t) y) := by
  refine ⟨v.U,v.V,?_,?_⟩
  · intro e a
    rw [γ,γ,v.φ e a,v.γ e a,shift_at,map_word]
  intro e a
  rw [φ,φ,shift_at,v.φ e a]

variable [T2Space S]

theorem back {x' y' : ColouredPainting χ}
    (h : aligned χ x x') (k : aligned χ y y') (r : M.flex x' y') : M.flex x y := by
  obtain ⟨a,e,u⟩ := h
  obtain ⟨t,f⟩ := r
  exact ⟨_,aligned.back ⟨a,e,(M.image t u.symm).symm⟩ k f⟩

theorem sub_image {X Y X' Y' : Place χ} {f g : S ≃ₜ S}
    (a : IsColouredImage f X.P X'.P) (b : IsColouredImage g Y.P Y'.P)
    (v : X'.L.M.vertexSet = f '' X.L.M.vertexSet)
    (e : X'.L.M.edgeSet = (fun z => f '' z) '' X.L.M.edgeSet) {σv : S → Set S}
    {σe : Set S → Set S} (h : IsSubInflationIn (M.rep t X.P).Γ X.L.M Y.P.Γ σv σe) :
    IsSubInflationIn (M.rep (shift f t) X'.P).Γ X'.L.M Y'.P.Γ
      (imgV f g σv) (imgE f g σe) := by
  rw [← M.core (shift f t) X']
  exact IsSubInflationIn.image (X₁ := M.place t X) (X₂ := Y)
    (Y₁ := M.place (shift f t) X') (Y₂ := Y') (M.image t a) b
    (by rwa [core,core]) (by rwa [core,core]) (by rwa [core])

#print axioms sub_image

end Pivot

end Paint

end
end SCG.GMT
