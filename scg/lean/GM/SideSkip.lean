import GM.SideCost
import GM.Rules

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

variable {side : Set S} {lab : Set S' → Option α}
-- Adapted from GraphMinor/GM19/SideScheme.lean (wellBehaved_side).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

omit [T2Space S] in
theorem used (h : T.Allows s x) (i : side ∈ χ.Φ.longSides)
    {w : List α} (u : IsBorderLabels x side w) :
    ∀ z ∈ w, (T.rim ⟨side,i⟩).on s z := by
  obtain ⟨_,_,c,e,a,b,_,_,o,_,l⟩ := u
  intro z d
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp d
  rw [l ⟨j,v⟩]
  obtain ⟨m,t⟩ := o.2.2.2.1 ⟨j,v⟩
  obtain ⟨y,g⟩ := m.1
  exact h.long _ m ⟨side,i⟩ ⟨⟨y,g,(i.1.2.1 (t g)).1⟩,t⟩

def missing (side : Set S) (ψ : S' → S) (lab : Set S' → Option α) (x : ColouredPainting χ) :=
  ∀ R w, lab R = some w → ∀ e ∈ x.Γ.E, e ⊆ ψ '' R → ¬ (χ.ΩS side).le w (x.φ e)

variable [Nonempty S']

theorem skip (hs : side ∈ χ.Φ.longSides)
    (hnone : ∀ R, ¬ψ '' R ⊆ side → lab R = none)
    (b : missing side ψ lab x) (D : FrameData χ.Φ x.Γ K ψ) (hA : IsAnchored x.Γ K)
    (a : (palette T a₀ D₀ hF flip).Allows s (fragPainting D₀ hF flip x D hA)) :
    (shortened T a₀ D₀ hF flip lab).Allows s (fragPainting D₀ hF flip x D hA) := by
  refine ⟨a.two,a.three,?_⟩
  intro e m t u
  refine ⟨a.long e m t u,?_⟩
  intro w hw
  have hRs : ψ '' t.1 ⊆ side := by
    by_contra hn
    rw [hnone t.1 hn] at hw
    contradiction
  have ha := D.mem_arcs_of_border flip m u.1
  obtain ⟨y,hy⟩ := ha.1
  have hyb : ψ y ∈ bd S := (hs.1.2.1 (hRs (mem_image_of_mem _ (u.2 hy)))).1
  obtain ⟨hE,-⟩ := D.pull.image_border_edge ha hy hyb
  have e' : χ.ΩS (old t).val = χ.ΩS side :=
    (same t).symm.trans (fragScheme_ΩS ⟨y,u.2 hy⟩ hs.1 hRs)
  change ¬(χ.ΩS (old t).val).le w (fragφ x ψ a₀ e)
  rw [e',fragφ_eq hE]
  exact b _ _ hw _ hE (image_mono u.2)

#print axioms used
#print axioms skip
end Slice

end Paint

end
end SCG.GMT
