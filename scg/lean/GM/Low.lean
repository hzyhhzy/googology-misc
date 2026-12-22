import GM.LowDist
import GM.Rules
import GraphMinor.GM19.RadialExists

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
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [T2Space Shat] [Nonempty α]
open Topology GM11 Slice

theorem not_wide (cap : IsCappedSurface S Shat) (h : ¬Wide cap n x) :
    (∃ K, IsCrossLine χ.Φ x.Γ (4*(n+1)+3) K) ∨
    ∃ K, IsCutShape cap χ.Φ x.Γ (4*n+3) K := by
  have := χ.connected
  have := cap.connected
  have c := x.fits.internally_three_connected
  obtain ⟨r⟩ := c.nonempty_radialDrawing χ.isSurface cap
  rcases lt_or_ge ((n+1 : ℕ) : ℕ∞) (Painting.dist r) with l|l
  · have b : Painting.rep r ≤ n :=
      le_of_not_gt (fun u => h ⟨r,u,(Nat.cast_le.mpr (Nat.le_succ _)).trans_lt l⟩)
    exact Or.inr (exists_shape χ.isSurface r c x.fits l b)
  exact Or.inl (exists_crossLine χ.isSurface r x.fits l)

theorem low_bound (ph : Phase m cap f) (v : Visible b0 Q) (cl : IsPaintingClass χ A) :
    Low b0 cap ((T.pull f).accepted A) := by
  intro n
  refine Paid.split (dist_bound ph v cl (4*(n+1)+3)) (rep_bound ph v cl (4*n+3))
    (fun x => ∃ K, IsCrossLine χ.Φ x.Γ (4*(n+1)+3) K) (fun _ _ d i => ⟨d.1,i⟩) ?_
  exact fun _ _ d k => ⟨d.1,(not_wide cap d.2).resolve_left k⟩

theorem low : RuleLow := by
  intro j k P Q S Shat α _ _ _ _ _ χ cap T d m f A _ cl ph b _ v
  exact low_bound ph v cl

#print axioms low

end Paint

end
end SCG.GMT
