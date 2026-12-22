import GM.PivotImage
import GM.Slice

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

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

open Topology GM11

theorem frame (M : Pivot χ.Ω3) (t : Set S → Spin) (D : FrameData χ.Φ x.Γ K ψ) :
    FrameData χ.Φ (M.rep t x).Γ K ψ :=
  ⟨⟨D.pull.surface,D.pull.frag,D.pull.inter,D.pull.two⟩,(M.rep t x).fits,D.two,D.K_bd⟩

def Linked (x : ColouredPainting χ) (ψ : S' → S) (t : Set S → Spin) (r : Set S' → Spin) :=
  ∀ e ∈ x.Γ.E, ¬ Painting.IsBorder e → (ψ ⁻¹' e).Nonempty → r (ψ ⁻¹' e) = t e

variable [Nonempty S'] {p : Set S'} {r : Set S' → Spin}

omit [Nonempty S'] in
theorem lift_step (D : FrameData χ.Φ x.Γ K ψ) (a : Linked x ψ t r)
    (h : p ∈ liftPieces x.Γ ψ) :
    ψ '' p ∈ x.Γ.E ∧ step r p = step t (ψ '' p) := by
  obtain ⟨e,m,b,f,rfl⟩ := h
  have g := D.pull.subset_R m b f
  have v : ψ '' (ψ ⁻¹' e) = e := image_preimage_eq_of_subset (g.trans (image_subset_range _ _))
  rw [v]
  exact ⟨m,by simp only [step,D.pull.ncard_tilde m g,a e m b f]⟩

theorem walk (M : Pivot χ.Ω3) (D : FrameData χ.Φ x.Γ K ψ)
    (a : Linked x ψ t r) (h : p ∈ (D.paint flip).E) :
    ((M.frame t D).paint flip).γ p =
      M.word (step r p) (fragφ x ψ a₀ p) ((D.paint flip).γ p) ∧
      fragφ (M.rep t x) ψ a₀ p = M.act (step r p) (fragφ x ψ a₀ p) := by
  change pullγ (M.rep t x).Γ ψ ((M.frame t D).borderMarch flip) p =
    M.word (step r p) (fragφ x ψ a₀ p) (pullγ x.Γ ψ (D.borderMarch flip) p) ∧ _
  by_cases q : p ∈ liftPieces x.Γ ψ
  · obtain ⟨u,z⟩ := lift_step D a q
    have q' : p ∈ liftPieces (M.rep t x).Γ ψ := q
    have u' : ψ '' p ∈ (M.rep t x).Γ.E := u
    rw [pullγ_lift q',pullγ_lift q,fragφ_eq u,fragφ_eq u',φ,z]
    unfold liftMarch
    rw [γ,map_word]
    exact ⟨rfl,rfl⟩
  have q' : p ∉ liftPieces (M.rep t x).Γ ψ := q
  have z := ((D.mem_paint_E flip).mp h).resolve_right q
  obtain ⟨w,m⟩ := z.1
  have k := ((D.paint flip).border_edge _ h ⟨w,m,(z.2.1 m).1⟩).1
  rw [pullγ_arc q',pullγ_arc q,skip r k,Motion.word_one,M.one]
  refine ⟨rfl,?_⟩
  have u : (tilde (ψ '' p)).ncard ≠ 3 := by
    rw [D.pull.tilde_image_arc z]
    have f := ((D.paint flip).edge_shape _ h).elim (·.2.1) (·.2.1)
    have d : (ψ '' tilde p).ncard ≤ (tilde p).ncard := ncard_image_le (f := ψ) f
    omega
  by_cases d : ψ '' p ∈ x.Γ.E
  · have d' : ψ '' p ∈ (M.rep t x).Γ.E := d
    rw [fragφ_eq d',fragφ_eq d,φ,step,ite_eq_right u,M.one]
  have d' : ψ '' p ∉ (M.rep t x).Γ.E := d
  exact (ite_eq_right d').trans (ite_eq_right d).symm

theorem fragment (M : Pivot χ.Ω3) (D : FrameData χ.Φ x.Γ K ψ)
    (a : Linked x ψ t r) (b : IsAnchored x.Γ K)
    {z : ColouredPainting (fragScheme χ a₀ D₀ hF flip)}
    (u : linear (rep (χ := fragScheme χ a₀ D₀ hF flip) M r
      (fragPainting D₀ hF flip x D b)) z) :
    linear (fragPainting D₀ hF flip (M.rep t x) (M.frame t D) b) z := by
  have g := IsFramePreservingHomeo.refl' (fragScheme χ a₀ D₀ hF flip).Φ
  refine aligned.back ⟨_,g,?_,?_,?_,?_⟩ ⟨_,g,?_,?_,?_,?_⟩ u
  · simp; rfl
  · simp; rfl
  · intro e h
    simp
    exact (M.walk (a₀ := a₀) D a (flip := flip) h).1.symm
  · intro e h
    simp
    exact (M.walk (a₀ := a₀) D a (flip := flip) h).2.symm
  all_goals simp

#print axioms fragment

end Pivot

end Paint

end
end SCG.GMT
