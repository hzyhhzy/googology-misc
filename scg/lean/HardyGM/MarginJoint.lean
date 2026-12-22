import HardyGM.MarginExact

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.Surface GraphMinor.GM20
open SCG.GMT TreesOf Costs Set LargeCore Rates Flex
namespace Initial
variable {F : Fare} {p θ m k : ℕ} {T : Set GradedSurface}
  {G : ℕ → Fare} {J K W B H : ℕ → ℕ}

/-- A possible replacement for the quantitative outer structure theorem.
The number of surfaces and the number of codes may both be much larger
than the clique exclusion parameter. -/
def Profile (J K W : ℕ → ℕ) :=
  ∀ p, 5 ≤ p → ∃ T : Set GradedSurface, 1 ≤ J p ∧ T.Finite ∧ Shells p (J p) T ∧
    Flex.allowance (J p) ≤ K p ∧ T.ncard ≤ K p ∧
    (∀ X ∈ T, SurfaceBudget (W p) X) ∧
    2*J p+3+exceptions (J p)+1 ≤ W p ∧ cellCount (2*W p+2) ≤ K p

theorem profile : Profile shellThreshold tariff window := by
  intro p _
  obtain ⟨T,l,f,b,h,shell⟩ := shells_tame p
  exact ⟨T,l,f,shell,le_max_left ..,b.trans ((le_max_left ..).trans (le_max_right ..)),
    fun _ e => (h _ e).more (le_max_left ..),le_max_right ..,(le_max_right ..).trans (le_max_right ..)⟩

def tier (P : Fare) (J : ℕ → ℕ) (G : ℕ → Fare) (p : ℕ) :=
  max (Core.tier P) ((G p).margin + 6*(J p)^2 + 4*J p + 21) + 3 + 4

theorem joint {P : Fare} (plane : ∀ p, Branch p GMT.planar P)
    (h : Profile J K W) (y : Tame J) (k : Tame K)
    (g : Costs.Uniform G) (r : ∀ p, 5 ≤ p → Sharp (W p) (G p)) :
    PeakCores (tier P J G) := by
  have claim : ∀ p, 5 ≤ p →
      Branch p (fun x => ¬GMT.planar x) (nonplaneFee (K p) (J p) (G p)) := by
    intro p e
    obtain ⟨T,b,f,s,a,v,w,q,l⟩ := h _ e
    exact nonplane_branch b f s a v w q l (r _ e)
  have a := joint_peak (Costs.Uniform.fixed P) (nonplane_uniform g k y)
    (fun p _ => plane p) claim
  refine raise a ?_
  intro p _
  unfold tier peakTier Core.tier Core.top
  rw [margin]
  omega

theorem polynomial (h : Profile J K W) (y : Tame J) (k : Tame K)
    (g : Costs.Uniform G) (r : ∀ p, 5 ≤ p → Sharp (W p) (G p)) (b : Poly B)
    (v : ∀ p, 5 ≤ p → J p ≤ B p ∧ (G p).margin ≤ B p) :
    scgOrdinal = bmsOrdinal ∧ PolyEq lengthSCG hardy ∧ PolyEq lengthSSCG hardy := by
  obtain ⟨P,plane⟩ := Plane.fixed
  have a := joint plane h y k g r
  have poly := (Poly.const (Core.tier P)).add
    ((((b.add ((Poly.const 6).mul (b.mul b))).add ((Poly.const 4).mul b)).add (Poly.const 21)).add
      (Poly.const 7))
  refine PeakCores.actual (raise a ?_) poly
  intro p e
  obtain ⟨t,q⟩ := v _ e
  have l := Nat.pow_le_pow_left t 2
  unfold tier
  simp only [Nat.pow_two] at l ⊢
  omega

end Initial
#print axioms Initial.polynomial

end
end SCG.Hardy
