import HardyGM.FlexNonplane
import HardyGM.PlaneBound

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

def nonplaneFee (k θ : ℕ) (F : Fare) :=
  outerFee k θ (Flex.bump k (hallFee k F))

theorem margin (k θ : ℕ) (F : Fare) :
    (nonplaneFee k θ F).margin = F.margin + 6*θ^2 + 4*θ + 14 := by
  have b : (heartFee k θ (Flex.bump k (hallFee k F))).margin =
      F.margin + 3*θ^2 + 4*θ + 9 := by
    change (planFee k θ (Flex.bump k (hallFee k F))).margin = _
    unfold planFee trimFee
    simp only [(repeat_bounds _ _ _).1]
    unfold hallFee sideFee Flex.bump
    simp only [(repeat_bounds _ _ _).1]
    omega
  unfold nonplaneFee outerFee
  rw [tangle_margin,b]
  omega

theorem nonplane_uniform (h : Costs.Uniform G) (g : Tame K) (y : Tame J) :
    Costs.Uniform (fun p => nonplaneFee (K p) (J p) (G p)) :=
  outer_uniform g y (repeat_uniform g (Tame.const 4) h)

theorem nonplane_branch (b : 1 ≤ θ) (e : T.Finite) (h : Shells p θ T)
    (a : Flex.allowance θ ≤ k) (v : T.ncard ≤ k) (w : ∀ X ∈ T, SurfaceBudget m X)
    (q : 2*θ+3+exceptions θ+1 ≤ m) (l : cellCount (2*m+2) ≤ k) (g : Sharp m F) :
    Branch p (fun x => ¬GMT.planar x) (nonplaneFee k θ F) :=
  nonplanar_rate b e h a (Sharp.gathered_test g e v w q l)

theorem actual_margin (G : ℕ → Fare) (p : ℕ) :
    (totalFee G p).margin = (G (window p)).margin + 6*(shellThreshold p)^2 +
      4*shellThreshold p + 14 :=
  margin (tariff p) (shellThreshold p) (G (window p))

theorem raise (u : PeakCores J) (e : ∀ p, 5 ≤ p → J p ≤ K p) : PeakCores K := by
  obtain ⟨Y,F,h,l,a⟩ := u
  refine ⟨Y,F,h,l,?_⟩
  intro p k j g P D M L b
  exact Tiered.mono (a p k g D M L b) (e p k) le_rfl (fun _ => le_rfl)

end Initial
#print axioms Initial.actual_margin

end
end SCG.Hardy
