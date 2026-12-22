import HardyGM.WheelSize
import HardyGM.Bridge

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint TreesOf Costs
namespace PaintCost
variable {S Shat α β I Φ : Type} [TopologicalSpace S] [TopologicalSpace Shat]
  [Preorder Φ] {χ : ColourScheme S α} {hd : χ.IsDisjoint} {rot : Pivot χ.Ω3}
  {cap : IsCappedSurface S Shat} {w : Lane} {θ : ℕ}
  {H : I → ColouredPainting χ} {D : Family P I} {T : Roster P (Place χ)}
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)} {cost : Stamped Φ → ℕ}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable {m : ℕ}
  {K : GM19.Drawing S} {x : ColouredPainting χ}
  {C : Roster P (ColouredPainting χ)}

open GraphMinor.GM10
variable {B : ℕ} {ω : Set S → List α}
  {test : TangleDatum cap χ → Prop}

variable {mask : Set S → Prop}

open Rates
variable {a₀ b₀ c₀ : ℕ} {triples : Bool} {y : ColouredPainting χ}
  {U' : Fare} {C₀ : Roster P (ColouredPainting χ)}

variable {A₁ A₂ : Amplifier} {F' Z : ℕ → Fare}
  {τ : StepRate} {W W' : Load} {ν : ℕ}


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

variable {b₁ : Charge}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

def rowSize (b t c : ℕ) := 2*(3*(4*b+5)*(t+c))

theorem rowSize_tame {U V Z : ℕ → ℕ} (x : Tame U) (y : Tame V) (z : Tame Z) :
    Tame (fun n => rowSize (U n) (V n) (Z n)) :=
  (Tame.const 2).mul (((Tame.const 3).mul (((Tame.const 4).mul x).add (Tame.const 5))).mul
    (y.add z))

theorem rowSize_le {b t c : ℕ} (x : b ≤ ν) (y : t ≤ ν) (z : c ≤ ν) :
    rowSize b t c ≤ 6*cutters ν := by
  have r : rowSize b t c ≤ rowSize ν ν ν :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ x) _)) (Nat.add_le_add y z))
  refine r.trans ?_
  unfold rowSize cutters
  nlinarith

theorem portion_wheel (h : ν ≤ radius n) :
    6*cutters ν ≤ portion n := by
  have p : cutters ν ≤ girth n := by
    unfold girth cutters
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))
  have e : 1 ≤ cutters ν :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  unfold portion
  rw [Nat.mul_comm 6]
  exact Nat.mul_le_mul (p.trans (Nat.le_add_left ..)) (by unfold sheets;omega)

theorem wheel_fit (h : ProjectionLaw u τ) (g : difficulty Shat ≤ W.size ℓ)
    (v : χ.Φ.V.ncard ≤ 6*cutters (radius (W.size ℓ))) :
    FitChild cap χ W τ ℓ := by
  intro n p
  exact enough_mass h.size le_rfl (by omega) (g.trans p)
    (v.trans (portion_wheel (radius_mono p)))

theorem wheel_radius {t b m : ℕ} (h : 5^(2*m+2)*t ≤ ν) (e : b = 2*t*5^(2*m)) :
    b ≤ ν := by
  refine le_trans ?_ h
  rw [e,pow_add]
  nlinarith

end PaintCost
#print axioms PaintCost.wheel_fit
#print axioms PaintCost.wheel_radius

end
end SCG.Hardy
