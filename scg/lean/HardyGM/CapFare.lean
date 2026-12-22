import HardyGM.CapAxis
import HardyGM.MarginFee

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

variable {v : List (α ⊕ α)} {v' : List (β ⊕ β)} {q' : α ⊕ α}
  {v₀ : Credit} {fixed : Bool} {rot' : Pivot χ'.Ω3}

open Pins
variable {N₀ : ℕ} {G₀ : ℕ → ℕ → Prop}

open Rotated
variable {F₁ F₂ : Fare}

open Within
variable {σ : StepRate} {f₁ f₂ u₁ : ℕ → ℕ}

variable {μ ϵ : ℕ}

def trim (F : Fare) (n : ℕ) := {F with margin := min F.margin n}

theorem trim_le (F : Fare) (n : ℕ) : (trim F n).margin ≤ n := min_le_right ..

theorem trim_fits (a : FitsFee F G) (b : F.margin ≤ n) :
    FitsFee F (trim G n) := ⟨le_min a.margin b,a.steps,a.initial,a.gain⟩

theorem trim_uniform (a : Costs.Uniform F') (u : ℕ → ℕ) :
    Costs.Uniform (fun m => trim (F' m) (u m)) :=
  ⟨a.margin.of_le (fun _ => min_le_left ..),a.steps,a.initial,a.gain⟩

theorem trim_sparse (p q N ν m : ℕ) :
    FitsFee (sparseFee (trim F p) (trim G q) N ν m) (sparseFee F G N ν m) := by
  let k := branches m
  let d := tower featureHeight k
  have a : ∀ i, Within (joinFee (pinRow (trim G q) k (2*4*5^(2*N))) d)
      (joinFee (pinRow G k (2*4*5^(2*N))) d) i :=
    fun _ => ⟨min_le_left ..,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have b : ∀ i, Within (repairGroup (trim F p) k (sheets ν k) d)
      (repairGroup F k (sheets ν k) d) i :=
    fun _ => ⟨max_le_max (min_le_left ..) le_rfl,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have u : ∀ i, Within (lowFee (trim F p) ν (threshold m) k)
      (lowFee F ν (threshold m) k) i :=
    fun _ => ⟨min_le_left ..,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have v : ∀ i, Within (sparseFee (trim F p) (trim G q) N ν m) (sparseFee F G N ν m) i :=
    fun i => (((((b _).sum (a _)).booklet 3).high (barrier N+1) m)).sum (u i)
  exact ⟨(v 0).margin,(v 0).steps,fun n => (v n).initial _ le_rfl,fun n => (v n).gain _ le_rfl⟩

def unitCost (f g : ℕ → ℕ) (μ : ℕ) := f (reach μ) + g (span μ) + 6*barrier μ + 20
def faceCost (f g : ℕ → ℕ) (μ : ℕ) := unitCost f g μ * (span μ + 1)

theorem charged (b : Bound F' Z τ) (k : N₀ ≤ μ)
    (hN : N₀ ≤ m) (hν : ν ≤ m) (l : m ≤ d) :
    FitsFee (sparseFee (trim (pool τ d) (unitCost f₁ f₂ μ*ϵ))
      (trim (F' (child m)) (f₁ (reach μ))) N₀ ν m)
      (trim (pool τ (d+1)) (unitCost f₁ f₂ μ*(ϵ+1))) := by
  refine trim_fits ((trim_sparse ..).trans (b.step hN hν l)) ((sparse_margin ..).trans ?_)
  have a := trim_le (pool τ d) (unitCost f₁ f₂ μ*ϵ)
  have r := trim_le (F' (child m)) (f₁ (reach μ))
  have t := barrier_mono k
  rw [Nat.mul_succ]
  unfold unitCost at *
  omega

theorem turned (b : Bound F' Z τ) (l : m ≤ d) :
    FitsFee (guestFee (trim (Z m) (f₂ (span μ))))
      (trim (pool τ (d+1)) (unitCost f₁ f₂ μ*(ϵ+1))) := by
  have y : FitsFee (guestFee (trim (Z m) (f₂ (span μ)))) (guestFee (Z m)) :=
    ⟨min_le_left ..,le_rfl,fun _ => le_rfl,fun _ => le_rfl⟩
  refine trim_fits (y.trans (b.fix l)) ((trim_le ..).trans ?_)
  rw [Nat.mul_succ]
  unfold unitCost
  omega

end PaintCost
#print axioms PaintCost.charged

end
end SCG.Hardy
