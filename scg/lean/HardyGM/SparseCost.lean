import HardyGM.PageSettled
import HardyGM.PinRate
import HardyGM.RowGeneric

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

theorem barrier_mono : Monotone barrier :=
  fun _ _ e => Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide : 0 < 5)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 e) 2))

def threshold (m : ℕ) := max (radius m) (barrier m)
def branches (m : ℕ) := 6*cutters (threshold m)
def child (m : ℕ) := max (branches m) ((m+branches m)*sheets m (branches m))

theorem threshold_tame : Tame threshold := radius_tame.max barrier_tame
theorem branches_tame : Tame branches :=
  (Tame.const 6).mul (cutters_tame.comp threshold_tame)
theorem child_tame : Tame child :=
  branches_tame.max ((Tame.var.add branches_tame).mul (sheets_tame Tame.var branches_tame))

theorem threshold_ge (m : ℕ) : m ≤ threshold m := (radius_ge _).trans (le_max_left ..)
theorem threshold_barrier (h : N₀ ≤ m) : barrier N₀ ≤ threshold m :=
  (barrier_mono h).trans (le_max_right ..)
theorem branches_le (m : ℕ) : branches m ≤ child m := le_max_left ..
theorem branches_cap (m : ℕ) : 8*(threshold m + 1) ≤ branches m :=
  (cutters_cap _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6))
theorem branches_ge (m : ℕ) : m ≤ branches m := by
  have := threshold_ge m
  have := branches_cap m
  omega

def sparseFee (F G : Fare) (N v m : ℕ) :=
  let k := branches m
  let d := tower featureHeight k
  Costs.choice (pinHigh (repairGroup F k (sheets v k) d)
    (joinFee (pinRow G k (2*4*5^(2*N))) d) N m) (lowFee F v (threshold m) k)

theorem sparse_uniform {U V W : ℕ → ℕ} (a : Costs.Uniform F') (b : Costs.Uniform Z)
    (u : Tame U) (v : Tame V) (w : Tame W) :
    Costs.Uniform (fun x => sparseFee (F' x) (Z x) (U x) (V x) (W x)) := by
  have k := branches_tame.comp w
  have d := (tower_tame featureHeight).comp k
  have y := sheets_tame v k
  have p := parcel_uniform a k y
  have s := join_uniform (join_uniform p (y.mul k.exp)) d
  have q := (Tame.const (2*4)).mul ((Tame.const 5).pow ((Tame.const 2).mul u))
  exact (pinHigh_uniform s (join_uniform (pinRow_uniform b k q) d) u w).option
    (low_uniform a v (threshold_tame.comp w) k)

end PaintCost
#print axioms PaintCost.sparse_uniform

end
end SCG.Hardy
