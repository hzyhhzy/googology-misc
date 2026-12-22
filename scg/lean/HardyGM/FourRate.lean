import HardyGM.DistRepair
import HardyGM.SideRepair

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
variable [T2Space S] [T2Space Shat] {m : ℕ}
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

variable {W₀ W₁ : Type} [TopologicalSpace W₀] [T2Space W₀] [TopologicalSpace W₁]
  {ψ : W₀ → S} {U'' : Roster P (Place χ)}

variable {l : List S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {d₀ : FrameData χ.Φ Γ K ψ} {q₀ : ColouredPainting χ → Prop}

variable {Kc : GM19.Drawing S}
open GMT.Paint.Pivot

variable {side : Set S} {ω' : List α} {c' : Set W₀}
  {lab : Set W₀ → Option α}

def cutters (ν : ℕ) := 8*((ν+1)*(ν+1))

theorem cutters_tame : Tame cutters :=
  let a := Tame.var.add (Tame.const 1)
  (Tame.const 8).mul (a.mul a)

theorem cutters_cap (ν : ℕ) : 8*(ν+1) ≤ cutters ν :=
  Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def fourFee (ν v : ℕ) :=
  let k := cutters ν
  let m := sheets v k
  let d := tower featureHeight k
  Costs.choice (repairGroup Rotated.blank k m d) (sideFee Rotated.blank k m d)

theorem four_uniform {V N : ℕ → ℕ} (a : Tame N) (b : Tame V) :
    Costs.Uniform (fun p => fourFee (N p) (V p)) := by
  have k := cutters_tame.comp a
  have m := sheets_tame b k
  have d := (tower_tame featureHeight).comp k
  have p := parcel_uniform (Costs.Uniform.fixed Rotated.blank) k m
  have s := join_uniform p ((k.add (Tame.const 1)).pow ((k.add k).mul m))
  have t := m.mul k.exp
  exact (join_uniform (join_uniform p t) d).option (join_uniform (join_uniform s t) d)

theorem price_five (v : Costs.Uniform F') :
    ∃ G : ℕ → Fare, Costs.Uniform G ∧
      (∀ {ν d}, d ≤ ν → FitsFee (fourFee ν d) (G ν)) ∧ (∀ ν, FitsFee (F' ν) (G ν)) := by
  have u := ceiling_four (fun n d _ _ => Costs.choice (fourFee n d) (F' n))
      (fun a b _ _ => (four_uniform a b).option (v.compose a))
  obtain ⟨u,h⟩ := u
  refine ⟨_,ceiling_uniform u,?_,?_⟩
  · intro n d a
    exact (left_choice _ _).trans (h le_rfl a le_rfl le_rfl)
  intro n
  exact (right_choice _ _).trans (h (n := n) le_rfl le_rfl le_rfl le_rfl)

end PaintCost
#print axioms PaintCost.price_five

end
end SCG.Hardy
