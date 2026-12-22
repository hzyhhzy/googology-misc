import HardyGM.InvoiceStep
import HardyGM.Rear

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

/-- A single primitive-recursively bounded fee works for low and high
    calls on all surfaces with parameters bounded by the current n. -/
structure Charges (F Z : ℕ → Fare) (u : Amplifier) (T : StepRate) : Prop where
  step : StepLaw u T
  height : ∀ n, withTriples n n ≤ T n
  low : ∀ {n v b}, v ≤ n → b ≤ n →
    FitsFee (lowFee Rotated.blank v b (n+lines b)) (Z n)
  high : ∀ {n v t b}, v ≤ n → t ≤ n → b ≤ n →
    FitsFee (highFee (F n) v t b) (Z n)
  zero : ∀ n, FitsFee Rotated.blank (Z n)
  finish : ∀ n, FitsFee (Costs.choice (Z n) (Z n)) (ceiling u n)

theorem left_choice (F G : Fare) : FitsFee F (Costs.choice F G) :=
  ⟨le_max_left ..,(le_max_left ..).trans (Nat.le_succ _),fun _ => le_max_left ..,
    fun _ => (le_max_left ..).trans (Nat.le_add_right ..)⟩

theorem right_choice (F G : Fare) : FitsFee G (Costs.choice F G) :=
  ⟨le_max_right ..,(le_max_right ..).trans (Nat.le_succ _),fun _ => le_max_right ..,
    fun _ => (le_max_right ..).trans (Nat.le_add_right ..)⟩

theorem enlarge_ceiling (h : ∀ n, A₁ n ≤ A₂ n) (n : ℕ) :
    FitsFee (ceiling A₁ n) (ceiling A₂ n) :=
  ⟨h _,h _,fun _ => h _,fun _ => h _⟩

theorem charges (f : Costs.Uniform F') (U : Amplifier) :
    ∃ (Z : ℕ → Fare) (u : Amplifier) (T : StepRate),
      Costs.Uniform Z ∧ Charges F' Z u T ∧ ∀ n, U n ≤ u n := by
  let L := fun n v b => lowFee Rotated.blank v b (n+lines b)
  let H := fun n v t b => highFee (F' n) v t b
  have e : ∃ a : Amplifier, ∀ {n p v t b}, p ≤ n → v ≤ n → t ≤ n → b ≤ n →
      FitsFee (Costs.choice (L p v b) (H p v t b)) (ceiling a n) := by
    refine ceiling_four (fun p v t b => Costs.choice (L p v b) (H p v t b)) ?_
    intro a b c d i j k l
    have v := ((Tame.const 4).mul (l.add (Tame.const 1))).add (Tame.const 3)
    exact (low_uniform (Costs.Uniform.fixed _) j l (i.add v)).option
      (high_uniform (f.compose i) j k l)
  obtain ⟨a,y⟩ := e
  let Z := ceiling a
  have g := ceiling_uniform a
  obtain ⟨r,o⟩ := finite_ceiling (fun n : ℕ => n)
    (fun n => Costs.choice (Z n) (Z n)) monotone_id
    (fun p h => (g.option g).compose (Tame.var.of_le h))
  have u := U.tame.max (r.tame.max (withTriples_tame Tame.var Tame.var))
  obtain ⟨v,T,p,q⟩ := exists_step u.upper
  have t' (n) := (u.dominated n).trans (q n)
  refine ⟨Z,v,T,g,⟨p,?_,?_,?_,?_,?_⟩,fun n => (le_max_left ..).trans (t' n)⟩
  · exact fun n => ((le_max_right ..).trans ((le_max_right ..).trans (t' n))).trans (p.le n)
  · exact fun {_ _ _} a b => (left_choice ..).trans (y le_rfl a (Nat.zero_le _) b)
  · exact fun {_ _ _ _} a t b => (right_choice ..).trans (y le_rfl a t b)
  · exact fun n => ⟨Nat.zero_le _,Nat.zero_le _,fun _ => a.pos _,fun _ => a.pos _⟩
  exact fun n => (o n n le_rfl).trans (enlarge_ceiling
    (fun m => (le_max_left ..).trans ((le_max_right ..).trans (t' m))) n)

end PaintCost
#print axioms PaintCost.charges

end
end SCG.Hardy
