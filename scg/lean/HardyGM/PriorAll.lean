import HardyGM.Polar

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

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {d' : ℕ}

def LocalGoal (j : ℕ) (τ : StepRate) (u : Amplifier) (F : ℕ → Fare) :=
  ∀ {P : Upper.Frame j} {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
      [T2Space S] [T2Space Shat] [Infinite α]
      {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}
      {rot : Pivot χ.Ω3} {D : Wallet P χ} {A : Set (ColouredPainting χ)}
      {M : P.Pt → ℕ} {L : Slots P χ.Φ.longSides} {W : Load} {d : ℕ} {a : O} {t : Bool}
      (hd : χ.IsDisjoint),
    IsPaintingClass χ A → Scene cap χ W j d t → Balances D M d a L →
      Method rot D A M d t → (∀ k, Prior k τ (phase cap χ L a t)) →
      OpeningAt cap rot D A W τ u M (phase cap χ L a t) t ∧
      Passing cap rot D A W τ u M d (phase cap χ L a t) ∧
      Recover cap rot D A hd W τ u M d (phase cap χ L a t) a t F

theorem prior_all (r : Charges Z U₁ u τ) (z : CostsOfFive F' Z)
    (e : ∀ k, LocalGoal k τ u F') (γ : O) : Prior j τ γ := by
  induction γ using WellFoundedLT.induction generalizing j with
  | ind γ ih =>
    intro P S Shat α _ _ _ cap χ rot D A M L W d a t b v h m g
    have : T2Space S := χ.isSurface.2.1
    have : T2Space Shat := cap.isSurface.2.1
    refine orient_step m g ?_
    intro B ρ i l
    refine mark_step v h i l ?_
    intro β _ χ' ρ' D' B' L' x v' h' m' hd cl
    refine compact_step r z v' h' cl hd m'.turns m'.safe ?_
    intro V q p
    have y := (phase_lt cap χ' V a t).trans_le
      ((due_mono (a := a) (triples := t) p).trans (x.trans_le b))
    exact e j hd cl v' q m' (fun _ => ih _ y)

end PaintCost
#print axioms PaintCost.prior_all

end
end SCG.Hardy
