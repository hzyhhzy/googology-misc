import HardyGM.Prior
import GM.PivotPositive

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

theorem orient_step (m : Method rot D₀ A₀ M d triples)
    (g : Eligible rot D₀ A₀ triples)
    (step : ∀ {A : Set (ColouredPainting χ)} {ρ : Pivot χ.Ω3},
      Method ρ D₀ A M d triples → Together A →
      Owed cap ρ D₀ A M W τ L₀ a triples) :
    Owed cap rot D₀ A₀ M W τ L₀ a triples := by
  rcases g with z|⟨e,r⟩
  · exact step m z
  by_cases o : IsOrientableSurface S
  · obtain ⟨o⟩ := o
    let A := {y : ColouredPainting χ | positive o y ∧ ∃ x ∈ A₀, ∃ t, rot.rep t x = y}
    have h : Paint.Protected A := by
      rintro _ ⟨_,x,u,t,rfl⟩
      exact m.safe e x u
    have b : Method (upright χ.Ω3) D₀ A M d triples :=
      ⟨Or.inl ⟨rfl,fun _ => ⟨o⟩⟩,m.turns,fun _ => h⟩
    have q := step b (Or.inr ⟨o,fun _ h => h.1⟩)
    refine invoice_map q (fun x y => ∃ t, rot.rep t x = y) ?_ ?_
    · rintro s t z L x ⟨a,u,f,v,l⟩
      obtain ⟨j,i⟩ := r t L
      obtain ⟨p,y,d⟩ := Pivot.polarize o j u
      refine ⟨_,⟨⟨?_,x,a,p,rfl⟩,y,f,v,l⟩,p,rfl⟩
      exact fun e n k => d e n k (i s _ (y.three _ n
        (Pivot.inner_three (x := rot.rep p x) n k) k))
    rintro x y _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ k
    exact Pivot.both (upright_linear k)
  exact step m (Or.inl o)

end PaintCost
#print axioms PaintCost.orient_step

end
end SCG.Hardy
