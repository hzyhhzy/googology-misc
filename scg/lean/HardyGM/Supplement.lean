import HardyGM.WheelFit
import HardyGM.Conjunction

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

variable {K₀ R₁ : I → I → Prop} {f₁ : I → ℕ}

theorem supplement [Finite J] (v : Shown P M w.start c) (l : j ≤ w.top)
    (h : Posted w c Y' (Stamped.rel π.le) M i rate)
    (p : Posted w c D (Records K₀ time) M n f₁)
    (m : i+1 ≤ n) (y : I → J → β × β)
    (used : ∀ s x, D.on s x → ∀ j,
      Y'.on s (time x,(y x j).1) ∧ Y'.on s (time x,(y x j).2) ∧
      max (rate (time x,(y x j).1)) (rate (time x,(y x j).2)) + 8 ≤ f₁ x)
    (size : Nat.card J ≤ d)
    (back : ∀ a b, K₀ a b → each (fun _ : J => both π.le π.le) (y a) (y b) → R₁ a b) :
    Posted w c D (Records R₁ time) M (n+d) (fun x => f₁ x+8*d) := by
  let S := fun (j : J) (a b : I) => both π.le π.le (y a j) (y b j)
  have k : ∀ j, Posted w c D (Records (S j) time) M n f₁ := by
    intro j
    have r := (Posted.product v l h h).up m
    refine r.rename (fun x => ((time x,(y x j).1),time x,(y x j).2))
      (fun s x q => ⟨(used s x q j).1,(used s x q j).2.1⟩)
      (fun s x q => (used s x q j).2.2) ?_
    intro s a b _ _ z
    rcases Nat.lt_or_ge (time a) (time b) with u|u
    · exact Or.inl ⟨Stamped.value z.1 u,Stamped.value z.2 u⟩
    exact Or.inr u
  have t := Posted.meet_all v l p k size
    (R := Records R₁ time) (fun a b q r => Or.imp (fun h => back _ _ h r) id q)
  exact t.rename id (fun _ _ e => e) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => h.elim id Or.inr)

end PaintCost
#print axioms PaintCost.supplement

end
end SCG.Hardy
