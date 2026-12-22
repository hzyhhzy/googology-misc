import HardyGM.WheelFit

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

structure Received (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (W : Load) (τ : StepRate) (u : Amplifier) (ℓ t z L : ℕ)
    (s : P.Pt) (x : ColouredPainting χ) : Prop where
  member : x ∈ A
  labels : (D.labels t L).Allows s x
  size : sizeAt (W.size t) x
  since : ℓ < t
  large : u (W.space τ ℓ t) ≤ z

theorem Received.lift {t L z : ℕ} {s : Q.Pt}
    (h : ((callAt D₀ A₀ W τ u ℓ f₀).part t z L).on s x) :
    Received (D₀.pull f₀) A₀ W τ u ℓ t z L s x := by
  obtain ⟨m,p,k,⟨y,r,_,q,_⟩,g,v⟩ := h
  exact ⟨y, Wallet.raise ((Nat.le_mul_of_pos_left m (u.pos _)).trans k) r,q,g,v⟩

theorem Received.pull {t L z : ℕ} {s : Q.Pt}
    (h : Received D₀ A₀ W τ u ℓ t z L (f₀.atP s) x) :
    Received (D₀.pull f₀) A₀ W τ u ℓ t z L s x :=
  ⟨h.member,h.labels,h.size,h.since,h.large⟩

theorem DueEarlier.active {e : O}
    (g : u₀.rank + Λ ≤ γ) (l : (Upper.internal b).start ≤ u₀.rank)
    (p : Active u₀ w c i) (d : Upper.reserve (difficulty Shat) e ≤ b) :
    DueEarlier cap e γ w i := by
  have h : (firstPart cap e false).start ≤ u₀.rank := (internal_mono d).trans l
  exact ⟨(add_le_add_left h _).trans g,h.trans p.low⟩

end PaintCost
#print axioms PaintCost.Received.lift
#print axioms PaintCost.DueEarlier.active

end
end SCG.Hardy
