import HardyGM.CreditBase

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

def reserveAt (W : Load) (u : Amplifier) (τ : StepRate) (ℓ j : ℕ) (b : O) : Credit :=
  ⟨fee (Upper.internal b).start j,headroom W τ u ℓ⟩

theorem fee_gap {b c : O} (l : b < c) (h : c ≤ Λ) :
    fee (Upper.internal b).start j + Λ < (Upper.internal c).start := by
  unfold fee
  rw [add_assoc,(Ω_principal ⊤).add_eq_right_of_le (below_limit _) le_rfl]
  exact gap_to_limit l h

theorem reserve_gap (v : a < Λ) (l : b < reference triples (difficulty Shat) a) :
    (reserveAt W u τ ℓ j b).rank + Λ ≤ phase cap χ L₀ a triples :=
  (fee_gap l (ref_finite triples _ v).le).le.trans le_self_add

theorem funded_le (ℓ j : ℕ) : fee Λ j ≤ (reserveAt W u τ ℓ j b).rank :=
  add_le_add_left (Upper.internal b).large _

theorem room_le (r : StepLaw u τ) (v : Scene cap χ W j d triples) (ℓ : ℕ) :
    mass j d (difficulty Shat) χ.Φ.V.ncard ≤ headroom W τ u ℓ :=
  ((v.ready.trans (W.grow (Nat.zero_le ℓ))).trans (W.space_size τ ℓ ℓ).le).trans (r.id_le _)

theorem reserve_ready (r : StepLaw u τ) (v : Scene cap χ W j d triples) (ℓ : ℕ)
    (h : Shown P M b (2*difficulty Shat+3)) (t : b < Λ) :
    Shown P M (reserveAt W u τ ℓ j b).rank (headroom W τ u ℓ) := by
  have w := room_le r v ℓ
  unfold mass at w
  exact (h.internal t).fee.raise (by omega)

theorem carry_le (r : StepLaw u τ) (v : Scene cap χ W j d triples) (ℓ : ℕ) (h : 0 < n) :
    d+n ≤ headroom W τ u ℓ*n := by
  have w := room_le r v ℓ
  unfold mass at w
  refine le_trans ?_ (Nat.mul_le_mul_right n (show d+1 ≤ headroom W τ u ℓ by omega))
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h) _

theorem payment (D : Wallet P χ) (M : P.Pt → ℕ) (h : Funding D M d)
    [T2Space S] (hd : χ.IsDisjoint) (r : StepLaw u τ) (v : Scene cap χ W j d triples)
    (f : Base P Q) (l : ∀ s, M (f.atP s) ≤ N s) :
    Supply ((visit (D.rosterFor A₀ W) W τ u ℓ).pull f) N (reserveAt W u τ ℓ j b) := by
  have w := room_le r v ℓ
  unfold mass at w
  refine (Wallet.branch_supply hd h (funded_le ℓ j) ?_ ?_).pull f l
  · change d+j+χ.Φ.V.ncard+15 ≤ headroom W τ u ℓ
    omega
  intro t
  exact le_trans (by omega) (r.large _)

end PaintCost
#print axioms PaintCost.fee_gap
#print axioms PaintCost.payment

end
end SCG.Hardy
