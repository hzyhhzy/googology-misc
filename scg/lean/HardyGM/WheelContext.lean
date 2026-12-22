import HardyGM.Received
import HardyGM.Supplement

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

open GM19.TangleDatum
variable [T2Space S] [T2Space Shat] {F₀ : Set S} {Φ₀ : GM19.Frame ↥F₀ᶜ}
  {N₀ Z₀ V₀ : Set ↥F₀ᶜ} {ε : Set ↥F₀ᶜ → Bool}
  {tag₀ : ↥F₀ᶜ → Option ZData}
  {token : α ⊕ α} {D₁ : TangleDatum cap χ} {ξ : Rim.Arrows D₁ β}
  {R₀ : GM19.Slice F₀ D₁} {hX : IsSurface ↥F₀ᶜ} {hC : ConnectedSpace ↥F₀ᶜ}
  {hπ : π.IsWQO} {badge : α} {B₀ : ℕ}

structure WheelContext (cap : IsCappedSurface S Shat) (D : Wallet P χ)
    (A : Set (ColouredPainting χ)) (W : Load) (τ : StepRate) (u : Amplifier) (ℓ : ℕ)
    (q : α ⊕ α) (M : P.Pt → ℕ) (γ a : O) (w : Lane) (c i : ℕ)
    (Y : Family P (Stamped β)) (rate : Stamped β → ℕ) (π : QuasiOrder β)
    (b n : ℕ) : Prop where
  earlier : ∀ k, Prior k τ γ
  step : StepLaw u τ
  proj : ProjectionLaw u τ
  prior : DueEarlier cap a γ w i
  start : Shown P M w.start c
  width : j+5 ≤ w.top
  mark : Rim.legal χ q
  count : IsPaintingClass χ A
  spent : D.Spent M 2 ℓ q a
  global : π.IsWQO
  arm : Posted w c Y (Stamped.rel π.le) M i rate
  tariff : wheelCodes (2*b+3) ≤ c
  base : 0 < W.floor
  pos : 0 < ℓ
  genus : difficulty Shat ≤ W.size ℓ
  bound : n ≤ 6*cutters (radius (W.size ℓ))

def ReadChart (D : Wallet P χ) (A : Set (ColouredPainting χ)) (W : Load)
    (τ : StepRate) (u : Amplifier) (ℓ : ℕ) (q : α ⊕ α)
    (Y : Family P (Stamped β)) (rate : Stamped β → ℕ)
    (V : Set ↥F₀ᶜ) (s : P.Pt) (x : Rim.Chart cap χ π F₀ B₀) (t z L : ℕ) :=
  Received D A W τ u ℓ t z L s x.D.P ∧ Rim.Covered x.p q ∧
    Rim.Ready (Wallet.permit Y rate t L) s x ∧ x.p.markN ⊆ V ∧ x.p.markZ ⊆ V

theorem WheelContext.compare (h : WheelContext cap D₀ A₀ W τ u ℓ token M γ a w c i Y' rate π B₀ n)
    {t z L x} (r : ReadChart (cap := cap) (π := π) (B₀ := B₀)
      D₀ A₀ W τ u ℓ token Y' rate V₀ s x t z L)
    (q : V₀.Finite) (f : V₀.ncard ≤ n) :
    0 < z ∧ 3 * W.size t ≤ τ (W.size t) ∧ x.p.markN.ncard ≤ n ∧ x.p.markZ.ncard ≤ n := by
  have d := h.step.large (W.size t)
  exact ⟨(u.pos _).trans_le r.1.large,le_trans (by omega) (h.step.le _),
    (ncard_le_ncard r.2.2.2.1 q).trans f,(ncard_le_ncard r.2.2.2.2 q).trans f⟩

theorem accessory_fee {n m l d : ℕ} (k : 0 < n) (x : m ≤ d) (y : l ≤ d) :
    max m l + 8 ≤ compareFee n (d+12) := by
  unfold compareFee
  have := Nat.le_mul_of_pos_left (n+(d+12)+1) k
  omega

end PaintCost
#print axioms PaintCost.WheelContext.compare

end
end SCG.Hardy
