import HardyGM.RowPart
import HardyGM.FeaturePrice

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

/-- Representatives can themselves be required to meet the original size bound. -/
theorem Catalogue.bounded (cat : Catalogue χ n m) :
    ∃ I : Type, Finite I ∧ Nat.card I ≤ m ∧ ∃ κ : I → GM19.Drawing S,
      (∀ i, IsFeature χ.Φ (κ i) ∧ (κ i).V.ncard + (κ i).E.ncard ≤ n) ∧
      (∀ K, IsFeature χ.Φ K → K.V.ncard + K.E.ncard ≤ n →
        ∃ i, FeatureEquiv χ.Φ (κ i) K) := by
  have : Finite cat.choices := cat.finite.to_subtype
  let good (i : cat.choices) (K : GM19.Drawing S) :=
    (IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n) ∧ FeatureEquiv χ.Φ i.val K
  let I := {x : cat.choices // ∃ K, good x K}
  choose κ h using fun i : I => i.2
  refine ⟨I,inferInstance,(Nat.card_le_card_of_injective
    (Subtype.val : I → cat.choices) Subtype.val_injective).trans ?_,κ,
    fun i => (h i).1,?_⟩
  · rw [Nat.card_coe_set_eq]
    exact cat.card
  intro K hK l
  obtain ⟨J,u,f⟩ := cat.covers K hK l
  let i : I := ⟨⟨J,u⟩,K,⟨hK,l⟩,f⟩
  exact ⟨i,common (h i).2 f⟩

theorem RimRate.ready [Infinite α] (g : RimRate cap D₀ A₀ W τ u ℓ token M γ a u₀ n)
    (hd : χ.IsDisjoint)
    (hk : (i = 2 ∧ Rim.label token ∈ χ.Ω2.E) ∨ (i = 3 ∧ Rim.label token ∈ χ.Ω3.E))
    (hF : IsFeature χ.Φ K) (v : K.V.ncard + K.E.ncard ≤ n)
    (all : ∀ s x, C.all.on s x → x ∈ A₀)
    (put : ∀ t z L s x, (C.part t z L).on s x → Received D₀ A₀ W τ u ℓ t z L s x) :
    ReadyPlaces rot (rowRoster cap hd C token K B₀) M u₀ (rowFee n B₀) := by
  refine ⟨IsWellBehavedPlaces.mono
    (rowPlaces_wellBehaved hd g.count (static₂ χ cap) hk K B₀) ?_,
    g.rows hd hF v put⟩
  rintro x ⟨s,D,m,r,h⟩
  exact ⟨D,all s _ m,r,h⟩

end PaintCost
#print axioms PaintCost.RimRate.ready
end
end SCG.Hardy
