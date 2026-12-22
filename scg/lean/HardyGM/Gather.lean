import HardyGM.ChargeCuts
import GM.PivotGroup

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

omit [T2Space S] [T2Space Shat] in
theorem ReadyPlaces.more (a : ReadyPlaces rot T M u₀ F) (h : FitsFee F G) :
    ReadyPlaces rot T M u₀ G := by
  refine ⟨a.wb,?_⟩
  intro k Q f β π t I X D N w c i Y rate time L z b d m v
  have p := a.paid f π t X D (h.ready b) d m
    ⟨v.paid,v.valid,v.place,v.used,v.pos,fun _ _ e => (h.initial _).trans (v.size _ _ e),
      v.arms,v.clock⟩
  exact Posted.grow p (Nat.add_le_add_left h.steps _) (fun x => Nat.mul_le_mul_right _ (h.gain _))

omit [T2Space S] [T2Space Shat] in
theorem Repair.more (a : Repair rot C hd M u₀ F θ test) (h : FitsFee F G) :
    Repair rot C hd M u₀ G θ test := by
  obtain ⟨T,u,t⟩ := a
  exact ⟨T,u.more h,t⟩

omit [T2Space Shat] in
theorem gather [Finite J] (count : Nat.card J ≤ m)
    (p : J → TangleDatum cap χ → Prop)
    (g : ∀ i, Repair rot C hd M u₀ F θ (p i)) (h : ∀ d, test d → ∃ i, p i d) :
    Repair rot C hd M u₀ (joinFee F m) θ test := by
  choose W e r using g
  refine ⟨joined W,ReadyPlaces.join count e,?_⟩
  intro t z L s d v a
  obtain ⟨i,b⟩ := h d a
  obtain ⟨K,k,u⟩ := r i t z L s d v b
  exact ⟨K,k,i,u⟩

omit [T2Space Shat] in
theorem group (cat : Catalogue χ n m) (q : GM19.Drawing S → Prop)
    (r : GM19.Drawing S → TangleDatum cap χ → Prop)
    (g : ∀ K, IsFeature χ.Φ K → K.V.ncard+K.E.ncard ≤ n → q K →
      Repair rot C hd M u₀ F θ (r K))
    (w : ∀ D, test D → ∃ K, IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ q K ∧
      ∀ H, FeatureEquiv χ.Φ H K → r H D) : Repair rot C hd M u₀ (joinFee F m) θ test := by
  have : Finite cat.choices := cat.finite.to_subtype
  let J := {u : cat.choices // ∃ K, (IsFeature χ.Φ K ∧ K.V.ncard+K.E.ncard ≤ n ∧ q K)
    ∧ FeatureEquiv χ.Φ u.val K}
  have c : Nat.card J ≤ m := (Nat.card_le_card_of_injective
    (Subtype.val : J → cat.choices) Subtype.val_injective).trans
      (by rw [Nat.card_coe_set_eq];exact cat.card)
  refine gather c (fun i => r i.property.choose)
    (fun i => g _ i.property.choose_spec.1.1 i.property.choose_spec.1.2.1
      i.property.choose_spec.1.2.2) ?_
  intro D h
  obtain ⟨K,k,l,p,a⟩ := w _ h
  obtain ⟨H,t,b⟩ := cat.covers K k l
  let i : J := ⟨⟨H,t⟩,K,⟨k,l,p⟩,b⟩
  exact ⟨i,a _ (common i.property.choose_spec.2 b)⟩

end PaintCost
#print axioms PaintCost.group

end
end SCG.Hardy
