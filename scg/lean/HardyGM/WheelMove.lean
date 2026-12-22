import HardyGM.PageTrim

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

open Pins Wallet
variable {v : List (α ⊕ α)} {fixed : Bool} {R : ℕ}
  {X₀ : I → Rim.Chart cap χ π F₀ B₀}

theorem passive {Ω : QuasiOrder α} (ρ : Pivot Ω) (u : ∀ x, ¬ρ.active x) :
    ρ = upright Ω := by
  have a : ρ.active = fun _ => False := funext fun x => propext (iff_false_intro (u x))
  have b : ρ.act = fun _ x => x := funext fun p => funext fun x => ρ.still p x (u x)
  rcases ρ with ⟨⟨x,y,h,g,t,r⟩,m,w⟩
  change x = _ at a
  change y = _ at b
  subst x y
  rfl

omit [T2Space S] in
theorem Stamp.wheel [Nonempty α]
    (p : Stamp fixed rot D₀ (token :: v) M (snapshot w c i))
    (a : Shown P M w.start c) (l : j ≤ w.top)
    (h : Posted w c Y' (Stamped.rel π.le) M i rate) (e : wheelCodes (2*B₀+3) ≤ c)
    (o : IsOrientableSurface S → IsOrientableSurface ↥F₀ᶜ) :
    Stamp (χ := Rim.scheme χ hX hC Φ₀ hπ B₀ badge) fixed (Pivot.Gate.extend (χ := χ) β rot)
      (D₀.wheel 0 token Y' rate hX hC Φ₀ hπ B₀ badge)
      (v.map Rim.inject) M (snapshot w c (i+2)) := by
  let D' := D₀.wheel 0 token Y' rate hX hC Φ₀ hπ B₀ badge
  have t : Translate (D₀.trimmed token) D' Rim.inject := by
    intro s t L b
    change (permit (convey (D₀.cut 0 token) (Rim.inject (β := β))) (via D₀.cutRate Rim.inject) t L).on s b ↔ _
    rw [permit_convey _ _ Rim.injective]
    exact ⟨fun ⟨x,k,_,e⟩ => ⟨x,k,e⟩,fun ⟨x,k,e⟩ => ⟨x,k,trivial,e⟩⟩
  let r := Pins.spin χ hX hC Φ₀ hπ B₀ badge
  have d := p.trim
  have k : Active (snapshot w c i) w c (i+2) := (Active.now ..).up (by omega)
  have c' := (d.active k).toSponsor
  refine ⟨⟨c'.high,t.priced r c',?_⟩,r.legal d.legal,t.basis r d.base,?_⟩
  · intro j'
    change Posted w c (longDeck α Y' B₀)
      (Stamped.rel (if Φ₀.isLong j'.val then Rim.longOrder α π B₀ else
        QuasiOrder.single (.inl badge)).le) M (i+2) (longCost α rate)
    rw [ite_eq_left (show Φ₀.isLong j'.val from j'.2.2)]
    exact long_deck a l h e
  cases fixed
  · exact t.stays r (Pivot.Gate.extends_in (χ := χ) β rot) d.move
  have b : rot = upright χ.Ω3 ∧ IsOrientableSurface S := d.move
  refine ⟨passive _ ?_,o b.2⟩
  rintro _ ⟨y,_,g⟩
  rw [b.1] at g
  exact g

end PaintCost
#print axioms PaintCost.Stamp.wheel
end
end SCG.Hardy
