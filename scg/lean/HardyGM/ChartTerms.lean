import HardyGM.Modes
import HardyGM.Multichoice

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

variable {X₀ : I → Rim.Chart cap χ π F₀ B₀}

theorem WheelContext.charts [Infinite α]
    (h : WheelContext cap D₀ A₀ W τ u ℓ token M γ a w c i Y' rate π B₀ n)
    (hd : χ.IsDisjoint) (f : V₀.Finite) (size : V₀.ncard ≤ n)
    (price : modesBound n B₀ ≤ c)
    (read : ∀ s x, D.on s x →
      ReadChart D₀ A₀ W τ u ℓ token Y' rate V₀ s (X₀ x) (time x) (z x) (L x)) :
    Posted w c D (Records (fun x y => Rim.cmp hd (X₀ x) (X₀ y)) time) M (i+6+n+1)
      (fun x => compareFee (z x) (L x+12)+8*n+5) := by
  by_cases u₁ : ∃ s x, D.on s x
  case neg => exact Posted.empty (fun s x e => u₁ ⟨s,x,e⟩)
  obtain ⟨s,x,e⟩ := u₁
  let y := X₀ x
  have : Nonempty ↥F₀ᶜ := y.p.connected.toNonempty
  have u' : (cuffs ↥F₀ᶜ).Finite := (cuff_statement _ y.p.isSurface).2.1
  have cf : (cuffs ↥F₀ᶜ).ncard ≤ n := by
    have m := read s x e
    obtain ⟨i,b⟩ := modes_pick _ m.2.2.2.1 m.2.2.2.2
    obtain ⟨Φ',g⟩ := Rim.make_frame b
    have v := (perimeter y.p.isSurface Φ').1
    rw [(g _ b).V_eq] at v
    exact v.trans (h.compare m f size).2.2.1
  have : Finite (Modes V₀ B₀) := modes_finite f u'
  let good := fun (i : Modes V₀ B₀) x => Rim.aligned i.1.val i.2.1.val
    (wind i) (badgeAt i) (X₀ x)
  have l := h.width
  refine Posted.cover h.start (by omega) ((modes_card f u' size cf).trans price)
    (G := fun i => D.subset (good i)) ?_ ?_
  · intro i'
    let family : Family P {x // good i' x} :=
      ⟨fun s x => D.on s x.val,fun u p => D.grow u p⟩
    have a' := h.group (D := family) (time := fun x => time x.val)
      (L := fun x => L x.val) (z := fun x => z x.val) (X₀ := fun x => X₀ x.val)
      hd f size (fun s x => read s x.val)
      (N₀ := i'.1.val) (Z₀ := i'.2.1.val) (ε := wind i') (tag₀ := badgeAt i')
      (fun x => x.2)
    refine a'.represent (fun x y => y.val = x)
      (fun _ _ u => ⟨⟨_,u.2⟩,u.1,rfl,le_rfl⟩) ?_
    rintro _ _ _ _ rfl rfl k
    exact k
  intro s x d
  have r := read s x d
  obtain ⟨k,b⟩ := modes_pick _ r.2.2.2.1 r.2.2.2.2
  exact ⟨k,d,b⟩

end PaintCost
#print axioms PaintCost.WheelContext.charts

end
end SCG.Hardy
