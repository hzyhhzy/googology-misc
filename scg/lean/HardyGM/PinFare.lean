import HardyGM.PageSettled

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

variable {v : List (α ⊕ α)} {v' : List (β ⊕ β)} {q' : α ⊕ α}
  {v₀ : Credit} {fixed : Bool} {rot' : Pivot χ'.Ω3}

open Pins
variable {N₀ : ℕ} {G₀ : ℕ → ℕ → Prop}

def pinRow (F : Fare) (n b : ℕ) : Fare where
  margin := F.margin
  steps := 2+F.steps+n+1+1
  initial := higher F.initial (rowFee n b).initial
  gain := ⟨⟨fun z => F.gain (3*z)*13+(8*n+10),
    fun _ _ v => Nat.add_le_add_right
      (Nat.mul_le_mul_right 13 (F.gain.mono (Nat.mul_le_mul_left 3 v))) _,fun _ => by omega⟩,
    ((F.gain.tame.comp ((Tame.const 3).mul Tame.var)).mul (Tame.const 13)).add (Tame.const _)⟩

theorem pinRow_uniform {U V : ℕ → ℕ} (p : Costs.Uniform F') (q : Tame U) (r : Tame V) :
    Costs.Uniform (fun x => pinRow (F' x) (U x) (V x)) := by
  let e := Tame.const 1
  refine ⟨p.margin,((((Tame.const 2).add p.steps).add q).add e).add e,
    p.initial.hi (row_uniform q r).initial,?_⟩
  obtain ⟨f,a,h⟩ := p.gain
  refine ⟨_,((a.comp ((Tame.const 3).mul Tame.var)).mul (Tame.const 13)).add
    (((Tame.const 8).mul q.upper.tame).add (Tame.const 10)),?_⟩
  intro x y z i j
  exact Nat.add_le_add (Nat.mul_le_mul_right _
    (h _ _ _ (i.trans (by omega)) (Nat.mul_le_mul_left _ j)))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((q.dominated _).trans (q.upper.mono i))) _)

theorem pin_gain {x y : ℕ} (l : 0 < y) :
    F.gain (3*x)*(y+12)+8*n+5+5 ≤ (pinRow F n d).gain x * y := by
  change _ ≤ (F.gain (3*x)*13+(8*n+10))*y
  rw [Nat.add_mul,Nat.mul_assoc]
  have := Nat.mul_le_mul_left (F.gain (3*x)) (show y+12 ≤ 13*y by omega)
  have := Nat.le_mul_of_pos_right (8*n+10) l
  omega

end PaintCost
#print axioms PaintCost.pinRow_uniform
end
end SCG.Hardy
