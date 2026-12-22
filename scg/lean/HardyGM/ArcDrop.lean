import HardyGM.ArcPieces
import HardyGM.PageRule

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

/-- A genus drop may reset the cuff counter, but only within this
single elementary bound. -/
def weight (g c : ℕ) := (c+3)*4^g

theorem weight_le {u v a b : ℕ} (h : u ≤ a) (e : v ≤ b) : weight u v ≤ weight a b :=
  Nat.mul_le_mul (Nat.add_le_add_right e _) (Nat.pow_le_pow_right (by decide : 0 < 4) h)

def dropCut (_ : IsCappedSurface S Shat) (g c : ℕ) :=
  weight g c < weight (difficulty Shat) (numCuffs S)

theorem weight_cut (h : smaller cap cap') (δ : numCuffs S' ≤ 4*numCuffs S+8) :
    dropCut cap (difficulty Shat') (numCuffs S') := by
  rcases h with h|⟨h,v,_⟩
  · refine lt_of_lt_of_le ?_ (weight_le (a := difficulty Shat) h le_rfl)
    unfold weight
    rw [Nat.pow_succ,mul_comm _ 4,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
  unfold dropCut weight
  rw [h]
  exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right v _) (pow_pos (by decide) _)

variable [T2Space S] [T2Space S']
variable [Nonempty α]

theorem Stamp.narrow_cuts (p : Stamp fixed rot D₀ v M u₀)
    (h : PageSpec fixed N₀ v.length ν (dropCut cap) F)
    (l : 2 ≤ j) (g : difficulty Shat ≤ ν) (r : (χ.Φ.V.ncard+n)*m ≤ ν)
    (cl : IsPaintingClass χ A₀) (safe : Paint.Protected A₀)
    (few : Scarce A₀ N₀ v) :
    NarrowCuts cap rot (D₀.page A₀) M u₀ F n m := by
  intro S' Shat' _ _ _ _ K ψ hf i b Γ d cap' z δ badge flip _
  let χ' := fragScheme χ badge d hf flip
  let A' := imageSet A₀ badge d hf flip
  let D' := D₀.project badge d hf flip
  have a : difficulty Shat' ≤ difficulty Shat :=
    z.elim (fun h => h.le) (fun h => h.1.le)
  have cnt : χ'.Φ.V.ncard ≤ ν := (frame_count (a := badge) b d hf flip).2.1.trans
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_left i _)).trans r)
  have c : dropCut cap (difficulty Shat') (numCuffs S') :=
    weight_cut z δ
  have b' : fixed = true → Together A' := by
    intro y
    subst fixed
    have o : rot = upright χ.Ω3 ∧ IsOrientableSurface S := p.move
    exact piece_together cl χ.isSurface hf badge d (fun x : Fiber A₀ K ψ => x.val)
      Fiber.mem Fiber.data Fiber.anchor flip (fun _ => o.2)
  have h' : Check (D'.page A') (Pivot.flex (χ := χ') rot) M u₀ F :=
    h cap' l rfl (a.trans g) cnt c p.project b'
      (Critical.protect safe (fun x : Fiber A₀ K ψ => x.val) Fiber.mem Fiber.data Fiber.anchor)
      (few.cut (fun x : Fiber A₀ K ψ => x.val) Fiber.mem Fiber.data Fiber.anchor)
  refine ⟨D'.page A',?_,Check.sub (C := D'.page A') (C' := kept (D'.page A'))
    (R := Pivot.flex (χ := χ') rot) h' (fun _ _ _ _ _ v => v.1)⟩
  rintro x e a _ t z L s ⟨⟨k,w,m⟩,_⟩
  exact ⟨Set.mem_range_self (⟨x,k,e,a⟩ : Fiber A₀ K ψ),Wallet.project_allows w e a,sliced m b e a⟩


end PaintCost
#print axioms PaintCost.Stamp.narrow_cuts

end
end SCG.Hardy
