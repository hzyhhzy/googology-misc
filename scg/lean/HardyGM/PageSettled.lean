import HardyGM.PeakPage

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

open GM19.TangleDatum

def barrier (N : ℕ) := 5^(2*N+2)*4

theorem barrier_tame : Tame barrier :=
  ((Tame.const 5).pow (((Tame.const 2).mul Tame.var).add (Tame.const 2))).mul (Tame.const 4)

def pinHigh (F G : Fare) (N m : ℕ) :=
  heightFee (joinFee (Costs.choice F G) 3) (barrier N + 1) m

theorem pinHigh_uniform {U V : ℕ → ℕ} (p : Costs.Uniform F') (q : Costs.Uniform Z)
    (r : Tame U) (s : Tame V) :
    Costs.Uniform (fun x => pinHigh (F' x) (Z x) (U x) (V x)) :=
  height_uniform (join_uniform (p.option q) (Tame.const 3))
    ((barrier_tame.comp r).add (Tame.const 1)) s
-- Adapted from GraphMinor/GM19/Section15b.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

theorem Sponsor.pin_high [T2Space S] [T2Space Shat] (w₀ : Sponsor D₀ M u₀)
    (hd : χ.IsDisjoint) (v₀ : χ.Φ.V.ncard ≤ m)
    (num : Scarce A₀ N₀ (q' :: v))
    (r : Repair rot (kept (D₀.page A₀)) hd M u₀ F (barrier N₀ + 1)
      (repFlaw (cap := cap) (barrier N₀ + 1)))
    (d : Repair rot (kept (D₀.page A₀)) hd M u₀ F (barrier N₀ - 1 + 1 + 1)
      (distanceFlaw (cap := cap) (barrier N₀ - 1)))
    (y : Repair rot (D₀.page A₀) hd M u₀ G (4*4*5^(2*N₀)+3)
      (internalFlaw (cap := cap) N₀ 4 (Pins.size q') (Rim.label q')))
    (u : barrier N₀ ≤ n) (firm : ∀ x, Wide cap n x → rot.Firm x) :
    Check ((D₀.page A₀).filter (Wide cap n)) rot.flex M u₀ (pinHigh F G N₀ m) := by
  obtain ⟨A₁,g₁,j₁⟩ := r
  obtain ⟨A₂,g₂,j₂⟩ := d
  obtain ⟨A₃,g₃,j₃⟩ := y
  let R := Unit ⊕ Unit ⊕ Unit
  let U : R → Roster P (Place χ) :=
    Sum.elim (fun _ => A₁) (Sum.elim (fun _ => A₂) (fun _ => A₃))
  have b : ∀ x, ReadyPlaces rot (U x) M u₀ (Costs.choice F G) := by
    rintro (_|_|_)
    · exact g₁.more (left_choice ..)
    · exact g₂.more (left_choice ..)
    exact g₃.more (right_choice ..)
  let B := barrier N₀
  have pos : 1 ≤ 5^(2*N₀) := Nat.one_le_pow _ _ (by decide)
  have bb : B = 100 * 5^(2*N₀) := by unfold B barrier;rw [pow_add];ring
  intro k Q f
  refine w₀.high_page (T := PaintCost.joined U) hd (Nat.succ_pos B)
    (ReadyPlaces.join (by simp [R] : Nat.card R ≤ 3) b) v₀ ?_ firm f
  rintro a z L s x p ⟨r₀,i,c⟩
  let t := (nonempty_tieBreaker r₀).some
  refine ⟨r₀,t,?_⟩
  intro o 𝒯 a' b'
  let D : TangleDatum cap χ := ⟨x,r₀,t,o,𝒯,a'⟩
  have r1 : (B : ℕ∞) < Painting.rep D.rad := lt_of_le_of_lt (Nat.cast_le.mpr u) i
  have r2 : (B : ℕ∞) < Painting.dist D.rad := lt_of_le_of_lt (Nat.cast_le.mpr u) c
  have bo : B + 1 ≤ D.ord := b'
  by_cases h : D.rep < B+1
  · obtain ⟨K,u,m⟩ := j₁ a z L s D ⟨p,p.2.2⟩
      ⟨(Order.add_one_le_of_lt r1).trans' (by norm_cast),bo,h,two_mul_le_of_lt r2 (by omega)⟩
    exact ⟨K,⟨Sum.inl (),m⟩,u⟩
  by_cases h2 : D.IsFlawedInDistance B
  · have k : distanceFlaw (B-1) D := by
      unfold Paint.distanceFlaw
      rwa [show B-1+1 = B by omega]
    obtain ⟨K,u,m⟩ := j₂ a z L s D ⟨p,p.2.2⟩ k
    exact ⟨K,⟨Sum.inr (Sum.inl ()),m⟩,u.mono (by change B-1+1+1 ≤ B+1;omega) bo⟩
  have rare : Few N₀ q' D.P := num x p.1 _ (List.mem_cons_self ..)
  have hg : B < D.rep := by omega
  obtain ⟨K,u,m⟩ := j₃ a z L s D p ⟨hg,two_mul_lt_of_lt r2
    (by change B+2 < 2*B+2;omega),h2,rare.noMatch 4⟩
  exact ⟨K,⟨Sum.inr (Sum.inr ()),m⟩,u.mono (by omega) bo⟩

end PaintCost
#print axioms PaintCost.Sponsor.pin_high
end
end SCG.Hardy
