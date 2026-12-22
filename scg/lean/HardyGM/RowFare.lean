import HardyGM.ChartTerms
import HardyGM.Regions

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

def rowFee (n b : ℕ) : Fare where
  margin := 5
  steps := 6+n+1+1
  initial := Amplifier.const (wheelCodes (2*b+3) + modesBound n b + 2^(12*n+1) + 1)
    (Nat.succ_pos _)
  gain := ⟨⟨fun z => z*(z+13+1)+19+(8*n+10),
    fun _ _ v => Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul v
      (Nat.add_le_add_right (Nat.add_le_add_right v _) _)) _) _,fun _ => by omega⟩,
    ((Tame.var.mul ((Tame.var.add (Tame.const 13)).add (Tame.const 1))).add
      (Tame.const 19)).add (Tame.const _)⟩

theorem row_uniform {N B : ℕ → ℕ} (p : Tame N) (q : Tame B) :
    Costs.Uniform (fun m => rowFee (N m) (B m)) := by
  let d := Tame.const 2
  let e := Tame.const 1
  let i := wheelCodes_tame.comp ((d.mul q).add (Tame.const 3))
  refine ⟨Tame.const 5,(((Tame.const 6).add p).add e).add e,
    TameOn.constant (((i.add (modes_tame p q)).add
      (d.pow (((Tame.const 12).mul p).add e))).add e) (fun _ _ => le_rfl),?_⟩
  refine ⟨_,((Tame.var.mul ((Tame.var.add (Tame.const 13)).add e)).add
    (Tame.const 19)).add (((Tame.const 8).mul p.upper.tame).add (Tame.const 10)),?_⟩
  exact fun x y z f g => Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul g
      (Nat.add_le_add_right (Nat.add_le_add_right g _) _)) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((p.dominated x).trans (p.upper.mono f))) _)

theorem row_gain {z L : ℕ} (q : 0 < L) :
    compareFee z (L+12)+8*n+5+5 ≤ (rowFee n B₀).gain z * L := by
  change _ ≤ (z*(z+13+1)+19+(8*n+10))*L
  rw [Nat.add_mul]
  have a := compareFee_le (n := z) q (show L+12 ≤ 13*L by omega)
  have := Nat.le_mul_of_pos_right (8*n+10) q
  omega

theorem row_count (hS : IsSurface S) [ConnectedSpace S] {Φ : GM19.Frame S}
    (h : IsFeature Φ K) (f : K.R.Finite)
    (v : Φ.V.ncard ≤ n) (k : K.V.ncard + K.E.ncard ≤ n) :
    Nat.card ↥(sUnion '' 𝒫 K.R) ≤ 2^(12*n+1) := by
  rw [Nat.card_coe_set_eq]
  refine (ncard_image_le f.finite_subsets).trans ?_
  change (𝒫 K.R).ncard ≤ _
  rw [ncard_powerset _ f]
  have m := (perimeter hS Φ).1
  have r := feature_regions hS h
  unfold copyCap at r
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

end PaintCost
#print axioms PaintCost.row_count
#print axioms PaintCost.row_uniform
end
end SCG.Hardy
