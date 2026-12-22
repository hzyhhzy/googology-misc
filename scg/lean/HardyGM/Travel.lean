import HardyGM.Funding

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


variable {A₀ : Set (ColouredPainting χ)} {a b d₁ d₂ : O} {i₀ r₀ : ℕ}
  {u : Amplifier} {f₀ : Base P Q} {p : Slip (ColouredPainting χ)}

variable {D₀ : Wallet P χ} {L₀ : Slots P χ.Φ.longSides}
  {ℓ : ℕ}

def radius (n : ℕ) := max n (withTriples n n)
def girth (n : ℕ) := cutters (radius n)

theorem radius_tame : Tame radius := Tame.var.max (withTriples_tame Tame.var Tame.var)

theorem radius_ge (n : ℕ) : n ≤ radius n := le_max_left ..

theorem radius_cap (ha : a₀ ≤ n) (hb : b₀ ≤ n) :
    withTriples a₀ b₀ ≤ radius n :=
  (Nat.mul_le_mul_left 3 (tower.rise commonHeight (Nat.add_le_add ha hb))).trans (le_max_right ..)

theorem radius_le (r : Charges F' Z u τ) (x : ℕ) :
    radius (W.size x) ≤ W.space τ x x := by
  refine max_le (W.space_size τ x x).le ?_
  exact r.room W le_rfl le_rfl

structure CostsOfFive (F G : ℕ → Fare) : Prop where
  outer : ∀ {ν n d}, d ≤ n → n ≤ ν → FitsFee (fourFee n d) (G ν)
  inner : ∀ {ν n}, n ≤ ν → FitsFee (F n) (G ν)

theorem CostsOfFive.all (v : Costs.Uniform F') :
    ∃ G : ℕ → Fare, Costs.Uniform G ∧ CostsOfFive F' G := by
  obtain ⟨u,h⟩ := ceiling_four (fun n d _ _ => Costs.choice (fourFee n d) (F' n))
    (fun a b _ _ => (four_uniform a b).option (v.compose a))
  refine ⟨_,ceiling_uniform u,⟨?_,?_⟩⟩
  · intro v n d a b
    exact (left_choice _ _).trans (h b (a.trans b) le_rfl le_rfl)
  intro v n b
  exact (right_choice _ _).trans (h b le_rfl le_rfl le_rfl)

theorem CostsOfFive.trials [Nonempty α] (v : CostsOfFive F' Z)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ n) (hb : b₀ ≤ n) (hc : c₀ ≤ n)
    (hv : χ.Φ.V.ncard ≤ n) (ht : x.Γ.E.ncard ≤ n) (l : B ≤ n)
    (r : Exits cap rot C M u₀ x n)
    (i : Interior cap rot C hd M u₀ (F' n) x n triples) (w : n ≤ ν) :
    Trials rot C hd M u₀ (Z ν) cap x B triples :=
  r.trials e ha hb hc hv ht l i (v.outer hv w) (v.inner w)

end PaintCost
#print axioms PaintCost.CostsOfFive.trials

end
end SCG.Hardy
