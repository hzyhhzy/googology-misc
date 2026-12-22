import HardyGM.FullPage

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

open Rotated
variable {F₁ F₂ : Fare}

open Within
variable {σ : StepRate} {f₁ f₂ u₁ : ℕ → ℕ}


/-- Only the two descendant margins and the true tangle order are
charged to the initial layer. All other costs concern finite sizes. -/
theorem sparse_margin (F G : Fare) (N v m : ℕ) :
    (sparseFee F G N v m).margin ≤ F.margin + G.margin + 6*barrier N + 20 := by
  have y : ∀ A : Fare, (heightFee A (barrier N+1) m).margin =
      3*(barrier N+1)+5+max A.margin (3*(barrier N+1)+6) :=
    fun A => tangle_margin _ _
  let k := branches m
  let d := tower featureHeight k
  let V := joinFee (choice (repairGroup F k (sheets v k) d)
    (joinFee (pinRow G k (2*4*5^(2*N))) d)) 3
  have z : V.margin = max (max F.margin 1) G.margin := rfl
  change max (heightFee V (barrier N+1) m).margin F.margin ≤ _
  rw [y,z]
  omega

def shaded (τ : StepRate) (u : ℕ → ℕ) (d : ℕ) :=
  {pool τ d with margin := min (pool τ d).margin (u d*d)}

theorem shaded_uniform (τ : StepRate) (u : ℕ → ℕ) : Costs.Uniform (shaded τ u) :=
  let a := pool_uniform τ
  ⟨a.margin.of_le (fun _ => min_le_left ..),a.steps,a.initial,a.gain⟩

theorem shaded_margin (τ : StepRate) (u : ℕ → ℕ) (d : ℕ) :
    (shaded τ u d).margin ≤ u d*d := min_le_right ..

theorem shaded_fits (r : FitsFee F (pool τ d)) (e : F.margin ≤ u₁ d*d) :
    FitsFee F (shaded τ u₁ d) :=
  ⟨le_min r.margin e,r.steps,r.initial,r.gain⟩

theorem shaded_step (b : Bound F' Z τ) (u : Monotone u₁)
    (h : ∀ m d, m ≤ d → (F' (child m)).margin + (Z m).margin + 6*barrier m + 20 ≤ u₁ d)
    (hN : N₀ ≤ m) (hν : ν ≤ m) (l : m ≤ d) :
    FitsFee (sparseFee (shaded τ u₁ d) (F' (child m)) N₀ ν m) (shaded τ u₁ (d+1)) := by
  refine shaded_fits (FitsFee.trans ?_ (b.step hN hν l)) ?_
  · have w : ∀ i, Within (shaded τ u₁ d) (pool τ d) i :=
      fun _ => ⟨min_le_left ..,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    have x := fun n => (w (query (max n m))).sparse hν (le_max_right ..) (F' (child m)) N₀
    exact ⟨(x 0).margin,(x 0).steps,fun n => (x n).initial n (le_max_left ..),
      fun n => (x n).gain n (le_max_left ..)⟩
  have a : (shaded τ u₁ d).margin ≤ u₁ (d+1)*d := (shaded_margin τ u₁ d).trans (Nat.mul_le_mul_right d (u (Nat.le_succ d)))
  have r := h m (d+1) (l.trans (Nat.le_succ d))
  have t := barrier_mono hN
  refine (sparse_margin ..).trans ?_
  rw [Nat.mul_succ]
  omega

theorem shaded_fix (b : Bound F' Z τ)
    (h : ∀ m d, m ≤ d → (F' (child m)).margin + (Z m).margin + 6*barrier m + 20 ≤ u₁ d)
    (l : m ≤ d) : FitsFee (guestFee (Z m)) (shaded τ u₁ (d+1)) := by
  refine shaded_fits (b.fix l) ?_
  have r := h m (d+1) (l.trans (Nat.le_succ d))
  change (Z m).margin ≤ _
  rw [Nat.mul_succ]
  omega

end PaintCost
#print axioms PaintCost.shaded_step

end
end SCG.Hardy
