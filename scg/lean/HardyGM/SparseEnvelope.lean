import HardyGM.FiniteFee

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

namespace Within

variable {Y₀ : ℕ → Fare}

def allowance (τ : StepRate) (d : ℕ) : Amplifier where
  val n := τ.allot (d+1) n
  pos n := (Nat.zero_le n).trans_lt ((τ.up n).trans_le ((τ.mono (τ.above 0 n)).trans
    (τ.one_more (Nat.succ_pos _) (τ.up n).le)))
  mono _ _ h := τ.increase le_rfl h
  tame := τ.allotted (Tame.const (d+1)) Tame.var

def pool (τ : StepRate) (d : ℕ) := ceiling (allowance τ d) d

theorem pool_uniform (τ : StepRate) : Costs.Uniform (pool τ) := by
  have u := τ.allotted (Tame.var.add (Tame.const 1)) Tame.var
  have v : TameOn (fun x => amplified (allowance τ x) x) :=
    ⟨_,u,fun _ _ _ h g => τ.increase (Nat.succ_le_succ h) (max_le h g)⟩
  exact ⟨u,u,v,v⟩

theorem pool_total (h : d ≤ n) (τ : StepRate) :
    total (pool τ d) n ≤ τ.allot (d+1) n := by
  have x := τ.increase (i := d+1) le_rfl h
  have y := τ.increase (i := d+1) le_rfl (max_le h le_rfl)
  exact max_le (max_le x x) (max_le y y)

structure Bound (U V : ℕ → Fare) (τ : StepRate) : Prop where
  step : ∀ {m d N ν}, N ≤ m → ν ≤ m → m ≤ d →
    FitsFee (sparseFee (pool τ d) (U (child m)) N ν m) (pool τ (d+1))
  fix : ∀ {m d}, m ≤ d → FitsFee (guestFee (V m)) (pool τ (d+1))

theorem bound (a : Costs.Uniform F') (b : Costs.Uniform Z) :
    ∃ τ : StepRate, Bound F' Z τ := by
  let R (t N ν m : ℕ) := choice (sparseFee (flat t) (F' (child m)) N ν m) (guestFee (Z m))
  have u := ceiling_four R (fun u v w h =>
    (sparse_uniform (flat_uniform u) (a.compose (child_tame.comp h)) v w h).option
      (guest_uniform (b.compose h)))
  obtain ⟨v,h⟩ := u
  obtain ⟨τ,q⟩ := StepRate.upper (query_tame.max v.tame)
  have query' : ∀ k, query k ≤ τ k := fun k => (le_max_left ..).trans (q k)
  have v' : ∀ k, v k ≤ τ k := fun k => (le_max_right ..).trans (q k)
  refine ⟨τ,?_,?_⟩
  · intro m d N ν l r g
    apply ceiling_fits
    intro n e
    have x : d ≤ n := (Nat.le_succ d).trans e
    have y := (τ.up n).le
    have p := τ.above (d+1) (τ n)
    have t := (g.trans x).trans (y.trans p)
    have z := (bounded (pool_total (x.trans y) τ)).shrink (query' n)
    have b₀ := h (le_refl (τ.allot (d+1) (τ n))) (l.trans t) (r.trans t) t
    have b₁ := (left_choice ..).trans b₀
    exact ((z.sparse r (g.trans x) _ _).estimate b₁ (y.trans p)).trans
      ((v' _).trans (τ.one_more (Nat.lt_succ_self _) le_rfl))
  intro m d l
  apply ceiling_fits
  intro n e
  have x : m ≤ n := l.trans ((Nat.le_succ d).trans e)
  have g := (right_choice ..).trans (h (le_refl n) (le_refl n) (le_refl n) x)
  exact ((refl _ _).estimate g le_rfl).trans
    ((v' _).trans ((τ.mono (τ.above (d+1) n)).trans
      (τ.one_more (Nat.lt_succ_self _) (τ.up _).le)))

end Within
end PaintCost
#print axioms PaintCost.Within.bound

end
end SCG.Hardy
