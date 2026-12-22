import HardyGM.CapFare
import HardyGM.CapSparse
import HardyGM.ArcCalc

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

variable {μ ϵ : ℕ}

/-- Financial parameters use m, while the initial ordinal layer only
sees μ, an upper bound on the topology and the scarcity parameter. -/
def CapPage (fixed : Bool) (n : ℕ) (G : ℕ → Fare) (u : ℕ → ℕ) :=
  ∀ {N m μ}, N ≤ m → N ≤ μ →
    PageSpec fixed N n m (Rect μ) (trim (G m) (u μ))

theorem capped (b : Bound F' Z τ) (t : ∀ m, child m ≤ σ m)
    (old : CapPage fixed n F' f₁) (ori : fixed = false → CapPage true (2*(n+1)) Z f₂)
    (d ϵ : ℕ) (hN : N₀ ≤ m) (hμ : N₀ ≤ μ) (up : ϵ ≤ span μ + 1) :
    PageSpec fixed N₀ (n+1) m
      (fun g k => σ.allot (weight g k) m < d ∧ weight g k < ϵ)
      (trim (pool τ d) (unitCost f₁ f₂ μ*ϵ)) := by
  induction ϵ generalizing m d with
  | zero =>
    intro j P α S Shat _ _ _ χ M u₀ rot D A v cap l len g u e
    exact (Nat.not_lt_zero _ e.2).elim
  | succ ϵ ih =>
    intro j P α S Shat _ _ _ χ M u₀ rot D A v cap l len g u e p y q r
    obtain ⟨e,hϵ⟩ := e
    have tin := Nat.lt_succ_iff.mp hϵ
    have rec' : ϵ ≤ span μ := Nat.succ_le_succ_iff.mp up
    have rect := weight_rect (tin.trans rec')
    obtain _|d := d
    · exact (Nat.not_lt_zero _ e).elim
    have : T2Space S := χ.isSurface.2.1
    have : T2Space Shat := cap.isSurface.2.1
    have debt := Nat.lt_succ_iff.mp e
    have md : m ≤ d := (σ.above ..).trans debt
    have small := hN.trans ((branches_ge m).trans (branches_le m))
    have dec : PageSpec fixed N₀ (n+1) (child m) (dropCut cap) (trim (pool τ d) (unitCost f₁ f₂ μ*ϵ)) := by
      intro j' P' α' S' Shat' _ _ _ χ' M' u₀' rot' D' A' v' cap' e' k' g' l' drop p' y' q' r' k'' V f'
      refine ih d small (rec'.trans (Nat.le_succ _)) cap' e' k' g' l'
        ⟨?_,lt_of_lt_of_le drop tin⟩ p' y' q' r' f'
      exact (σ.up _).trans_le ((σ.one_more drop (t m)).trans debt)
    intro k Q f
    by_cases h : Together A
    · refine Stamp.names p h q r ?_ f
      intro β _ χ' ρ G A' v' vc eq st hd cl safe few
      cases v' with
      | nil => simp [len] at eq
      | cons x xs =>
        have s : xs.length = n := Nat.succ.inj (eq.trans len)
        have v' : χ'.Φ.V.ncard ≤ m := vc.le.trans u
        refine fun {l' Q'} g' => Check.more (C := G.page A') (R := ρ.flex)
          (st.capped_sparse cap l hN g v' hd cl safe few ?_ hμ rect ?_)
          (charged (f₁ := f₁) (f₂ := f₂) (ϵ := ϵ) b hμ hN v' md) g'
        · rwa [List.length_cons,s]
        rw [s]
        exact @old N₀ (child m) (reach μ) small (hμ.trans ((span_le μ).trans (reach_le μ)))
    have o : IsOrientableSurface S := not_not.mp (fun v => h (Or.inl v))
    have ef : fixed = false := by cases fixed; rfl; exact (h (y rfl)).elim
    subst fixed
    refine Check.more (C := D.page A) (R := rot.flex)
      (p.reorient cap o.some l g u q r rect ?_)
      (turned (f₁ := f₁) (f₂ := f₂) (ϵ := ϵ) (μ := μ) b md) f
    rw [len]
    exact @ori rfl N₀ m (span μ) hN (hμ.trans (span_le μ))


theorem next_capped (a : Costs.Uniform F') (b : Costs.Uniform Z)
    (old : CapPage fixed n F' f₁) (ori : fixed = false → CapPage true (2*(n+1)) Z f₂) :
    ∃ V, Costs.Uniform V ∧ CapPage fixed (n+1) V (faceCost f₁ f₂) := by
  obtain ⟨σ,t⟩ := StepRate.upper child_tame
  obtain ⟨τ,h⟩ := Within.bound a b
  refine ⟨_,(pool_uniform τ).compose (timing_tame σ),?_⟩
  intro N m μ l hμ j P α S Shat _ _ _ χ M u₀ rot D A v cap t' len y u rec' p y' q r k Q f
  have : T2Space S := χ.isSurface.2.1
  have z := (perimeter χ.isSurface χ.Φ).1.trans u
  intro I X D₁ N' w c i time L z' b a m' e
  exact capped h t old ori (timing σ m) (span μ + 1) l hμ le_rfl cap t' len y u
    ⟨Nat.lt_succ_of_le (σ.increase (weight_le y z) le_rfl),
      Nat.lt_succ_of_le (weight_le rec'.1 rec'.2)⟩ p y' q r f X D₁ b a m' e

end PaintCost
#print axioms PaintCost.next_capped

end
end SCG.Hardy
