import HardyGM.Volume
import HardyGM.PostEarly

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

structure Delay (W W' : Load) (τ : StepRate) (ℓ n : ℕ) : Prop where
  floor : W'.floor = max ℓ (n-1) + 1
  size : ∀ t, W'.size t = τ (W.size (max t (max ℓ (n-1))))
  cuff : W'.cuffs ≤ τ (W.size ℓ)
  genus : W'.genus ≤ τ (W.size ℓ)
  positive : 0 < ℓ

def FitChild (_cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (W : Load) (τ : StepRate) (ℓ : ℕ) :=
  ∀ n, W.size ℓ ≤ n → mass n 2 (difficulty Shat) χ.Φ.V.ncard ≤ τ n

theorem FitChild.delay [T2Space S] (v : FitChild cap χ W τ ℓ) (a : 0 < W.floor)
    (b : 0 < ℓ) (r : j ≤ w.top) (c i : ℕ) :
    ∃ W', Scene cap χ W' (j+1) 2 false ∧ Delay W W' τ ℓ (w.setup c i) := by
  let t := max ℓ (w.setup c i-1)
  have f := w.frame c i
  have h : j+1 ≤ W.size t := le_trans (by unfold t;omega) (W.input t)
  have g := v _ (W.grow (le_max_left ℓ (w.setup c i-1)))
  have l : mass (j+1) 2 (difficulty Shat) χ.Φ.V.ncard ≤ τ (W.size t) := by
    refine le_trans ?_ g
    unfold mass
    unfold t at h
    omega
  obtain ⟨W',y,i',z⟩ := make_load χ cap W τ t (j+1) 2 false l a
  have m := v _ le_rfl
  have e := (perimeter χ.isSurface χ.Φ).1
  change numCuffs S ≤ χ.Φ.V.ncard at e
  unfold mass at m
  refine ⟨W',y,⟨?_,z,?_,?_,b⟩⟩
  · rw [i',ite_eq_right (show t ≠ 0 by unfold t;omega)]
  · rw [y.cuffs]
    change numCuffs S+1 ≤ _
    omega
  rw [y.genus]
  omega

theorem Delay.target {t : ℕ} (v : Delay W W' τ ℓ n) (h : ℓ < t) (s : n ≤ t) :
    W'.floor ≤ t ∧ W'.size t = τ (W.size t) := by
  rw [v.floor,v.size,max_eq_left (show max ℓ (n-1) ≤ t by omega)]
  exact ⟨by omega,rfl⟩

theorem Delay.fees {t : ℕ} (v : Delay W W' τ ℓ n) (r : StepLaw u τ)
    (h : ℓ < t) (s : n ≤ t) :
    W'.opening τ + W'.factor τ t ≤ u (W.space τ ℓ t) := by
  have l : W'.pay τ t ≤ W.space τ ℓ t := by
    unfold Load.space
    rw [ite_eq_right (ne_of_gt v.positive)]
    refine τ.room_mono ?_ v.cuff v.genus ?_
    · rw [(v.target h s).2,max_eq_left h.le]
    rw [v.floor]
    omega
  exact (Load.both l).trans (r.large _)

end PaintCost
#print axioms PaintCost.Delay.fees
#print axioms PaintCost.FitChild.delay

end
end SCG.Hardy
