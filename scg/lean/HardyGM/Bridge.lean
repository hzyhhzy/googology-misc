import HardyGM.Volume
import HardyGM.Charges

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

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {d' : ℕ}

structure ProjectionLaw (u : Amplifier) (τ : StepRate) : Prop where
  size : ∀ n, scaleAt n ≤ τ n
  fee : ∀ n, 400*n+400 ≤ u n

theorem sufficient (f : Costs.Uniform F') (U : Amplifier) :
    ∃ (Z : ℕ → Fare) (u : Amplifier) (T : StepRate),
      Costs.Uniform Z ∧ Charges F' Z u T ∧ ProjectionLaw u T ∧ ∀ n, U n ≤ u n := by
  have h := U.tame.max (scale_tame.max
    (((Tame.const 400).mul Tame.var).add (Tame.const 400)))
  obtain ⟨Z,u,T,z,c,k⟩ := charges f h.upper
  have p n := (h.dominated n).trans (k n)
  refine ⟨Z,u,T,z,c,⟨?_,?_⟩,fun n => (le_max_left ..).trans (p n)⟩
  · exact fun n => (le_max_left ..).trans ((le_max_right ..).trans ((p n).trans (c.step.le _)))
  exact fun n => (le_max_right ..).trans ((le_max_right ..).trans (p n))

structure Bridge (W W' : Load) (τ : StepRate) (ℓ : ℕ) : Prop where
  floor : W'.floor = (if ℓ = 0 then W.floor else ℓ+1)
  size : ∀ t, W'.size t = τ (W.size (max t ℓ))
  valid : 0 < W.floor
  before : ℓ = 0 ∨ W.floor ≤ ℓ
  price : ℓ = 0 →
    W'.genus < W.genus ∨ (W'.genus = W.genus ∧ W'.cuffs < W.cuffs)

theorem Bridge.pass (h : Bridge W W' τ ℓ) (t : ℕ) (f : W.floor ≤ t) (g : ℓ < t) :
    W'.floor ≤ t := by
  rw [h.floor]
  split <;> omega

theorem Bridge.fees (h : Bridge W W' τ ℓ) (w : ProjectionLaw u τ) (t : ℕ) :
    W'.opening τ + 2*W'.factor τ t ≤ u (W.space τ ℓ t) := by
  have v : W'.opening τ + W'.factor τ t ≤ 200*W.space τ ℓ t+200 := by
    rcases h.before with rfl|b
    · have l : W.Low W' τ :=
        ⟨fun t => by rw [h.size,max_eq_left (Nat.zero_le t)],by simpa using h.floor,h.price rfl⟩
      exact l.fees t
    have g := h.valid
    have n : ℓ ≠ 0 := by omega
    have l : W.High W' τ ℓ :=
      ⟨b,by rw [h.floor,ite_eq_right n];omega,fun t r => by rw [h.size,max_eq_left r]⟩
    exact l.fees h.valid t
  have e := w.fee (W.space τ ℓ t)
  omega

theorem Bridge.slice (h : Bridge W W' τ ℓ) (w : ProjectionLaw u τ) (t : ℕ)
    (p : ν ≤ W.size ℓ) (q : k ≤ girth (W.size ℓ)) (v : r ≤ k) :
    sliceSize r (sheets ν k) (W.size t) ≤ W'.size t := by
  rw [h.size]
  have d := W.grow (le_max_right t ℓ)
  exact enough w.size (p.trans d) (q.trans (girth_mono d)) v (W.grow (le_max_left ..))

end PaintCost
#print axioms PaintCost.sufficient
#print axioms PaintCost.Bridge.fees

end
end SCG.Hardy
