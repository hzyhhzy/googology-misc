import HardyGM.Level
import HardyGM.WalletSide
import HardyGM.Stock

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

def reference (triples : Bool) (g : ℕ) (a : O) : O :=
  if triples then Ω₃ else Upper.reserve g a

theorem ref_positive (triples : Bool) (g : ℕ) (a : O) : 0 < reference triples g a := by
  cases triples
  · exact reserve_pos _ _
  exact Ω_pos ↑(3:ℕ)

theorem ref_finite (triples : Bool) (g : ℕ) (u : a < Λ) : reference triples g a < Λ := by
  cases triples
  · exact reserve_lt u g
  exact Ω₃_lt_Λ

def firstPart (_ : IsCappedSurface S Shat) (a : O) (triples : Bool) :=
  Upper.internal (reference triples (difficulty Shat) a)

def phase (cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (L : Slots P χ.Φ.longSides) (a : O) (triples : Bool) :=
  ticket (firstPart cap a triples) j (level cap χ L)

def due (cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (L : Slots P χ.Φ.longSides) (a : O) (triples : Bool) :=
  ticket (firstPart cap a triples) j (level cap χ L + 1)

theorem due_mono (u : level cap χ L₁ ≤ level cap χ L₀) :
    due cap χ L₁ a triples ≤ due cap χ L₀ a triples :=
  ticket_mono _ _ (Order.succ_le_succ u)

theorem due_lt (v : level cap' χ' L' < level cap χ L₀) (w : difficulty Shat' ≤ difficulty Shat) :
    due cap' χ' L' a triples ≤ phase cap χ L₀ a triples := by
  refine (ticket_mono _ _ (Order.succ_le_iff.mpr v)).trans ?_
  apply add_le_add_left
  apply internal_mono
  cases triples
  · exact (reserve_level a).monotone w
  exact le_rfl

theorem on_smaller (v : smaller cap cap') :
    due cap' χ' L' a triples ≤ phase cap χ L₀ a triples := by
  rcases v with g | ⟨e,c,_⟩
  · exact due_lt (Slots.genus g) g.le
  refine due_lt ?_ e.le
  unfold level
  rw [e]
  exact Slots.cuffs c

theorem on_same (e : S' ≃ₜ S) (v : difficulty Shat' = difficulty Shat)
    (h : L'.value < L₀.value ∨ L'.value = L₀.value ∧
      χ'.Φ.shortSides.ncard < χ.Φ.shortSides.ncard) :
    due cap' χ' L' a triples ≤ phase cap χ L₀ a triples := by
  refine due_lt ?_ v.le
  have c := numCuffs_eq e
  unfold level
  rw [v,c]
  rcases h with d | ⟨d,t⟩
  · exact Slots.sides d
  exact Slots.shorts d t

theorem Balances.shown (h : Balances D₀ M d a L₀) (cap : IsCappedSurface S Shat)
    (triples : Bool) : Shown P M (firstPart cap a triples).start (budgetAt χ cap j d) := by
  have w : Shown P M (reference triples (difficulty Shat) a) (d + 2*difficulty Shat + 3) := by
    cases triples
    · exact (h.main.shown.reserve _).raise (by omega)
    refine ⟨fun _ => Hull.cardinal (Ω_pos _) ↑(3:ℕ),fun s => ?_⟩
    exact Short.cardinal (j := 3) (by omega)
  exact (w.internal (ref_finite _ _ (h.main.small.trans (below_limit _)))).raise (by unfold budgetAt;omega)

end PaintCost
#print axioms PaintCost.Balances.shown
#print axioms PaintCost.on_same

end
end SCG.Hardy
