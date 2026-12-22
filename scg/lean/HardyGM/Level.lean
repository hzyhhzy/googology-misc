import HardyGM.Scene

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

variable {b₁ : Charge}

def level (_cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (L : Slots P χ.Φ.longSides) :=
  L.costOf (difficulty Shat) (numCuffs S) χ.Φ.shortSides.ncard

omit [T2Space S] [T2Space Shat] in
theorem level_small (cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (L : Slots P χ.Φ.longSides) : level cap χ L < κo (j+6) :=
  L.small _ _ _

omit [T2Space S] [T2Space Shat] in
theorem level_mono {L : Slots P χ.Φ.longSides} (h : L.value ≤ L₀.value) :
    level cap χ L ≤ level cap χ L₀ := by
  rcases h.eq_or_lt with k | k
  · unfold level Slots.costOf Slots.rim Slots.side
    rw [k]
  exact (Slots.sides k).le

def budgetAt (χ : ColourScheme S α) (_ : IsCappedSurface S Shat) (j d : ℕ) :=
  3*(d+χ.Φ.V.ncard+difficulty Shat)+j+10

omit [T2Space S] [T2Space Shat] in
theorem Scene.fits (h : Scene cap χ W j d triples) :
    budgetAt χ cap j d+j ≤ W.size 0 := by
  have a := h.ready
  unfold mass at a
  unfold budgetAt
  omega

omit [T2Space Shat] in
theorem Balances.clamp (h : Balances D₀ M d a L₀) (cap : IsCappedSurface S Shat) :
    ∃ L, Balances D₀ M d a L ∧ level cap χ L ≤ level cap χ L₀ ∧
      Shown P M (level cap χ L) (budgetAt χ cap j d) := by
  let _ : Fintype χ.Φ.longSides := χ.Φ.finite_longSides.fintype
  obtain ⟨L,u,e,g,k⟩ := Pool.clamp L₀
  obtain ⟨c,v,t⟩ := perimeter χ.isSurface χ.Φ
  have l : Fintype.card χ.Φ.longSides ≤ χ.Φ.V.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact t
  have r : χ.Φ.shortSides.ncard ≤ χ.Φ.V.ncard :=
    (ncard_le_ncard (s := χ.Φ.shortSides) (fun _ m => m.1) χ.Φ.finite_sides).trans v.le
  have n : Pool.Small L M (d+χ.Φ.V.ncard+difficulty Shat) := by
    refine ⟨by omega,?_⟩
    intro s i p
    obtain ⟨w,l⟩ := k _ p
    rw [l]
    exact ((h.rim w).shown.short s).more (by omega)
  refine ⟨L,⟨h.main,fun i => ?_⟩,level_mono u,n.bill (by omega) ?_ (by omega)⟩
  · rw [e i]
    exact h.rim _
  unfold numCuffs
  omega

end PaintCost
#print axioms PaintCost.Balances.clamp

end
end SCG.Hardy
