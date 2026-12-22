import HardyGM.SparseCost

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

/-- Keeping track of how large an input can reach an earlier stage of a
    recursive tariff. Domination on this finite interval suffices. -/
structure Within (F G : Fare) (n : ℕ) : Prop where
  margin : F.margin ≤ G.margin
  steps : F.steps ≤ G.steps
  initial : ∀ t ≤ n, F.initial t ≤ G.initial t
  gain : ∀ t ≤ n, F.gain t ≤ G.gain t

namespace Within

theorem refl (F : Fare) (n : ℕ) : Within F F n :=
  ⟨le_rfl,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩

theorem shrink (a : Within F G n) (h : k ≤ n) : Within F G k :=
  ⟨a.margin,a.steps,fun _ g => a.initial _ (g.trans h),fun _ g => a.gain _ (g.trans h)⟩

theorem sum (a : Within F G n) (b : Within F₁ F₂ n) :
    Within (choice F F₁) (choice G F₂) n :=
  ⟨max_le_max a.margin b.margin,Nat.succ_le_succ (max_le_max a.steps b.steps),
    fun _ h => max_le_max (a.initial _ h) (b.initial _ h),
    fun _ h => Nat.add_le_add_right (max_le_max (a.gain _ h) (b.gain _ h)) _⟩

theorem booklet (a : Within F G n) (k : ℕ) :
    Within (joinFee F k) (joinFee G k) n :=
  ⟨a.margin,Nat.succ_le_succ a.steps,fun _ h => Nat.add_le_add_right (a.initial _ h) _,
    fun _ h => Nat.add_le_add_right (a.gain _ h) _⟩

theorem localPart (a : Within F G n) (k : ℕ) :
    Within (localFee F k) (localFee G k) n :=
  ⟨a.margin,Nat.add_le_add_left a.steps _,fun _ h => Nat.add_le_add_right (a.initial _ h) _,
    fun _ h => Nat.mul_le_mul_right _ (a.gain _ h)⟩

theorem node (a : Within F G (Costs.stretch n)) (F₁ : Fare) :
    Within (Costs.joined F F₁) (Costs.joined G F₁) n :=
  ⟨max_le_max a.margin le_rfl,Nat.add_le_add_left a.steps _,
    fun _ h => max_le_max (a.initial _ (h.trans ((Nat.le_add_right ..).trans (stretch_le _)))) le_rfl,
    fun _ h => Nat.mul_le_mul_right _ (a.gain _ (Costs.stretch.mono h))⟩

theorem roots (a : Within F G (n+1)) : Within (eitherRoot F) (eitherRoot G) n :=
  (a.shrink (Nat.le_succ _)).sum
    ⟨a.margin,Nat.add_le_add_left a.steps _,
      fun _ h => a.initial _ (h.trans (Nat.le_succ _)),
      fun _ h => Nat.mul_le_mul_right _ (a.gain _ (Nat.succ_le_succ h))⟩

theorem trees (a : Within F G (Costs.stretch n)) (k : ℕ) :
    Within (forest F k) (forest G k) n := by
  have h := a.node Rotated.blank
  exact ⟨Nat.succ_le_succ (Nat.add_le_add_left h.margin _),
    Nat.mul_le_mul_left _ (Nat.add_le_add_right h.steps _),
    fun _ u => max_le_max (h.initial _ u) le_rfl,
    fun _ u => uniform_main.upper.mono (max_le_max le_rfl (h.gain _ u))⟩

def probe (n : ℕ) := Costs.stretch (Costs.stretch n+1)

theorem probe_tame : Tame probe := Costs.stretch.tame.comp (Costs.stretch.tame.add (Tame.const 1))

theorem probe_ge (n : ℕ) : n ≤ probe n :=
  let z : ∀ k, k ≤ Costs.stretch k := fun _ => (Nat.le_add_right ..).trans (stretch_le _)
  (z n).trans ((Nat.le_succ _).trans (z _))

theorem high (a : Within F G (probe n)) (k m : ℕ) :
    Within (heightFee F k m) (heightFee G k m) n := by
  have g : Within (settledFee F k) (settledFee G k) n :=
    ((((a.localPart k).node (lightFee k)).roots).trees (3*k+2+2)).sum (refl (lightFee k) n)
  have b := g.booklet (2+m)
  exact ⟨b.margin,b.steps,b.initial,fun _ h => Nat.mul_le_mul_right _ (g.gain _ h)⟩

theorem slice (a : Within F G (sliceSize k m n)) :
    Within (sliceFee F k m) (sliceFee G k m) n :=
  ⟨a.margin,a.steps,fun _ h => a.initial _ (h.trans (slice_large ..)),
    fun _ h => Nat.mul_le_mul_right _ (a.gain _ ((sliceSize k m).mono h))⟩

theorem sub (a : Within F G n) (k : ℕ) : Within (subFee F k) (subFee G k) n :=
  ⟨max_le_max a.margin le_rfl,Nat.succ_le_succ (max_le_max a.steps le_rfl),
    fun _ h => Nat.add_le_add_right (a.initial _ h) _,
    fun _ h => Nat.add_le_add_right (max_le_max (a.gain _ h) le_rfl) _⟩

theorem glue (a : Within F G (sliceSize k m n)) :
    Within (glueFee F k m) (glueFee G k m) n := by
  have h := a.slice
  exact ⟨h.margin,Nat.add_le_add_right (Nat.succ_le_succ h.steps) _,
    (h.booklet (2^k)).initial,fun _ u => Nat.add_le_add_right (h.gain _ u) _⟩

end Within
end PaintCost
#print axioms PaintCost.Within.high

end
end SCG.Hardy
