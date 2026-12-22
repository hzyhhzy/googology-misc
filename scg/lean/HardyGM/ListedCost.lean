import HardyGM.Earlier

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

def compareFee (z p : ℕ) := z*(z+p+1)+19

theorem Listed.paid [Nonempty α] [T2Space S]
    (m : Listed D₀ M w c i a) (r : DueEarlier cap a γ w i)
    (g : ∀ k, Prior k τ γ) (u' : StepLaw u τ)
    (l : j+5 ≤ w.top) (v : Shown P M w.start c) (t : Together A₀)
    (fit : FitChild cap χ W τ ℓ) (f : 0 < W.floor) (k : 0 < ℓ)
    (e : ∀ s x, D.on s x →
      ℓ < time x ∧ u (W.space τ ℓ (time x)) ≤ z x ∧
      H x ∈ A₀ ∧ (D₀.labels (time x) (L x)).Allows s (H x) ∧
      sizeAt (τ (W.size (time x))) (H x)) :
    Posted w c D (Records (fun x y => linear (H x) (H y)) time) M
      (i+4) (fun x => compareFee (z x) (L x)) := by
  obtain ⟨W',s,b⟩ := fit.delay f k (show j ≤ w.top by omega) c (i+2)
  have p := m.lower (D := D.subset fun x => w.setup c (i+2) ≤ time x)
    (time := time) (z := z) (H := H) (L := L)
    r g u' l v t s b (fun s x a => ⟨a.2,e s x a.1⟩)
  refine Posted.elapsed (i := i+2) v (by omega) p ?_ ?_
  · exact fun _ _ _ _ => le_rfl
  intro x
  unfold compareFee
  omega

theorem compareFee_le {m n d L : ℕ} (l : 0 < L) (p : d ≤ m*L) :
    compareFee n d ≤ (n*(n+m+1)+19)*L := by
  unfold compareFee
  rw [Nat.add_mul,Nat.mul_assoc]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.le_mul_of_pos_right _ l)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have r := Nat.le_mul_of_pos_right n l
  omega

end PaintCost
#print axioms PaintCost.Listed.paid

end
end SCG.Hardy
