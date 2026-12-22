import HardyGM.HighRate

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

def need (triples : Bool) (e : Set S) := triples = true → (tilde e).ncard = 3

def compatible (triples : Bool) (x y : ColouredPainting χ) :=
  triples = true → (trios x).Nonempty ∧ Companions y.Γ ∧ samePairs x y

def pad (triples : Bool) := if triples then 12 else 0

theorem pad_even (triples : Bool) : Even (pad triples) := by
  cases triples <;> decide

theorem reprice {d : TangleDatum cap χ} (f : missed cap x n ω d)
    (g : compatible triples x d.P) :
    missedWith cap (offends x (n+pad triples) (need triples)) (n+pad triples) ω d := by
  cases triples with
  | false =>
    intro h
    refine Or.imp_right (Or.imp_right (Or.imp_right ?_)) (f h)
    rintro ⟨e,i,k,r⟩
    exact ⟨e,i,k,fun v => (Bool.false_ne_true v).elim,r⟩
  | true =>
    obtain ⟨p,q,t⟩ := g rfl
    intro h
    refine Or.imp_right (Or.imp_right (Or.imp_right ?_)) (trio_loss f p q t h)
    rintro ⟨e,⟨i,k,m⟩,r⟩
    exact ⟨e,i,k,fun _ => m,by rw [m];exact r⟩

theorem again (triples : Bool) (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m) (hc : c₀ ≤ m)
    (x : ColouredPainting χ) :
    ∃ (n : ℕ) (ω : Set S → List α), 8 ≤ n ∧ Even n ∧
      5^(2*x.Γ.E.ncard+2)*n ≤ withTriples m x.Γ.E.ncard ∧
      (∀ s ∈ χ.Φ.longSides, IsBorderLabels x s (ω s)) ∧
      (∀ s ∈ χ.Φ.longSides, (ω s).length ≤ x.Γ.E.ncard) ∧
      ∀ d : TangleDatum cap χ, Together {x,d.P} → ¬infl x d.P → compatible triples x d.P →
        missedWith cap (offends x n (need triples)) n ω d := by
  obtain ⟨n,ω,u,v,t,w,l,r⟩ := painting_common cap e ha hb hc x
  refine ⟨n+pad triples,ω,by omega,v.add (pad_even _),?_,w,l,fun d a z => reprice (r d a z)⟩
  have p : n + pad triples ≤ 3*n := by
    unfold pad
    split <;> omega
  refine (Nat.mul_le_mul_left _ p).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 3 (t.trans (residual_common m x))

end PaintCost
#print axioms PaintCost.again

end
end SCG.Hardy
