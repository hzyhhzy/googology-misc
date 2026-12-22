import HardyGM.CreditPage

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

theorem Stamp.page [T2Space S] [Nonempty α] (p : Stamp fixed rot D₀ [] M u₀)
    (h : ∀ j γ, Prior j τ γ) (l : 2 ≤ j)
    (cap : IsCappedSurface S Shat) (g : difficulty Shat ≤ m) (e : χ.Φ.V.ncard ≤ m)
    (b : fixed = true → Together A₀) (q : Paint.Protected A₀) :
    Check (D₀.page A₀) rot.flex M u₀ (pageFee τ m) := by
  intro k Q f I X D N w c i time L z r a m' d
  have u := (p.pull f m').active a
  have k' : 2 ≤ k := l.trans f.le
  have t : k+5 ≤ w.top := r.room
  obtain ⟨W,s,o,v⟩ := clock_bound cap d.clock g e t τ
  have e₀ : ∀ s x, D.on s x →
      time x ≤ z x ∧ z x ≤ W.size (time x) ∧ W.opening τ +
        W.factor τ (time x) ≤ growthFee τ (z x) :=
    fun s x h => v x (d.size s x h)
  have w₀ := u.first_page (H := X) (z := z)
    (D := D.subset fun x => w.setup c (i+2) ≤ time x) (time := time)
    h k' t s b q r.seen (by
      rintro s x ⟨g,y⟩
      obtain ⟨b,a,w,w'⟩ := d.on s x g
      obtain ⟨n,o',u⟩ := e₀ s x g
      exact ⟨y,by rw [o];exact d.clock.positive x,n,u,b,a,w.trans o',w'.trans o'⟩) d.pos
  refine Posted.elapsed (i := i+2) r.seen (by omega) w₀ ?_ ?_
  · intro s x g y
    change _ ≤ (growthFee τ (z x)*(z x+2)+19)*L x
    rw [Nat.add_mul]
    have := d.pos x
    omega
  intro x
  change _ ≤ (growthFee τ (z x)*(z x+2)+19)*L x
  rw [Nat.add_mul]
  have := d.pos x
  omega

end PaintCost
#print axioms PaintCost.Stamp.page
end
end SCG.Hardy
