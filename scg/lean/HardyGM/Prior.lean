import HardyGM.Method
import HardyGM.ArrivalStep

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

def Eligible (rot : Pivot χ.Ω3) (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (triples : Bool) :=
  Together A ∨
  (triples = true ∧ ∀ t L, rot.Room (D.labels t L) ∧ rot.Mobile (D.labels t L))

def Prior (j : ℕ) (τ : StepRate) (γ : O) :=
  ∀ {P : Upper.Frame j} {S Shat α : Type} [TopologicalSpace S] [TopologicalSpace Shat]
      [Nonempty α] {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}
      {rot : Pivot χ.Ω3} {D : Wallet P χ} {A : Set (ColouredPainting χ)}
      {M : P.Pt → ℕ} {L : Slots P χ.Φ.longSides} {W : Load} {d : ℕ} {a : O} {t : Bool},
    due cap χ L a t ≤ γ → Scene cap χ W j d t → Balances D M d a L →
      Method rot D A M d t → Eligible rot D A t → Owed cap rot D A M W τ L a t

theorem phase_lt (cap : IsCappedSurface S Shat) (χ : ColourScheme S α)
    (L : Slots P χ.Φ.longSides) (a : O) (t : Bool) :
    phase cap χ L a t < due cap χ L a t :=
  add_lt_add_right (psi_strict (C.base (level_small cap χ L)) (Order.lt_succ _)) _

theorem Prior.mono (p : Prior j τ γ) (h : δ ≤ γ) : Prior j τ δ :=
  fun k => p (k.trans h)

open Separate
variable [Nonempty α]

theorem mark_step (v : Scene cap χ W j d triples) (z : Balances D₀ M d a L₀)
    (m : Method rot D₀ A₀ M d triples) (g : Together A₀)
    (step : ∀ {β : Type} [Infinite β] {χ' : ColourScheme S β}
      {ρ : Pivot χ'.Ω3} {G : Wallet P χ'} {A : Set (ColouredPainting χ')}
      {L : Slots P χ'.Φ.longSides},
      due cap χ' L a triples = due cap χ L₀ a triples →
      Scene cap χ' W j d triples → Balances G M d a L → Method ρ G A M d triples →
      χ'.IsDisjoint → IsPaintingClass χ' A → Owed cap ρ G A M W τ L a triples) :
    Owed cap rot D₀ A₀ M W τ L₀ a triples := by
  have : T2Space S := χ.isSurface.2.1
  obtain ⟨c,i⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  obtain ⟨ρ,h,p⟩ := m.tag c
  have q := step (ρ := ρ) rfl ⟨v.ready,v.genus,v.cuffs,v.positive⟩
    (Wallet.mark_balance z c) h (apart χ i) (g.map (mark χ c)).closed
  refine invoice_map q (fun x y => (mark χ c).map x = y) ?_ ?_
  · rintro s t e L x ⟨u,l,n,b,k⟩
    refine ⟨_,⟨in_class (mem_image_of_mem (mark χ c).map u),?_,n,b,k⟩,rfl⟩
    rw [Wallet.labels_separate]
    exact Separate.allowed c l
  rintro x y _ _ rfl rfl l
  exact p x y l

end PaintCost
#print axioms PaintCost.mark_step
#print axioms PaintCost.phase_lt

end
end SCG.Hardy
