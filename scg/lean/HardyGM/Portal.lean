import HardyGM.PaintingStep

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

variable {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {cap' : IsCappedSurface S' Shat'} {χ' : ColourScheme S' β}
  {L' : Slots P χ'.Φ.longSides} {L₁ : Slots P χ.Φ.longSides}

variable {R₀ : ColouredPainting χ → ColouredPainting χ → Prop}
  {R₁ : ColouredPainting χ' → ColouredPainting χ' → Prop}
  {C₁ : Roster P (ColouredPainting χ')} {p₁ : ℕ → ℕ}

def upright (Ω : QuasiOrder α) : Pivot Ω where
  toMotion := Motion.trivial _
  compat := fun _ _ h => ⟨Iff.rfl,fun _ => h⟩
  valid := fun _ _ h => h

theorem upright_rep (p : Set S → Spin) (x : ColouredPainting χ) :
    (upright χ.Ω3).rep p x = x := by
  simp [Pivot.rep,Pivot.reshape,upright,Motion.word,Motion.trivial]

theorem upright_linear (h : (upright χ.Ω3).flex x y) : linear x y := by
  obtain ⟨p,k⟩ := h
  rwa [upright_rep] at k

theorem invoice_map (h : Invoice C₁ R₁ M γ c p₁)
    (r : ColouredPainting χ → ColouredPainting χ' → Prop)
    (on : ∀ s t v L x, (C.part t v L).on s x → ∃ y, (C₁.part t v L).on s y ∧ r x y)
    (back : ∀ x y g f, r x g → r y f → R₁ g f → R₀ x y) :
    Invoice C R₀ M γ c p₁ := by
  refine h.represent
    (fun x y => x.time = y.time ∧ r x.val y.val) ?_ ?_
  · rintro s x ⟨v,k⟩
    obtain ⟨y,e,a⟩ := on _ _ _ _ _ k
    exact ⟨⟨y,x.time,x.price,x.clock,x.pos⟩,⟨_,e⟩,⟨rfl,a⟩,le_rfl⟩
  rintro x y i k ⟨m,u⟩ ⟨n,v⟩ (e|e)
  · exact Or.inl (back _ _ _ _ u v e)
  exact Or.inr (by rw [m,n]; exact e)

theorem invoice_grow (h : Invoice C₁ R₁ M γ c p₁)
    (r : ColouredPainting χ → ColouredPainting χ' → Prop)
    (on : ∀ s t v L x, (C.part t v L).on s x → ∃ y, (C₁.part t v (L+1)).on s y ∧ r x y)
    (back : ∀ x y g f, r x g → r y f → R₁ g f → R₀ x y) :
    Invoice C R₀ M γ c (fun t => p₁ t*2) := by
  refine h.represent
    (fun x y => x.time = y.time ∧ r x.val y.val) ?_ ?_
  · rintro s x ⟨v,k⟩
    obtain ⟨y,e,a⟩ := on _ _ _ _ _ k
    refine ⟨⟨y,x.time,x.price+1,x.clock,Nat.succ_pos _⟩,⟨_,e⟩,⟨rfl,a⟩,?_⟩
    change p₁ x.time*(x.price+1) ≤ p₁ x.time*2*x.price
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := x.pos;omega)
  rintro x y i k ⟨m,u⟩ ⟨n,v⟩ (e|e)
  · exact Or.inl (back _ _ _ _ u v e)
  exact Or.inr (by rw [m,n]; exact e)

end PaintCost
#print axioms PaintCost.invoice_grow
#print axioms PaintCost.upright_linear

end
end SCG.Hardy
