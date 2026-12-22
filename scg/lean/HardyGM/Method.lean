import HardyGM.Portal
import HardyGM.Convey
import GM.PivotTag
import GM.Escort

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

def Direction (rot : Pivot χ.Ω3) (D : Wallet P χ) (triples : Bool) :=
  (rot = upright _ ∧ (triples = true → IsOrientableSurface S)) ∨
  (triples = true ∧ ∀ t L, rot.Room (D.labels t L) ∧ rot.Mobile (D.labels t L))

structure Method (rot : Pivot χ.Ω3) (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (M : P.Pt → ℕ) (d : ℕ) (triples : Bool) : Prop where
  way : Direction rot D triples
  turns : triples = true → D.Turns M d
  safe : triples = true → Paint.Protected A

theorem Direction.pull (h : Direction rot D₀ triples) (f : Base P Q) :
    Direction rot (D₀.pull f) triples := by
  rcases h with t|⟨a,g⟩
  · exact Or.inl t
  exact Or.inr ⟨a,fun t L => ⟨(g t L).1.pull f,(g t L).2.pull f⟩⟩

theorem Method.pull (h : Method rot D₀ A₀ M d triples) (f : Base P Q)
    (l : ∀ t, M (f.atP t) ≤ N t) :
    Method rot (D₀.pull f) A₀ N d triples :=
  ⟨h.way.pull f,fun e => (h.turns e).pull f l,h.safe⟩

open Separate
variable [T2Space S] [Nonempty α]

theorem Direction.tag (h : Direction rot D₀ triples) (c : Set S → ℕ) :
    ∃ ρ : Pivot (scheme χ c).Ω3, Direction ρ (D₀.separate c) triples ∧
      ∀ x y, ρ.flex ((mark χ c).map x) ((mark χ c).map y) → rot.flex x y := by
  rcases h with ⟨rfl,g⟩|⟨a,g⟩
  · exact ⟨upright _,Or.inl ⟨rfl,g⟩,
      fun _ _ v => (upright _).of_linear (back _ (upright_linear v))⟩
  refine ⟨Pivot.tag (χ := χ) rot c,Or.inr ⟨a,?_⟩,
    fun _ _ v => Pivot.from_map (Pivot.tag_ext (χ := χ) rot c) v⟩
  intro t L
  rw [Wallet.labels_separate]
  exact ⟨(g t L).1.tag _,(g t L).2.tag _⟩

theorem Method.tag (h : Method rot D₀ A₀ M d triples) (c : Set S → ℕ) :
    ∃ ρ : Pivot (scheme χ c).Ω3,
      Method ρ (D₀.separate c) (classOf ((mark χ c).map '' A₀)) M d triples ∧
      ∀ x y, ρ.flex ((mark χ c).map x) ((mark χ c).map y) → rot.flex x y := by
  obtain ⟨ρ,g,v⟩ := h.way.tag c
  refine ⟨ρ,⟨g,fun a => (h.turns a).separate _,?_⟩,v⟩
  intro e
  apply Paint.Protected.close
  rintro _ ⟨x,u,rfl⟩
  exact h.safe e x u

end PaintCost
#print axioms PaintCost.Method.tag

end
end SCG.Hardy
