import HardyGM.BaseRate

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

def picked (x : ColouredPainting χ) (e : Set S) : α ⊕ α :=
  if (tilde e).ncard = 2 then Sum.inl (x.φ e) else Sum.inr (x.φ e)

theorem picked_mem {e : Set S} (h : e ∈ x.Γ.E) (k : GM19.Painting.IsInternal e) :
    picked x e ∈ Paint.marks x := by
  rcases x.Γ.edge_shape e h with ⟨m,_⟩ | ⟨m,_⟩
  · exact Or.inl ⟨e,⟨h,k,m⟩,by simp [picked,m]⟩
  exact Or.inr ⟨e,⟨h,k,m⟩,by simp [picked,m]⟩

def Discounts (D : Wallet P χ) (M : P.Pt → ℕ) (g ℓ : ℕ)
    (x : ColouredPainting χ) (triples : Bool) (b : O) :=
  ∀ e ∈ x.Γ.E, GM19.Painting.IsInternal e → need triples e →
    ∃ a < Λ, Upper.reserve g a ≤ b ∧ D.Spent M 2 ℓ (picked x e) a

theorem Discounts.pull (p : Discounts D₀ M n ℓ x triples b)
    (f : Base P Q) (u : ∀ t, M (f.atP t) ≤ N t) :
    Discounts (D₀.pull f) N n ℓ x triples b := by
  intro e h k r
  obtain ⟨a,z,c,d⟩ := p e h k r
  exact ⟨_,z,c,d.pull f u⟩

theorem Balances.discounts {L : ℕ} (w : Balances D₀ M d a L₀)
    (tr : triples = true → D₀.Turns M d) (v : (D₀.labels ℓ L).Allows s x) (g : ℕ) :
    ∃ b < reference triples g a, Shown (future s) (carryTo M s (d+L)) b (2*g+3) ∧
      Discounts (D₀.pull (forgetState s)) (carryTo M s (d+L)) g ℓ x triples b := by
  cases triples with
  | false =>
    obtain ⟨b,l,c,h⟩ := Wallet.release w (w.main.small.trans (below_limit _)) v g
    exact ⟨_,l,c.raise (by omega),fun e p k _ => h _ (picked_mem p k)⟩
  | true =>
    obtain ⟨b,l,c,h⟩ := (tr rfl).release v g
    refine ⟨_,l,c,?_⟩
    intro e p k z
    have r := z rfl
    obtain ⟨a,m,o,y⟩ := h e ⟨p,k,r⟩
    refine ⟨_,m.trans Ω₃_lt_Λ,o,?_⟩
    simpa [picked,r] using y

end PaintCost
#print axioms PaintCost.Balances.discounts

end
end SCG.Hardy
