import HardyGM.Arrival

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

variable {U₁ : ℕ → Fare} {p₀ : O} {v₀ : Credit}

abbrev Owed (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (D : Wallet P χ) (A : Set (ColouredPainting χ))
    (M : P.Pt → ℕ) (W : Load) (τ : StepRate) (L : Slots P χ.Φ.longSides)
    (a : O) (triples : Bool) :=
  Invoice (D.rosterFor A W) rot.flex M (due cap χ L a triples) (W.opening τ) (W.factor τ)

theorem arrival_step [Nonempty α] (r : Charges Z U₁ u τ) (z : CostsOfFive F' Z)
    (v : Scene cap χ W j d triples) (h : Balances D₀ M d a L₀)
    (i : Shown P M (level cap χ L₀) (budgetAt χ cap j d))
    (cl : IsPaintingClass χ A₀) (hd : χ.IsDisjoint)
    (tr : triples = true → D₀.Turns M d)
    (g : triples = true → ∀ x ∈ A₀, Companions x.Γ)
    (o : OpeningAt cap rot D₀ A₀ W τ u M (phase cap χ L₀ a triples) triples)
    (p : Passing cap rot D₀ A₀ W τ u M d (phase cap χ L₀ a triples))
    (k : Recover cap rot D₀ A₀ hd W τ u M d (phase cap χ L₀ a triples) a triples F') :
    Owed cap rot D₀ A₀ M W τ L₀ a triples := by
  have site : Site (D₀.rosterFor A₀ W) W triples :=
    D₀.site cl.similarly_oriented v.edge v.positive g
      (fun t _ _ _ _ a b => (tr t).pairs (Wallet.allowed a).2.1 (Wallet.allowed b).2.1)
  obtain ⟨a₀,b₀,c₀,ha,hb,hc,⟨e'⟩⟩ := v.model
  exact site.bill r e' ha hb hc v.vertices (level_small ..) (h.shown cap triples)
    i v.fits (initial_paid r.step v h cl o) (rest_paid r z v h cl tr hd p k)

theorem compact_step [Nonempty α] (r : Charges Z U₁ u τ) (z : CostsOfFive F' Z)
    (v : Scene cap χ W j d triples) (h : Balances D₀ M d a L₀)
    (cl : IsPaintingClass χ A₀) (hd : χ.IsDisjoint)
    (tr : triples = true → D₀.Turns M d)
    (g : triples = true → ∀ x ∈ A₀, Companions x.Γ)
    (q : ∀ V, Balances D₀ M d a V → level cap χ V ≤ level cap χ L₀ →
      OpeningAt cap rot D₀ A₀ W τ u M (phase cap χ V a triples) triples ∧
      Passing cap rot D₀ A₀ W τ u M d (phase cap χ V a triples) ∧
      Recover cap rot D₀ A₀ hd W τ u M d (phase cap χ V a triples) a triples F') :
    Owed cap rot D₀ A₀ M W τ L₀ a triples := by
  obtain ⟨V,w,c,e⟩ := h.clamp cap
  obtain ⟨o,p,k⟩ := q V w c
  exact (arrival_step r z v w e cl hd tr g o p k).enlarge (due_mono c) le_rfl

end PaintCost
#print axioms PaintCost.compact_step

end
end SCG.Hardy
