import HardyGM.Extract
import HardyGM.WalletSide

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

variable [Nonempty α]

omit [T2Space Shat] in
theorem Prior.forward (p : Prior j τ (phase cap χ L₀ a triples)) (w : ProjectionLaw u τ)
    (v : Scene cap χ W j d triples) (h : Balances D₀ M d a L₀)
    (m : Method rot D₀ A₀ M d triples) (cl : IsPaintingClass χ A₀)
    (g : Cargo f₀ M N (phase cap χ L₀ a triples)) (b : ℓ = 0 ∨ W.floor ≤ ℓ) :
    Forward cap rot (callAt D₀ A₀ W τ u ℓ f₀) N (radius (W.size ℓ)) := by
  intro v₀ n q S' Shat' _ _ _ _ K ψ hf i r Γ d₀ cap' smaller' badge flip _
  obtain ⟨L',k⟩ := Wallet.projected h badge d₀ hf flip
  have a₁ : difficulty Shat' ≤ difficulty Shat :=
    smaller'.elim (fun h => h.le) (fun h => h.1.le)
  refine p.extract w v m cl g b q i r (fun _ => smaller') a₁ ?_ k rfl rfl ?_
    (on_smaller smaller') ?_
  · intro e
    exact (smaller'.resolve_left (not_lt_of_ge e.ge)).2.2
  · exact fun _ _ y d a => Wallet.project_allows y d a
  intro t o
  subst triples
  exact descent o

omit [T2Space Shat] in
theorem Prior.same (p : Prior j τ (phase cap χ L₀ a triples)) (w : ProjectionLaw u τ)
    (v : Scene cap χ W j d triples) (h : Balances D₀ M d a L₀)
    (m : Method rot D₀ A₀ M d triples) (cl : IsPaintingClass χ A₀)
    (hd : χ.IsDisjoint) (g : Cargo f₀ M N (phase cap χ L₀ a triples)) (b : W.floor ≤ ℓ) :
    SameCuts rot (callAt D₀ A₀ W τ u ℓ f₀) N u₀ Rotated.blank (girth (W.size ℓ))
      (sheets χ.Φ.V.ncard (girth (W.size ℓ))) := by
  intro S' _ _ _ K ψ hf i r x d₀ y badge flip _ e a
  obtain ⟨e⟩ := e
  obtain ⟨L',k,t⟩ := Wallet.saved h hd (fragPainting d₀ hf flip x d₀ y) a
  have c := v.positive
  refine p.extract (cap' := cap.ofHomeo e) w v m cl g (Or.inr b) le_rfl i r
    (fun _ => by omega) le_rfl (fun _ => isOrientable_of_homeo e.symm)
    k rfl rfl ?_ (on_same e rfl t) (fun _ h => (lt_irrefl _ h).elim)
  exact fun _ _ y d a => Wallet.project_allows y d a

end PaintCost
#print axioms PaintCost.Prior.forward
#print axioms PaintCost.Prior.same

end
end SCG.Hardy
