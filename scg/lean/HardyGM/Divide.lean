import HardyGM.Bridge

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
  {time L z : I → ℕ} {Z : Family P (Stamped Φ)}
  {Y : Family P (Stamped α)} {value : Stamped α → ℕ} {π : QuasiOrder β}


variable {F G : Fare} {X : I → Labelled χ β}
  {Y' : Family P (Stamped β)} {rate : Stamped β → ℕ}


variable {u₀ : Credit} {J : Type} {U : J → Roster P (Place χ)}

open Rates.Features Topology GM11 Slice Set
variable [T2Space S] {m : ℕ}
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



variable {S' : Type} [TopologicalSpace S'] [T2Space S']
  {ψ : S' → S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {badge : α} {d₀ : FrameData χ.Φ Γ K ψ} {flip : Set S' → Bool}
  {side : Set S} {lab : Set S' → Option α} {t L : ℕ}

variable {Shat' : Type} [TopologicalSpace Shat'] {cap' : IsCappedSurface S' Shat'}
  {d' : ℕ}

theorem Scene.divide (v : Scene cap χ W j d triples) (w : ProjectionLaw u τ)
    (b : ℓ = 0 ∨ W.floor ≤ ℓ) (h : difficulty Shat' ≤ difficulty Shat)
    (c : ℓ = 0 → smaller cap cap') (p : d' ≤ d+1)
    (q : k ≤ girth (W.size ℓ)) (z : K.V.ncard ≤ k)
    (r : SheetBound ψ (sheets χ.Φ.V.ncard k))
    (badge : α) (d₀ : FrameData χ.Φ Γ K ψ) (hf : IsFeature χ.Φ K) (flip : Set S' → Bool) :
    ∃ W', Scene cap' (fragScheme χ badge d₀ hf flip) W' j d' triples ∧ Bridge W W' τ ℓ := by
  have u := (frame_count (a := badge) r d₀ hf flip).2.1
  have n := v.ready.trans (W.grow (Nat.zero_le ℓ))
  unfold mass at n
  have f : χ.Φ.V.ncard ≤ W.size ℓ := by omega
  have l := u.trans (portion_fit f q z f)
  have m := enough_mass (d := d') (j := j) (k := difficulty Shat')
    w.size (by omega) (by omega) (by omega) l
  obtain ⟨W',v',a,r'⟩ := make_load _ cap' W τ ℓ j d' triples m v.positive
  refine ⟨W',v',⟨a,r',v.positive,b,?_⟩⟩
  intro e
  rw [v'.genus,v.genus,v'.cuffs,v.cuffs]
  rcases c e with y|⟨g,i,_⟩
  · exact Or.inl y
  exact Or.inr ⟨g,Nat.add_lt_add_right i _⟩

end PaintCost
#print axioms PaintCost.Scene.divide

end
end SCG.Hardy
