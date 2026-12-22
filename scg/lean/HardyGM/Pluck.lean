import HardyGM.Fiber
import HardyGM.Divide
import HardyGM.Transit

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
  {d' : ℕ} [Nonempty S']

variable {G₀ : Wallet P (fragScheme χ badge d₀ hf flip)}

def Seen (D : Wallet P χ) (G : Wallet P (fragScheme χ badge d₀ hf flip))
    (q : ColouredPainting χ → Prop) (ℓ : ℕ) :=
  ∀ {s t x L}, ℓ < t → q x → (D.labels t L).Allows s x →
    ∀ (g : FrameData χ.Φ x.Γ K ψ) (p : IsAnchored x.Γ K),
      (G.labels t L).Allows s (fragPainting d₀ hf flip x g p)

variable {q₀ : ColouredPainting χ → Prop}

theorem Transit.pluck (w : ProjectionLaw u τ) (b : Bridge W W' τ ℓ)
    (p : χ.Φ.V.ncard ≤ W.size ℓ) (q : n ≤ girth (W.size ℓ)) (i : K.V.ncard ≤ n)
    (r : SheetBound ψ (sheets χ.Φ.V.ncard n))
    (g : Cargo f₀ M N γ) (l : Seen D₀ G₀ q₀ ℓ)
    (h : Transit (χ := fragScheme χ badge d₀ hf flip) rot G₀ (imageSet A₀ badge d₀ hf flip)
      M W' τ γ) :
    plucked rot (callAt D₀ A₀ W τ u ℓ f₀) N u₀ Rotated.blank (sheets χ.Φ.V.ncard n)
      hf d₀ q₀ badge flip := by
  refine ⟨_,?_,h.check b w g⟩
  rintro x d a e t z L s ⟨⟨m,v,k,⟨y,o,c,w',z'⟩,t',_⟩,_⟩
  have f := sliced (a₀ := badge) (d₀ := d₀) (hf := hf) (flip := flip) w' r d a
  have j := b.slice w t p q i
  refine ⟨m,v,k,?_,l t' e o d a,b.pass t c t',⟨f.1.trans j,f.2.trans j⟩,sliced z' r d a⟩
  exact ⟨⟨x,y,d,a⟩,rfl⟩

end PaintCost
#print axioms PaintCost.Transit.pluck

end
end SCG.Hardy
