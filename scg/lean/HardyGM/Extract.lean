import HardyGM.Pluck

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

variable {q₀ : ColouredPainting χ → Prop}
  {L' : Slots P (fragScheme χ badge d₀ hf flip).Φ.longSides}

theorem Prior.extract [Nonempty α] (p : Prior j τ γ) (w : ProjectionLaw u τ)
    (v : Scene cap χ W j d triples) (m : Method rot D₀ A₀ M d triples)
    (cl : IsPaintingClass χ A₀) (g : Cargo f₀ M N γ) (b : ℓ = 0 ∨ W.floor ≤ ℓ)
    (q : n ≤ girth (W.size ℓ)) (i : K.V.ncard ≤ n)
    (r : SheetBound ψ (sheets χ.Φ.V.ncard n))
    (c : ℓ = 0 → smaller cap cap') (z : difficulty Shat' ≤ difficulty Shat)
    (o : difficulty Shat' = difficulty Shat → IsOrientableSurface S' → IsOrientableSurface S)
    (h : Balances G₀ M d a L') (e : G₀.main = D₀.main) (l : G₀.value = D₀.value)
    (y : Seen D₀ G₀ q₀ ℓ)
    (price : due cap' (fragScheme χ badge d₀ hf flip) L' a triples ≤ γ)
    (turn : triples = false → difficulty Shat' < difficulty Shat →
      due cap' (fragScheme χ badge d₀ hf flip) L' (Hessenberg.plus a a) false ≤ γ) :
    plucked rot (callAt D₀ A₀ W τ u ℓ f₀) N u₀ Rotated.blank (sheets χ.Φ.V.ncard n)
      hf d₀ q₀ badge flip := by
  have x := v.vertices.trans (W.grow (Nat.zero_le ℓ))
  by_cases y' : triples = false ∧ difficulty Shat' < difficulty Shat
  · obtain ⟨t,l'⟩ := y'
    subst triples
    obtain ⟨W',v',b'⟩ := v.divide w b z c le_rfl q i r badge d₀ hf flip
    refine Transit.pluck w b' x q i r g y ?_
    exact p.turn (turn rfl l') v' h
  obtain ⟨n',u'⟩ := m.slice cl (fun t => o (z.eq_or_lt.resolve_right
    (fun a => y' ⟨t,a⟩))) e l
  obtain ⟨W',v',b'⟩ := v.divide w b z c (Nat.le_succ d) q i r badge d₀ hf flip
  refine Transit.pluck w b' x q i r g y ?_
  exact p.simple price v' h n' u'

end PaintCost
#print axioms PaintCost.Prior.extract

end
end SCG.Hardy
