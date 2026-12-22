import HardyGM.WalletProject
import HardyGM.Trim
import GM.SideSkip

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

namespace Wallet

variable {S' : Type} [TopologicalSpace S'] [T2Space S']
  {ψ : S' → S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {badge : α} {d₀ : FrameData χ.Φ Γ K ψ} {flip : Set S' → Bool}
  {side : Set S} {lab : Set S' → Option α} {t L : ℕ}

def shorten (D : Wallet P χ) (badge : α) (d₀ : FrameData χ.Φ Γ K ψ)
    (hf : IsFeature χ.Φ K) (flip : Set S' → Bool)
    (ℓ : ℕ) (lab : Set S' → Option α) : Wallet P (fragScheme χ badge d₀ hf flip) where
  main := D.main
  rim i := Pool.trim (D.rim (Slice.old i)) (χ.ΩS (Slice.old i).val).le ℓ (lab i.val)
  value := D.value
  rate i := D.rate (Slice.old i)

omit [T2Space Shat] in
theorem Turns.shorten (h : D₀.Turns M d) :
    (D₀.shorten badge d₀ hf flip ℓ lab).Turns M d :=
  ⟨h.same,h.three⟩

omit [T2Space Shat] in
theorem shorten_allows [Nonempty S'] (v : (D₀.labels t L).Allows s x)
    (h : ℓ < t) (hs : side ∈ χ.Φ.longSides)
    (hnone : ∀ R, ¬ψ '' R ⊆ side → lab R = none)
    (p : Slice.missing side ψ lab x) (u : FrameData χ.Φ x.Γ K ψ) (a : IsAnchored x.Γ K) :
    ((D₀.shorten badge d₀ hf flip ℓ lab).labels t L).Allows s
      (fragPainting d₀ hf flip x u a) := by
  have w := Slice.skip (a₀ := badge) (D₀ := d₀) (hF := hf) (flip := flip)
    (T := D₀.labels t L) hs hnone p u a (Slice.allowed v u a)
  refine ⟨w.two,w.three,?_⟩
  intro e b i g
  have r := w.long e b i g
  exact ⟨⟨r.1.1,h,r.2⟩,r.1.2⟩

omit [T2Space Shat] in
theorem shortened (w : Balances D₀ M d a L₀) (badge : α) (d₀ : FrameData χ.Φ Γ K ψ)
    (hf : IsFeature χ.Φ K) (flip : Set S' → Bool)
    (v : (D₀.labels ℓ L).Allows s x) (hinj : Function.Injective ψ)
    (hs : side ∈ χ.Φ.longSides) {o : List α} (po : IsBorderLabels x side o)
    (hkeep : ∀ a ∈ χ.Φ.longSides, a ≠ side →
      (a ∩ range ψ) \ K.U = ∅ ∨ IsPathConnected ((a ∩ range ψ) \ K.U))
    (use : ∀ R ∈ arcComponentsIn (bd S' \ pullFrameV χ.Φ K ψ), ψ '' R ⊆ side →
      ∃ w ∈ o, lab R = some w) :
    ∃ V, Balances ((D₀.pull (forgetState s)).shorten badge d₀ hf flip ℓ lab)
      (carryTo M s (d+L)) d a V ∧ V.value < L₀.value := by
  let χ' := fragScheme χ badge d₀ hf flip
  have : Finite χ'.Φ.longSides := χ'.Φ.finite_longSides.to_subtype
  let old : χ'.Φ.longSides → χ.Φ.longSides := Slice.old
  have inj : ∀ i k, old i = old k → old i ≠ ⟨side,hs⟩ → i = k :=
    fun i k e z => Slice.unique hinj hkeep i k e (fun p => z (Subtype.ext p))
  have z : ∀ i, old i = ⟨side,hs⟩ → ∃ a, (D₀.rim (old i)).on s (ℓ,a) ∧
      D₀.rate (old i) (ℓ,a) ≤ L ∧ lab i.val = some a := by
    intro i e
    rw [e]
    have p : ψ '' i.val ⊆ (old i).val := (Slice.origin i).choose_spec
    rw [e] at p
    obtain ⟨a,k,m⟩ := use i.val i.2.1 p
    have b := Slice.used v hs po a k
    exact ⟨a,b.1,b.2,m⟩
  obtain ⟨V,l,m⟩ := Pool.split D₀.rim (fun i => (χ.ΩS i.1).le) D₀.rate w.rim
    ⟨side,hs⟩ old inj ℓ L (fun i => lab i.1) z
  refine ⟨V,⟨w.main.pull (forgetState s) (fun _ => le_max_left ..),fun i => ?_⟩,l⟩
  rw [Slice.same i]
  exact m i

end Wallet
end PaintCost
#print axioms PaintCost.Wallet.shorten_allows
#print axioms PaintCost.Wallet.shortened

end
end SCG.Hardy
