import HardyGM.SideLabels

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

variable {W₀ W₁ : Type} [TopologicalSpace W₀] [T2Space W₀] [TopologicalSpace W₁]
  {ψ : W₀ → S} {U'' : Roster P (Place χ)}

variable {l : List S} {Γ : GM19.Painting S} {hf : IsFeature χ.Φ K}
  {d₀ : FrameData χ.Φ Γ K ψ} {q₀ : ColouredPainting χ → Prop}

variable {Kc : GM19.Drawing S}
open GMT.Paint.Pivot

variable {side : Set S} {ω' : List α} {c' : Set W₀}
  {lab : Set W₀ → Option α}

def SideCuts (rot : Pivot χ.Ω3) (C : Roster P (ColouredPainting χ))
    (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (n m : ℕ) (side : Set S) (ω : List α) :=
  ∀ {W : Type} [TopologicalSpace W] [T2Space W] [Nonempty W]
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m → Nonempty (W ≃ₜ S) → Function.Injective ψ →
    (∀ a ∈ χ.Φ.longSides, a ≠ side →
      (a ∩ range ψ) \ K.U = ∅ ∨ IsPathConnected ((a ∩ range ψ) \ K.U)) →
    ∀ (lab : Set W → Option α), (∀ R, ¬ψ '' R ⊆ side → lab R = none) →
    (∀ R ∈ arcComponentsIn (bd W \ pullFrameV χ.Φ K ψ), ψ '' R ⊆ side →
      ∃ w ∈ ω, lab R = some w) →
    ∀ (x : ColouredPainting χ) (d : FrameData χ.Φ x.Γ K ψ), IsAnchored x.Γ K →
      pieces rot C M u₀ F m hf d (Slice.missing side ψ lab)

def labelFee (F : Fare) (n m : ℕ) := joinFee (parcelFee F n m) ((n+1)^((n+n)*m))
def borderFee (F : Fare) (n m : ℕ) := joinFee (labelFee F n m) (m*2^n)
def sideFee (F : Fare) (n m d : ℕ) := joinFee (borderFee F n m) d

-- Adapted from GraphMinor/GM19/Section11g.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

omit [T2Space Shat] in
theorem SideCuts.parcel [Nonempty α] (ih : SideCuts rot C M u₀ F k m side ω')
    (hF : IsFeature χ.Φ K) (size : K.V.ncard ≤ k)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (y : Y) (l : List S) (n : ℕ) (hl : l.length ≤ k) (hhom : Nonempty (connectedComponent y ≃ₜ S))
    (hinj : InjOn ψ (connectedComponent y))
    {lab : Set (connectedComponent y) → Option α}
    (hnone : ∀ R, ¬ (fun x : connectedComponent y ↦ ψ x.1) '' R ⊆ side → lab R = none)
    (hsome : ∀ R ∈ arcComponentsIn (bd (connectedComponent y) \ pullFrameV χ.Φ K (fun x : connectedComponent y ↦ ψ x.1)), (fun x : connectedComponent y ↦ ψ x.1) '' R ⊆ side →
      ∃ w ∈ ω', lab R = some w)
    (hkeep : ∀ s ∈ χ.Φ.longSides, s ≠ side → (s ∩ (ψ '' connectedComponent y)) \ K.U = ∅ ∨ IsPathConnected ((s ∩ (ψ '' connectedComponent y)) \ K.U))
    (b : CopyBound ψ m) :
    ReadyPlaces rot (cut K (fun x : connectedComponent y => ψ x.1) l n (kept C)
      (fun X => Slice.missing side (fun x : connectedComponent y => ψ x.1) lab X.P))
      M u₀ (parcelFee F k m) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l n X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  have sheet := b.uniform (connectedComponent y)
  refine price_part (hf := hF) (q₀ := Slice.missing side z lab) size hl ?_ D sheet ?_
  · exact fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)
  intro X h
  have hr : range (fun x : connectedComponent y ↦ ψ x.1) = ψ '' connectedComponent y := by
    ext z
    simp
  exact ih K z hF size sheet hhom (fun a b hab => Subtype.ext (hinj a.2 b.2 hab))
    (fun _ i n => by rw [hr]; exact hkeep _ i n) lab hnone hsome X.P (D X h) h.anchored

end PaintCost
#print axioms PaintCost.SideCuts.parcel

end
end SCG.Hardy
