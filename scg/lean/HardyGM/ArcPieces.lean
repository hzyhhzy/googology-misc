import HardyGM.ArcDelta
import HardyGM.RepRepair
import HardyGM.LowPrice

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
def ShortLocal (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare)
    (n m : ℕ) :=
  ∀ {W W' : Type} [TopologicalSpace W] [T2Space W] [Nonempty W] [TopologicalSpace W']
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m →
    ∀ (p : within K (available C))
      (d : ∀ x : within K (available C), FrameData χ.Φ x.val.Γ K ψ)
      (a : ∀ x : within K (available C), IsAnchored x.val.Γ K)
      (a₀ : α) (flip : Set W → Bool),
      IsPaperFlip χ.Φ K ψ (d p).pull.frag.isSurface flip →
      ∀ cap' : IsCappedSurface W W', smaller cap cap' → numCuffs W ≤ 4*numCuffs S+8 →
      ∃ B : Roster P (ColouredPainting (fragScheme χ a₀ (d p) hf flip)),
        (∀ x : within K (available C), ∀ t z L s, ((kept C).part t z L).on s x.val →
          (B.part t (sliceSize K.V.ncard m z) L).on s
            (fragPainting (d p) hf flip x.val (d x) (a x))) ∧
        Check (kept B) (Pivot.flex (χ := fragScheme χ a₀ (d p) hf flip) rot) M u₀ F
def NarrowCuts (cap : IsCappedSurface S Shat) (rot : Pivot χ.Ω3)
    (C : Roster P (ColouredPainting χ)) (M : P.Pt → ℕ) (u₀ : Credit) (F : Fare) (n m : ℕ) :=
  ∀ {W W' : Type} [TopologicalSpace W] [T2Space W] [Nonempty W] [TopologicalSpace W']
    (K : GM19.Drawing S) (ψ : W → S) (hf : IsFeature χ.Φ K),
    K.V.ncard ≤ n → SheetBound ψ m →
    ∀ {Γ : GM19.Painting S} (d : FrameData χ.Φ Γ K ψ)
      (cap' : IsCappedSurface W W'), smaller cap cap' → numCuffs W ≤ 4*numCuffs S+8 →
      pieces rot C M u₀ F m hf d (fun _ => True)

omit [T2Space Shat] in
theorem NarrowCuts.local (h : NarrowCuts cap rot C M u₀ F n m) :
    ShortLocal cap rot C M u₀ F n m := by
  intro W W' _ _ _ _ K ψ hf k b p d a a₀ flip v cap' g c
  obtain ⟨B,i,w⟩ := h K ψ hf k b (d p) cap' g c a₀ flip v
  exact ⟨B,fun x => i _ (d x) (a x) trivial,w⟩

-- Adapted from GraphMinor/GM19/Section10f.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

omit [T2Space Shat] in
theorem NarrowCuts.parcel [Nonempty α] (ih : NarrowCuts cap rot C M u₀ F n m)
    (hF : IsFeature χ.Φ K) (size : K.V.ncard ≤ n)
    (hlines : ∀ e ∈ arcComponentsIn (K.U \ K.V), ∃ u v, u ≠ v ∧ closure e ∩ K.V = {u, v} ∧ IsLineWithEnds (closure e) u v)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] {ψ : Y → S} (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) (hsheet : HasSheets ψ K)
    (b : CopyBound ψ m) (y : Y) (l : List S) (hl : l.length ≤ n) (u : ℕ)
    (g : ∀ {S' : Type} [TopologicalSpace S'] (cap' : IsCappedSurface (connectedComponent y) S'),
      smaller cap cap') (δ : numCuffs (connectedComponent y) ≤ 4*numCuffs S+8) :
    ReadyPlaces rot (cut K (fun x : connectedComponent y => ψ x.1) l u (kept C) (fun _ => True))
      M u₀ (parcelFee F n m) := by
  have : Nonempty (connectedComponent y) := ⟨⟨y, mem_connectedComponent⟩⟩
  have := χ.connected
  let z : connectedComponent y → S := fun x => ψ x.1
  let D : ∀ X : Place χ, IsCutPlace χ K z l u X → FrameData χ.Φ X.P.Γ K z :=
    fun X hX ↦ frameData_of_cut χ.isSurface X.P.fits hX.inter hlines hY hψ hsheet y
  have sheet := b.uniform (connectedComponent y)
  refine price_part (hf := hF) (q₀ := fun _ => True) size hl ?_ D sheet ?_
  · exact fun a b hab hoff ↦ Subtype.ext (hψ.2.2.1 hoff (fun h ↦ hoff (hab ▸ h)) hab)
  intro X h
  have hfrag := (D X h).pull.frag
  obtain ⟨Shat₁,t₁,⟨cap₁⟩⟩ := exists_cappedSurface _ _ hfrag.isSurface hfrag.connected rfl
  exact ih K z hF size sheet (D X h) cap₁ (g cap₁) δ


end PaintCost
#print axioms PaintCost.NarrowCuts.parcel

end
end SCG.Hardy
