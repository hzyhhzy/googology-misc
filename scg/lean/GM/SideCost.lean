import GM.Slice
import GM.SideDrop
import GraphMinor.GM19.FreeFrame

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S] {S' : Type} [TopologicalSpace S']
  [T2Space S'] {K : GM19.Drawing S} {ψ : S' → S} {Γ : GM19.Painting S}
  {a₀ : α} {D₀ : FrameData χ.Φ Γ K ψ} {hF : IsFeature χ.Φ K} {flip : Set S' → Bool}

open Topology GM11
variable {X Y : Place χ} {l : List S} {n : ℕ}
namespace Slice

variable {side : Set S} {lab : Set S' → Option α}
-- Adapted from GraphMinor/GM19/SideScheme.lean (restrictSides_isRefinement).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem away (t : (fragScheme χ a₀ D₀ hF flip).Φ.longSides) :
    ψ '' t.val ⊆ ((old t).val ∩ range ψ) \ K.U := by
  have hsub : ψ '' t.val ⊆ (old t).val := (origin t).choose_spec
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨⟨hsub (mem_image_of_mem _ hx),mem_range_self x⟩,fun k => ?_⟩
  have hb : ψ x ∈ bd S := ((old t).2.1.2.1 (hsub (mem_image_of_mem _ hx))).1
  exact (t.2.1.2.1 hx).2 (Or.inr (D₀.K_bd ⟨k,hb⟩))

theorem unique (hinj : Function.Injective ψ)
    (hkeep : ∀ s ∈ χ.Φ.longSides, s ≠ side →
      (s ∩ range ψ) \ K.U = ∅ ∨ IsPathConnected ((s ∩ range ψ) \ K.U))
    (t z : (fragScheme χ a₀ D₀ hF flip).Φ.longSides)
    (e : old t = old z) (n : (old t).val ≠ side) : t = z := by
  have a := away t
  have b := away z
  rw [← e] at b
  obtain ⟨x,hx⟩ := t.2.1.1
  rcases hkeep _ (old t).2 n with u|p
  · have w := a (mem_image_of_mem _ hx)
    rw [u] at w
    exact w.elim
  have : Nonempty S' := ⟨x⟩
  refine Subtype.ext (D₀.side_eq_of_isPathConnected hinj p (fun _ h ↦ h.1.2)
    (fun _ h ↦ ((old t).2.1.2.1 h.1.1).1) ?_ t.2.1 z.2.1 a b)
  refine disjoint_left.2 fun v h hv ↦ ?_
  rcases hv with k|k
  · exact ((old t).2.1.2.1 h.1.1).2 k
  exact h.2 (K.V_subset_U k)

def shortened (T : Palette P χ) (a₀ : α) (D₀ : FrameData χ.Φ Γ K ψ) (hF : IsFeature χ.Φ K)
    (flip : Set S' → Bool) (lab : Set S' → Option α) : Palette P (fragScheme χ a₀ D₀ hF flip) where
  main := T.main
  rim t := byLabel (T.rim (old t)) (χ.ΩS (old t).1).le (lab t.1)

theorem smaller (m : Account T d) (a₀ : α) (D₀ : FrameData χ.Φ Γ K ψ)
    (hF : IsFeature χ.Φ K) (flip : Set S' → Bool)
    (u : ∀ t, P.ext s t) (hinj : Function.Injective ψ)
    (hs : side ∈ χ.Φ.longSides)
    (hkeep : ∀ a ∈ χ.Φ.longSides, a ≠ side →
      (a ∩ range ψ) \ K.U = ∅ ∨ IsPathConnected ((a ∩ range ψ) \ K.U))
    (use : ∀ R ∈ arcComponentsIn (bd S' \ pullFrameV χ.Φ K ψ), ψ '' R ⊆ side →
      ∃ w, (T.rim ⟨side,hs⟩).on s w ∧ lab R = some w) :
    ∃ r : Account (shortened T a₀ D₀ hF flip lab) d, r.slots.value < m.slots.value := by
  let w := fragScheme χ a₀ D₀ hF flip
  have : Finite w.Φ.longSides := w.Φ.finite_longSides.to_subtype
  let o : w.Φ.longSides → χ.Φ.longSides := old
  have inj : ∀ x y, o x = o y → o x ≠ ⟨side,hs⟩ → x = y :=
    fun x y e z => unique hinj hkeep x y e (fun p => z (Subtype.ext p))
  have z : ∀ t, o t = ⟨side,hs⟩ → ∃ a, (T.rim (o t)).on s a ∧ lab t.val = some a := by
    intro t a
    rw [a]
    have p : ψ '' t.val ⊆ (o t).val := (origin t).choose_spec
    rw [a] at p
    exact use t.val t.2.1 p
  obtain ⟨L,v,e⟩ := m.slots.split_side (U := T.rim) (T := fun t => (χ.ΩS t.1).le)
    m.rim ⟨side,hs⟩ o u inj (fun t => lab t.1) z
  refine ⟨⟨m.main,L,fun t => ?_⟩,v⟩
  rw [same t]
  exact (e t).some

#print axioms smaller
end Slice

end Paint

end
end SCG.GMT
