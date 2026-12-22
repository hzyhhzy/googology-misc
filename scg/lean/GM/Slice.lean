import GM.Palette
import GraphMinor.GM19.Section5m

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

namespace Slice

theorem origin (t : (fragScheme χ a₀ D₀ hF flip).Φ.longSides) :
    ∃ u : χ.Φ.longSides, ψ '' t.val ⊆ u.val := by
  obtain ⟨u,v,w⟩ := t.2.2
  exact ⟨⟨u,v⟩,w⟩

def old (t : (fragScheme χ a₀ D₀ hF flip).Φ.longSides) : χ.Φ.longSides :=
  (origin t).choose

def palette (T : Palette P χ) (a₀ : α) (D₀ : FrameData χ.Φ Γ K ψ) (hF : IsFeature χ.Φ K)
    (flip : Set S' → Bool) : Palette P (fragScheme χ a₀ D₀ hF flip) :=
  ⟨T.main,fun t => T.rim (old t)⟩

theorem same (t : (fragScheme χ a₀ D₀ hF flip).Φ.longSides) :
    (fragScheme χ a₀ D₀ hF flip).ΩS t.1 = χ.ΩS (old t).1 :=
  fragScheme_ΩS t.property.1.1 (old t).2.1 (origin t).choose_spec

def account (m : Account T d) (a₀ : α) (D₀ : FrameData χ.Φ Γ K ψ) (hF : IsFeature χ.Φ K)
    (flip : Set S' → Bool) : Account (palette T a₀ D₀ hF flip) d := by
  let χ' := fragScheme χ a₀ D₀ hF flip
  let _ := χ'.Φ.finite_longSides.fintype
  let L := Slots.start (I := χ'.Φ.longSides) P (fun t => m.slots.cost (old t))
    (fun t => m.slots.valid _ (m.slots.mem (old t)))
  refine ⟨m.main,L,fun t => ?_⟩
  rw [same t]
  exact m.rim (old t)

-- Adapted from GraphMinor/GM19/Section5m.lean (fragPainting).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

variable [Nonempty S']

theorem allowed (v : T.Allows s x)
    (D : FrameData χ.Φ x.Γ K ψ) (hA : IsAnchored x.Γ K) :
    (palette T a₀ D₀ hF flip).Allows s (fragPainting D₀ hF flip x D hA) := by
  refine ⟨?_,?_,?_⟩
  · intro e₁ he₁ hi h2
    obtain ⟨e, he, hb, hne, rfl⟩ := D.exists_lift_of_internal flip he₁ hi
    have hsub := D.pull.subset_R he hb hne
    have hsur : ψ '' (ψ ⁻¹' e) = e := image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    change T.main.on s (.inl (fragφ x ψ a₀ (ψ ⁻¹' e)))
    rw [fragφ_eq (hsur.symm ▸ he), hsur]
    refine v.two e he (disjoint_left.mpr fun x hx hxb ↦ hb ⟨x, hx, hxb⟩) ?_
    rw [← D.pull.ncard_tilde he hsub]
    exact h2
  · intro e₁ he₁ hi h3
    obtain ⟨e, he, hb, hne, rfl⟩ := D.exists_lift_of_internal flip he₁ hi
    have hsub := D.pull.subset_R he hb hne
    have hsur : ψ '' (ψ ⁻¹' e) = e := image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
    change T.main.on s (.inr (fragφ x ψ a₀ (ψ ⁻¹' e)))
    rw [fragφ_eq (hsur.symm ▸ he), hsur]
    refine v.three e he (disjoint_left.mpr fun x hx hxb ↦ hb ⟨x, hx, hxb⟩) ?_
    rw [← D.pull.ncard_tilde he hsub]
    exact h3
  intro e₁ he₁ t hbs
  have ha := D.mem_arcs_of_border flip he₁ hbs.1
  obtain ⟨y,hy⟩ := ha.1
  have hs := (old t).2.1
  have hsub : ψ '' t.1 ⊆ (old t).1 := (origin t).choose_spec
  have hyb : ψ y ∈ bd S := (hs.2.1 (hsub (mem_image_of_mem ψ (hbs.2 hy)))).1
  obtain ⟨hE, -⟩ := D.pull.image_border_edge ha hy hyb
  change (T.rim (old t)).on s (fragφ x ψ a₀ e₁)
  rw [fragφ_eq hE]
  exact v.long _ hE (old t) ⟨⟨ψ y, mem_image_of_mem ψ hy, hyb⟩, (image_mono hbs.2).trans hsub⟩

#print axioms account
#print axioms allowed
end Slice

end Paint

end
end SCG.GMT
