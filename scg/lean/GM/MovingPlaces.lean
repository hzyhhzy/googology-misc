import GM.ArmMatch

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

variable {n : ℕ} {πL : Place χ → List S} {X Y : Place χ}
  {x y : Labelled χ β}
open Topology
-- Adapted from GraphMinor/GM19/Section9e.lean (theorem_9_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

variable [T2Space S] {f₁ f₂ : S ≃ₜ S}

def moves (L : Family P (Place χ)) : Family P (Place χ) where
  on s Y := ∃ X, L.on s X ∧ ∃ f, IsPlaceHomeoImage X Y f
  grow := by
    rintro _ _ _ e ⟨X,u,k⟩
    exact ⟨X,L.grow e u,k⟩

def moved (x : Labelled χ β) (X : Place χ) (f : S ≃ₜ S)
    (h : IsPlaceHomeoImage X x.place f) : Labelled χ β :=
  ⟨X,fun A => x.label (h.2.2.2.2.choose A)⟩

theorem moved_back (hx : IsPlaceHomeoImage X x.place f₁) (hy : IsPlaceHomeoImage Y y.place f₂)
    (u : outline Ω (moved x X f₁ hx) (moved y Y f₂ hy)) : outline Ω x y := by
  have Im₁ := hx.coloured
  have Im₂ := hy.coloured
  let g₁ := hx.2.2.2.2.choose
  let g₂ := hy.2.2.2.2.choose
  have b₁ := hx.2.2.2.2.choose_spec.1
  have b₂ := hy.2.2.2.2.choose_spec.1
  have a₁ := hx.2.2.2.2.choose_spec.2
  have a₂ := hy.2.2.2.2.choose_spec.2
  have v₁ := IsPlaceHomeoImage.M_V Im₁.V b₁ fun A hA ↦ (a₁ A hA).2.2.1
  have e₁ := IsPlaceHomeoImage.M_E Im₁.E_eq b₁ fun A hA ↦ (a₁ A hA).2.2.2.1
  have e₂ := IsPlaceHomeoImage.M_E Im₂.E_eq b₂ fun A hA ↦ (a₂ A hA).2.2.2.1
  unfold outline moved at u
  dsimp only at u
  obtain ⟨τ, ⟨hmem, hinj, σv, σe, hσ, hEM, hπ, hcap, hcol⟩, hle⟩ := u
  let τ' : Arm x.place.P.Γ → Arm y.place.P.Γ := fun B ↦
    if hB : ∃ A ∈ X.L.arms, g₁ A = B then g₂ (τ hB.choose) else Arm.top _
  have hτ' : ∀ A ∈ X.L.arms, τ' (g₁ A) = g₂ (τ A) := by
    intro A hA
    have hex : ∃ A' ∈ X.L.arms, g₁ A' = g₁ A := ⟨A, hA, rfl⟩
    have hch := hex.choose_spec
    have heq : hex.choose = A := (b₁).injOn hch.1 hA hch.2
    simp only [τ', dite_eq_left hex, heq]
  have hsurj : ∀ B ∈ x.place.L.arms, ∃ A ∈ X.L.arms, g₁ A = B := fun B hB ↦ (b₁).surjOn hB
  refine ⟨τ', ⟨?_, ?_, imgV (f₁) (f₂) σv, imgE (f₁) (f₂) σe,
    IsSubInflationIn.image (Im₁) (Im₂) (v₁) (e₁) hσ, ?_, fun B hB ↦ ?_, ?_, ?_⟩, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := hsurj B hB
    rw [hτ' A hA]
    exact (b₂).mapsTo (hmem A hA)
  · intro B hB B' hB' heq
    obtain ⟨A, hA, rfl⟩ := hsurj B hB
    obtain ⟨A', hA', rfl⟩ := hsurj B' hB'
    rw [hτ' A hA, hτ' A' hA'] at heq
    rw [hinj hA hA' ((b₂).injOn (hmem A hA) (hmem A' hA') heq)]
  · intro e he
    rw [e₁] at he
    obtain ⟨c, hc, rfl⟩ := he
    simp only
    rw [imgE_image, e₂]
    exact mem_image_of_mem _ (hEM c hc)
  · obtain ⟨A, hA, rfl⟩ := hsurj B hB
    rw [hτ' A hA]
    dsimp only [g₁,g₂]
    have h₁ := (a₁ A hA).2.2.2.2
    have h₂ := (a₂ _ (hmem A hA)).2.2.2.2
    refine ⟨by simp [h₁, h₂, (hπ A hA).1], fun s hs hs' ↦ ?_⟩
    simp only [h₁, h₂, List.length_map] at hs hs' ⊢
    simp only [List.getElem_map]
    rw [imgV_image]
    exact mem_image_of_mem _ ((hπ A hA).2 s hs hs')
  · intro B hB v hv
    obtain ⟨A, hA, rfl⟩ := hsurj B hB
    rw [v₁] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    rw [hτ' A hA, imgV_image]
    have hVeq : (g₂ (τ A)).V = f₂ '' (τ A).V := (a₂ _ (hmem A hA)).1
    rw [hVeq, ← image_inter (f₂).injective, ncard_image_of_injective _ (f₂).injective]
    exact hcap A hA v₀ hv₀
  · intro e he
    rw [e₁] at he
    obtain ⟨c, hc, rfl⟩ := he
    have hcE : c ∈ X.P.Γ.E := X.L.M_le.edgeSet_subset hc
    simp only
    rw [imgE_image, (Im₁).φ c hcE, (Im₂).φ _ (hσ.edge_mem c hc)]
    exact hcol c hc
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := hsurj B hB
    rw [hτ' A hA]
    exact hle A hA

theorem Good.moves (h : Good b0 L) : Good b0 (Paint.moves L) := by
  refine ⟨IsWellBehavedPlaces.mono (theorem_9_4_proof h.static) ?_,?_⟩
  · rintro _ ⟨s,X,e,k⟩
    exact ⟨X,⟨s,e⟩,k⟩
  intro k Q f β Ω Z z
  refine (h.cost f Ω Z z).represent (fun x t => ∃ X g, ∃ e : IsPlaceHomeoImage X x.place g,
    t = moved x X g e) ?_ ?_
  · rintro s x ⟨⟨X,d,g,e⟩,p⟩
    exact ⟨moved x X g e,⟨d,fun A u => p (e.2.2.2.2.choose A) (e.2.2.2.2.choose_spec.1.mapsTo u)⟩,X,g,e,rfl⟩
  rintro x y _ _ ⟨X,a,e,rfl⟩ ⟨Y,b,r,rfl⟩ t
  exact moved_back e r t

#print axioms Good.moves

end Paint

end
end SCG.GMT
