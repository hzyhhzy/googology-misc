import GM.ArmMatch
import GM.Slice
import GraphMinor.GM19.Section10c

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
-- Adapted from GraphMinor/GM19/Section10c.lean (wellBehaved_of_fragment).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

variable [Nonempty S']

theorem from_fragment (hoff : ∀ x y : S', ψ x = ψ y → ψ x ∉ K.U → x = y)
    (hD : ∀ X : Place χ, IsCutPlace χ K ψ l n X → FrameData χ.Φ X.P.Γ K ψ)
    (hi : IsCutPlace χ K ψ l n X) (hj : IsCutPlace χ K ψ l n Y)
    (hflip : IsPaperFlip χ.Φ K ψ D₀.pull.frag.isSurface flip)
    (p : linear (fragPainting (a₀ := a₀) D₀ hF flip X.P (hD _ hi) hi.anchored)
      (fragPainting D₀ hF flip Y.P (hD _ hj) hj.anchored)) : SubMatch (fun _ => l) X Y := by
  obtain ⟨σv₀,σe₀,hσ⟩ := p
  have hV : ∀ v ∈ K.V, v ∈ X.P.Γ.V ↔ v ∈ Y.P.Γ.V := fun v hv ↦ by
    constructor
    · exact fun d' ↦ ((hj.roots v).1 ((hi.roots v).2 ⟨hv, d'⟩)).2
    · exact fun d' ↦ ((hi.roots v).1 ((hj.roots v).2 ⟨hv, d'⟩)).2
  have G₀ := fragInflation hσ hflip hV
  let Y' : Unit → Type := fun _ ↦ S'
  let ψ' : ∀ t, Y' t → S := fun _ ↦ ψ
  let G : ∀ t : Unit, FragInflation (ψ := ψ' t) (hD _ hi) (hD _ hj) hF flip σv₀ σe₀ := fun _ ↦ G₀
  have hC : IsOneOff K ψ' := ⟨fun t t' x x' hxx hK ↦ by
    cases t; cases t'
    exact congrArg (Sigma.mk ()) (hoff x x' hxx hK)⟩
  let σv : S → Set S := glueV ψ' fun _ ↦ σv₀
  let σe : Set S → Set S := glueE ψ' fun _ ↦ σe₀
  have hEe : ∀ {e}, e ∈ X.L.M.edgeSet → e ∈ X.P.Γ.E ∧ e ⊆ range ψ := fun {e} he ↦ by
    rw [hi.M_E] at he
    exact he
  have hne : ∀ {e}, e ∈ X.L.M.edgeSet → (ψ ⁻¹' e).Nonempty := fun {e} he ↦ by
    obtain ⟨x, hx⟩ := (hEe he).1.1
    obtain ⟨y, rfl⟩ := (hEe he).2 hx
    exact ⟨y, hx⟩
  have hV' : ∀ {v}, v ∈ X.L.M.vertexSet → v ∈ X.P.Γ.V ∧ v ∈ range ψ := fun {v} hv ↦ by
    rw [hi.M_V] at hv
    exact hv
  have hσeq : ∀ {e} (he : e ∈ X.L.M.edgeSet), σe e = ψ '' σe₀ (ψ ⁻¹' e) := fun {e} he ↦
    glueE_eq G hC (t := ()) (hEe he).1 (hne he)
  have hmemV : ∀ {v x}, x ∈ σv v → x ∈ range ψ := fun {v x} hx ↦ by
    obtain ⟨t, hu⟩ := mem_iUnion.mp hx
    obtain ⟨y, -, z, -, rfl⟩ := mem_iUnion₂.mp hu
    exact mem_range_self z
  have hmain := fun {e} (he : e ∈ X.L.M.edgeSet) ↦ G₀.edge_main (hEe he).1 (hne he)
  refine ⟨σv, σe, ⟨X.L.M_le, fun e he ↦ ?_, fun e he ↦ ?_, fun e he e' he' heq ↦ ?_, fun v hv ↦ ?_,
    fun v hv z hz ↦ ?_, fun v hv ↦ ?_, fun v₁ hv₁ v₂ hv₂ hne' ↦ ?_, fun e he k hk hk' ↦ ?_⟩, fun v hv z hz ↦ ?_,
    fun e he ↦ ⟨?_, ?_⟩, rfl, fun k h₁ h₂ ↦ ?_⟩
  · rw [hσeq he]
    exact (hmain he).2.2.1
  · rw [hσeq he]
    exact (hmain he).2.2.2.2.1
  · have heq' := heq
    rw [hσeq he, hσeq he'] at heq'
    obtain ⟨hsur, hE₁, hE', hpre, -⟩ := hmain he
    obtain ⟨hsur', hE₁', -, hpre', -⟩ := hmain he'
    have hf : σe₀ (ψ ⁻¹' e) = σe₀ (ψ ⁻¹' e') := by rw [← hpre, ← hpre', heq']
    rw [← hsur, G₀.inflation.edge_injOn hE₁ hE₁' hf, hsur']
  · obtain ⟨hvΓ, y, rfl⟩ := hV' hv
    obtain ⟨x, hx⟩ := G₀.inflation.vertex_nonempty y (Or.inl hvΓ)
    exact ⟨ψ x, mem_iUnion.mpr ⟨(), mem_iUnion₂.mpr ⟨y, rfl, mem_image_of_mem _ hx⟩⟩⟩
  · obtain ⟨t, hu⟩ := mem_iUnion.mp hz
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_iUnion₂.mp hu
    have hy₀ : ψ y = v := hy
    exact piece_subset G hC (t := ()) (hy₀ ▸ (hV' hv).1) hx
  · exact glue_connected G hC (hV' hv).1
  · exact glue_disjoint G hC (hV' hv₁).1 (hV' hv₂).1 hne'
  · obtain ⟨-, hE₁, -, -, -, hm', hm, -⟩ := hmain he
    have heq := hσeq he
    have hi₁ : k < ((hD _ hi).paint flip |>.γ (ψ ⁻¹' e)).length := by
      rw [← List.length_map (f := ψ), hm]
      exact hk
    have hi₂ : k < ((hD _ hj).paint flip |>.γ (σe₀ (ψ ⁻¹' e))).length := by
      rw [← List.length_map (f := ψ), hm', ← heq]
      exact hk'
    have hx := G₀.inflation.ends _ hE₁ k hi₁ hi₂
    have e₁ : (X.P.Γ.γ e)[k] = ψ ((hD _ hi).paint flip |>.γ (ψ ⁻¹' e))[k] := by
      simp only [← hm, List.getElem_map]
    have e₂ : (Y.P.Γ.γ (σe e))[k] = ψ ((hD _ hj).paint flip |>.γ (σe₀ (ψ ⁻¹' e)))[k] := by
      simp only [heq, ← hm', List.getElem_map]
    rw [e₁, e₂]
    exact mem_iUnion.mpr ⟨(), mem_iUnion₂.mpr ⟨_, rfl, mem_image_of_mem _ hx⟩⟩
  · rw [hj.M_V]
    obtain ⟨t, hu⟩ := mem_iUnion.mp hz
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_iUnion₂.mp hu
    have hy₀ : ψ y = v := hy
    exact ⟨piece_subset G hC (t := ()) (hy₀ ▸ (hV' hv).1) hx, mem_range_self x⟩
  · rw [hj.M_E, hσeq he]
    refine ⟨(hmain he).2.2.1, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    exact mem_range_self x
  · rw [hσeq he]
    exact frag_le hσ G₀ (hEe he).1 (hne he)
  · change l[k] ∈ σv l[k]
    obtain ⟨y, hy⟩ := hi.roots_range _ (List.getElem_mem h₁)
    have hK : l[k] ∈ K.V := ((hi.roots _).1 (List.getElem_mem h₁)).1
    have hf : y ∈ pullFrameV χ.Φ K ψ := Or.inr (hy ▸ hK)
    exact mem_iUnion.mpr ⟨(), mem_iUnion₂.mpr ⟨y, hy, y, G₀.mem_frame hf, hy⟩⟩

#print axioms from_fragment

end Slice

end Paint

end
end SCG.GMT
