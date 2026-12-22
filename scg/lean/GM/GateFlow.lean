import GM.PivotBoth
import GM.PivotPlaces

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.GM19 GraphMinor.GM19.TangleDatum
namespace Paint.Pivot.Gate
variable {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α : Type} {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}

-- Adapted from GraphMinor/GM19/Defs.lean (IsInflation, IsLinearInflation).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
structure Flow (Γ Γ' : GM19.Painting S) (σv : S → Set S) (σe : Set S → Set S) : Prop where
  edge_mem : ∀ e ∈ Γ.E, σe e ∈ Γ'.E
  edge_size : ∀ e ∈ Γ.E, (tilde (σe e)).ncard = (tilde e).ncard
  edge_injOn : InjOn σe Γ.E
  vertex_nonempty : ∀ v ∈ Γ.V, (σv v).Nonempty
  vertex_subset : ∀ v ∈ Γ.V, σv v ⊆ Γ'.V
  vertex_connected : ∀ v ∈ Γ.V, (Γ'.skAdj.induce (σv v)).Preconnected
  vertex_disjoint : ∀ v₁ ∈ Γ.V, ∀ v₂ ∈ Γ.V, v₁ ≠ v₂ → Disjoint (σv v₁) (σv v₂)
  ends : ∀ e ∈ Γ.E, Painting.IsBorder e → ∀ (i : ℕ) (hi : i < (Γ.γ e).length) (hi' : i < (Γ'.γ (σe e)).length),
    (Γ'.γ (σe e))[i] ∈ σv (Γ.γ e)[i]
  borders_iff : ∀ e ∈ Γ.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty ↔ (σe e ∩ Θ).Nonempty
  border_edge : ∀ e' ∈ Γ'.E, Painting.IsBorder e' → e' ∉ σe '' Γ.E →
    ∃ v ∈ Γ.V, tilde e' ⊆ σv v

variable {x y : ColouredPainting χ} {rot : Pivot χ.Ω3} {t : Set S → Spin}
  {σv : S → Set S} {σe : Set S → Set S}

omit [T2Space S] in
theorem flow (h : IsColouredLinearInflation χ (rot.rep t x) y σv σe) :
    Flow x.Γ y.Γ σv σe := by
  let z := h.isLinear
  refine ⟨z.edge_mem,z.edge_size,z.edge_injOn,z.vertex_nonempty,z.vertex_subset,
    z.vertex_connected,z.vertex_disjoint,?_,z.borders_iff,z.border_edge⟩
  intro e m b
  have a := z.ends e m
  rw [γ,skip _ (x.Γ.border_edge _ m b).1,Motion.word_one] at a
  exact a

#print axioms flow

end Paint.Pivot.Gate

end
end SCG.GMT
