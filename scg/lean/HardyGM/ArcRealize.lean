import HardyGM.ArcSegments

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}


variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
-- Adapted from GraphMinor/GM19/FeatureLines.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.

/-- Ignore any subdivisions required for a painting. The topology of a
simple cut can be read from at most two interior arcs and the cuffs. -/
theorem Narrow.realize (hS : IsSurface S) [ConnectedSpace S] (a : Narrow F) :
    ∃ (m : ℕ) (b : Fin m → 𝕀 → S) (inner : Fin m → Prop),
      m ≤ 2*(cuffs S).ncard + 4 ∧ IsLineFamily b inner ∧
      F = ⋃ i ∈ {i | inner i}, range (b i) ∧
      ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (φ : Z → S)
        (ξ η : Fin m → ℝ → Z), IsSurface Z ∧ AbstractCut b inner φ ξ η := by
  obtain ⟨N,𝓔,hg₀,hNF,hE₀,c,d,hd₀⟩ := a.segments
  have hNs := hNF.trans ((hE₀.symm.le).trans (subset_union_right (s := bd S)))
  have hbdN : ∀ L ∈ 𝓔, L ∩ bd S ⊆ N := fun _ h _ e =>
    hd₀ ⟨hE₀ ▸ (subset_sUnion_of_mem h e.1),e.2⟩
  obtain ⟨V, E, hNV, hg, hV, hUU, h𝓔E, hcard, hnon, hcov⟩ :=
    counted_graph hS hg₀.fin hg₀.fine hg₀.edge hg₀.disj hbdN hNs
  have hbE : bd S ⊆ ⋃₀ E := hUU ▸ subset_union_left
  obtain ⟨V', E', 𝓕, hd, hVV, hEE⟩ := exists_dissection_graph hS hg hV hbE
  have hedge : ∀ e : E, ∃ a : 𝕀 → S, IsArcMap a ∧ range a = e.1 ∧ e.1 ∩ V = {a 0, a 1} := by
    rintro ⟨e, he⟩
    obtain ⟨u, v, -, hl, hi⟩ := hg.edge e he
    obtain ⟨a, ha, h1, h2, h3⟩ := hl.exists_arc
    exact ⟨a, ha, h1, by simp only [hi, h2, h3]⟩
  choose a ha har hai using hedge
  have : Finite E := hg.fine.to_subtype
  let eqv : Fin (Nat.card E) ≃ E := (Finite.equivFin E).symm
  let b : Fin (Nat.card E) → 𝕀 → S := fun i ↦ a (eqv i)
  let inner : Fin (Nat.card E) → Prop := fun i ↦ (eqv i).1 ∈ 𝓔
  have hb : ∀ i, IsArcMap (b i) := fun i ↦ ha _
  have hr : ∀ i, range (b i) = (eqv i).1 := fun i ↦ har _
  have hi : ∀ i, (eqv i).1 ∩ V = {b i 0, b i 1} := fun i ↦ hai _
  have hsurj : ∀ e ∈ E, ∃ i, (eqv i).1 = e := fun e he ↦ ⟨eqv.symm ⟨e, he⟩, by rw [Equiv.apply_symm_apply]⟩
  have hendm : ∀ i (t : 𝕀), b i t ∈ V → t = 0 ∨ t = 1 := fun i t ht ↦ by
    have h1 : b i t ∈ (eqv i).1 ∩ V := ⟨hr i ▸ mem_range_self t, ht⟩
    rw [hi] at h1
    rcases h1 with h1 | h1
    · exact .inl ((hb i).2 h1)
    · exact .inr ((hb i).2 h1)
  have hfam : IsLineFamily b inner := by
    refine ⟨hb, ?_, ?_, ?_, ?_⟩
    · intro i j u v hu hv he
      rw [extI_of_mem _ hu, extI_of_mem _ hv] at he
      by_cases hij : i = j
      · subst hij
        exact .inl ⟨rfl, congrArg Subtype.val ((hb i).2 he)⟩
      · right
        have hne : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
        have hx : b i ⟨u, hu⟩ ∈ V := hg.disj _ (eqv i).2 _ (eqv j).2 hne
          ⟨hr i ▸ mem_range_self _, by rw [he]; exact hr j ▸ mem_range_self _⟩
        have hx' : b j ⟨v, hv⟩ ∈ V := he ▸ hx
        refine ⟨?_, ?_⟩
        · rcases hendm i _ hx with h | h
          · exact .inl (congrArg Subtype.val h)
          · exact .inr (congrArg Subtype.val h)
        · rcases hendm j _ hx' with h | h
          · exact .inl (congrArg Subtype.val h)
          · exact .inr (congrArg Subtype.val h)
    · intro i hin u hu hbd
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
      rw [extI_of_mem _ hu'] at hbd
      have hx : b i ⟨u, hu'⟩ ∈ V := hNV (hbdN _ hin ⟨hr i ▸ mem_range_self _, hbd⟩)
      rcases hendm i _ hx with h | h
      · exact hu.1.ne' (congrArg Subtype.val h)
      · exact hu.2.ne (congrArg Subtype.val h)
    · intro i hin u hu
      rw [extI_of_mem _ hu]
      exact hnon _ (eqv i).2 hin (hr i ▸ mem_range_self _)
    · intro x hx
      obtain ⟨e, he, hxe⟩ := hbE hx
      obtain ⟨i, rfl⟩ := hsurj e he
      exact ⟨i, hr i ▸ hxe⟩
  have hbound : Nat.card E ≤ 2*(cuffs S).ncard+4 := by
    rw [Nat.card_coe_set_eq]
    omega
  have hends : ∀ i, b i 0 ∈ V' ∧ b i 1 ∈ V' := by
    intro i
    have h0 : b i 0 ∈ (eqv i).1 ∩ V := hi i ▸ .inl rfl
    have h1 : b i 1 ∈ (eqv i).1 ∩ V := hi i ▸ .inr rfl
    exact ⟨hVV h0.2, hVV h1.2⟩
  have hgr : ∀ i, range (b i) ⊆ gr V' E' := by
    intro i
    rw [hr]
    exact (subset_sUnion_of_mem (eqv i).2).trans hEE
  refine ⟨_,b,inner,hbound,hfam,?_,exists_abstractCut hS hfam hd hends hgr⟩
  rw [← hE₀]
  apply Subset.antisymm
  · rintro x ⟨L,hL,hxL⟩
    obtain ⟨i,hie⟩ := hsurj L (h𝓔E hL)
    refine mem_biUnion (show i ∈ {i | inner i} from ?_) (by rw [hr,hie]; exact hxL)
    show (eqv i).1 ∈ 𝓔
    rwa [hie]
  refine iUnion₂_subset fun i hin => ?_
  rw [hr]
  exact subset_sUnion_of_mem hin

end Rates.Features
#print axioms Rates.Features.Narrow.realize

end
end SCG.Hardy
