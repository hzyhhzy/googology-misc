import HardyGM.Projects

namespace SCG.Hardy
open scoped Classical
noncomputable section


open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT SCG.GMT.Motion
namespace Costs
variable {α β Ω Ω' I : Type} [Preorder Ω] [Preorder Ω'] {ι : Ω ↪o Ω'}

-- Adapted from GraphMinor/GM18/Section6Part1.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- The structural part of GM.OrbitRoot, with the edge and size
-- certificates kept for subsequent estimates.
theorem detached (B : Motion Ω') (P P' : I → PartialPatchwork Ω α β)
    (Q' : I → Patchwork Ω' α β) (hrooting : ∀ i, IsRooting (P i) (P' i))
    (hcomp' : ∀ i, IsCompletion ι (P' i) (Q' i)) :
    ∃ Q : I → Patchwork (DisjointUnionQuasiOrder Ω' PUnit.{1}) α β,
      (∀ i, IsCompletion (ι.trans (DisjointUnionQuasiOrder.inlEmb Ω' PUnit.{1})) (P i) (Q i)) ∧
      (∀ i, (Q i).G.vertexSet = (Q' i).G.vertexSet ∧
        (Q i).G.edgeSet.ncard ≤ (Q' i).G.edgeSet.ncard+1) ∧
      (∀ i, ∀ e ∈ (Q i).G.edgeSet, (Q i).φ e = Sum.inr PUnit.unit ∨
        (e ∈ (Q' i).G.edgeSet ∧ (Q i).φ e = Sum.inl ((Q' i).φ e))) ∧
      ∀ i j, (B.plus PUnit.{1}).flex (Q i) (Q j) → B.flex (Q' i) (Q' j) := by
  let UnitType := PUnit.{1}
  let Ω'' := DisjointUnionQuasiOrder Ω' UnitType
  let ι'' := ι.trans (DisjointUnionQuasiOrder.inlEmb Ω' UnitType)
  choose hrootless e he_dom he_φ hle hdel hroots hrestr using hrooting
  let Q : I → GM04.Patchwork Ω'' α β := fun i ↦
    { G := (P i).G
      dom := (P i).dom
      μ := (P i).μ
      Δ := (P i).Δ
      φ := fun x ↦ if x = e i then Sum.inr PUnit.unit else Sum.inl ((Q' i).φ x)
      dom_subset := (P i).dom_subset
      μ_nodup := (P i).μ_nodup
      μ_set := (P i).μ_set
      Δ_verts := (P i).Δ_verts
      Δ_free := (P i).Δ_free }
  have hQ_comp : ∀ i, IsCompletion ι'' (P i) (Q i) := by
    intro i
    refine ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    intro x hx ω hx_φ
    have hx_ne : x ≠ e i := by
      rintro rfl
      rw [he_φ i] at hx_φ
      exact WithBot.coe_ne_bot hx_φ.symm
    have hx_P' : x ∈ (P' i).G.edgeSet := by
      rw [hdel i]
      exact ⟨hx, hx_ne⟩
    have hx_φ' : (P' i).φ x = (ω : WithBot Ω) := by
      rw [hrestr i]
      exact hx_φ
    have hQ'_φ : (Q' i).φ x = ι ω := (hcomp' i).φ_eq hx_P' hx_φ'
    change (if x = e i then Sum.inr PUnit.unit else Sum.inl ((Q' i).φ x)) = Sum.inl (ι ω)
    rw [ite_eq_right hx_ne, hQ'_φ]

  refine ⟨Q,hQ_comp,?_,?_,?_⟩
  · intro i
    rw [(hcomp' i).G_eq]
    refine ⟨?_,?_⟩
    · change (P i).G.vertexSet = (P' i).G.toHypergraph.vertexSet
      rw [hdel i]
      rfl
    have sub : (Q i).G.edgeSet ⊆ (P' i).G.edgeSet ∪ {e i} := by
      intro x hx
      by_cases h : x = e i
      · exact .inr h
      left
      rw [hdel i]
      exact ⟨hx,h⟩
    exact (Set.ncard_le_ncard sub ((P' i).G.edgeSet_finite.union (Set.finite_singleton _))).trans
      ((Set.ncard_union_le ..).trans_eq (by rw [Set.ncard_singleton]))
  · intro i x hx
    by_cases h : x = e i
    · exact .inl (ite_eq_left h)
    refine .inr ⟨?_,ite_eq_right h⟩
    rw [(hcomp' i).G_eq,hdel i]
    exact ⟨hx,h⟩
  rintro i j ⟨t,ηv,ηe,hexp,H,hH_real,hH_comp⟩
  refine ⟨t,?_⟩
  let U := (B.plus UnitType).roll t (Q i)
  let V := B.roll t (Q' i)
  change Simulated V (Q' j)
  have hh (x : β) : U.φ x =
      if x = e i then Sum.inr PUnit.unit else Sum.inl (V.φ x) := by
    change (B.left UnitType).act (t x)
      (if x = e i then Sum.inr PUnit.unit else Sum.inl ((Q' i).φ x)) = _
    split_ifs <;> rfl
  have rt : U.μ (e i) = (Q i).μ (e i) := by
    refine fixed_μ _ _ _ ?_
    change ¬ (B.left UnitType).active (if e i = e i then Sum.inr PUnit.unit
      else Sum.inl ((Q' i).φ (e i)))
    rw [ite_eq_left rfl]
    exact id
  have hei_edge : e i ∈ (Q i).G.edgeSet := (P i).dom_subset (he_dom i)
  have hη_ei_eq : ηe (e i) = e j := by
    have hφ_le := hexp.φ_le (e i) hei_edge
    change DisjointUnionLE (U.φ (e i))
      (if ηe (e i) = e j then Sum.inr PUnit.unit else Sum.inl ((Q' j).φ (ηe (e i)))) at hφ_le
    rw [hh,ite_eq_left rfl] at hφ_le
    by_cases hEq : ηe (e i) = e j
    · exact hEq
    · rw [ite_eq_right hEq] at hφ_le
      nomatch hφ_le
  have hV_eq : ∀ k, (Q' k).G.vertexSet = (Q k).G.vertexSet := by
    intro k
    rw [(hcomp' k).G_eq]
    change (P' k).G.toHypergraph.vertexSet = (P k).G.vertexSet
    rw [hdel k]
    rfl
  have hE_eq : ∀ k, (Q' k).G.edgeSet = (Q k).G.edgeSet \ {e k} := by
    intro k
    rw [(hcomp' k).G_eq]
    change (P' k).G.toHypergraph.edgeSet = (P k).G.edgeSet \ {e k}
    rw [hdel k]
    rfl
  have hdom_eq : ∀ k, (Q' k).dom = (Q k).dom ∩ (Q' k).G.edgeSet := by
    intro k
    rw [(hcomp' k).dom_eq, (hcomp' k).G_eq, hrestr k, (P k).restrict_dom (hle k)]
    rfl
  have hends_eq : ∀ k x, x ∈ (Q' k).G.edgeSet → (Q' k).G.ends x = (Q k).G.ends x := by
    intro k x hx
    rw [(hcomp' k).G_eq] at hx ⊢
    exact ((hle k).ends_eq x hx).symm
  have hμ_eq : ∀ k x, x ∈ (Q' k).dom → (Q' k).μ x = (Q k).μ x := by
    intro k x hx
    rw [(hcomp' k).dom_eq] at hx
    rw [(hcomp' k).μ_eq hx, hrestr k]
    rfl
  have hΔ_eq : ∀ k x, x ∈ (Q' k).G.edgeSet → (Q' k).Δ x = (Q k).Δ x := by
    intro k x hx
    rw [(hcomp' k).G_eq] at hx
    rw [(hcomp' k).Δ_eq hx, hrestr k, (P k).restrict_Δ (hle k) hx]
  have uv : ∀ x ∈ V.dom, V.μ x = U.μ x := by
    intro x d
    have l := (Q' i).dom_subset d
    have ne : x ≠ e i := (hE_eq i ▸ l).2
    change B.word (t x) _ ((Q' i).μ x) = (B.left UnitType).word (t x)
      (if x = e i then Sum.inr PUnit.unit else Sum.inl ((Q' i).φ x)) ((Q i).μ x)
    rw [ite_eq_right ne,hμ_eq i x d]
    rfl
  have hηe_maps : ∀ x ∈ (Q' i).G.edgeSet, ηe x ∈ (Q' j).G.edgeSet := by
    intro x hx
    rw [hE_eq i] at hx
    rw [hE_eq j]
    refine ⟨hexp.edge_mem x hx.1, ?_⟩
    intro hEq
    exact hx.2 (hexp.edge_injOn hx.1 hei_edge (hEq.trans hη_ei_eq.symm))
  have eμ : V.G.roots = U.μ (e i) := by
    change (Q' i).G.roots = _
    rw [rt,(hcomp' i).G_eq,hroots i]
  refine ⟨ηv, ηe, ?_, H, ?_⟩
  · refine
      { vertex_nonempty := fun v hv ↦ hexp.vertex_nonempty v (hV_eq i ▸ hv)
        vertex_subset := fun v hv ↦ hV_eq j ▸ hexp.vertex_subset v (hV_eq i ▸ hv)
        edge_mem := hηe_maps
        vertex_disjoint := fun v₁ hv₁ v₂ hv₂ hne ↦
          hexp.vertex_disjoint v₁ (hV_eq i ▸ hv₁) v₂ (hV_eq i ▸ hv₂) hne
        edge_injOn := fun x₁ hx₁ x₂ hx₂ ↦
          hexp.edge_injOn ((hE_eq i ▸ hx₁).1) ((hE_eq i ▸ hx₂).1)
        mem_dom_iff := fun x hx ↦ by
          have hx_Qi : x ∈ (Q i).G.edgeSet := (hE_eq i ▸ hx).1
          have hηx_Q'j : ηe x ∈ (Q' j).G.edgeSet := hηe_maps x hx
          change x ∈ (Q' i).dom ↔ _
          rw [hdom_eq i, hdom_eq j]
          exact ⟨fun ⟨hd, _⟩ ↦ ⟨(hexp.mem_dom_iff x hx_Qi).1 hd, hηx_Q'j⟩,
            fun ⟨hd', _⟩ ↦ ⟨(hexp.mem_dom_iff x hx_Qi).2 hd', hx⟩⟩
        ends_nonempty := fun x hx hnd v hinc ↦ by
          have hx_Qi : x ∈ (Q i).G.edgeSet := (hE_eq i ▸ hx).1
          have hnd_Qi : x ∉ (Q i).dom := fun hd ↦ hnd ((hdom_eq i).symm ▸ ⟨hd, hx⟩)
          have hinc_Qi : (Q i).G.Inc x v := by
            change v ∈ (Q i).G.ends x
            rw [← hends_eq i x hx]
            exact hinc
          obtain ⟨v', hv', hinc'⟩ := hexp.ends_nonempty x hx_Qi hnd_Qi v hinc_Qi
          refine ⟨v', hv', ?_⟩
          change v' ∈ (Q' j).G.ends (ηe x)
          rw [hends_eq j (ηe x) (hηe_maps x hx)]
          exact hinc'
        μ_length := fun x hx ↦ by
          have hx_E : x ∈ (Q' i).G.edgeSet := (Q' i).dom_subset hx
          have hx_Qi_dom : x ∈ (Q i).dom := ((hdom_eq i) ▸ hx).1
          have hηx_dom : ηe x ∈ (Q' j).dom := by
            rw [hdom_eq j]
            exact ⟨(hexp.mem_dom_iff x ((hE_eq i ▸ hx_E).1)).1 hx_Qi_dom, hηe_maps x hx_E⟩
          rw [uv x hx, hμ_eq j (ηe x) hηx_dom]
          exact hexp.μ_length x hx_Qi_dom
        μ_mem := fun x hx k hk hk' ↦ by
          have hx_E : x ∈ (Q' i).G.edgeSet := (Q' i).dom_subset hx
          have hx_Qi_dom : x ∈ (Q i).dom := ((hdom_eq i) ▸ hx).1
          have hηx_dom : ηe x ∈ (Q' j).dom := by
            rw [hdom_eq j]
            exact ⟨(hexp.mem_dom_iff x ((hE_eq i ▸ hx_E).1)).1 hx_Qi_dom, hηe_maps x hx_E⟩
          have hk₁ : k < (U.μ x).length := (uv x hx) ▸ hk
          have hk₂ : k < ((Q j).μ (ηe x)).length := (hμ_eq j (ηe x) hηx_dom) ▸ hk'
          have hmem := hexp.μ_mem x hx_Qi_dom k hk₁ hk₂
          simpa [uv x hx, hμ_eq j (ηe x) hηx_dom] using hmem
        roots_length := by
          rw [eμ, (hcomp' j).G_eq,hroots j,← hη_ei_eq]
          exact hexp.μ_length (e i) (he_dom i)
        roots_mem := fun k hk hk' ↦ by
          have hri := eμ
          have hrj : (Q' j).G.roots = (Q j).μ (ηe (e i)) := by
            rw [(hcomp' j).G_eq, hroots j, hη_ei_eq]
          have hk₁ : k < (U.μ (e i)).length := hri ▸ hk
          have hk₂ : k < ((Q j).μ (ηe (e i))).length := hrj ▸ hk'
          have hmem := hexp.μ_mem (e i) (he_dom i) k hk₁ hk₂
          simpa [hri, hrj] using hmem
        maps_Δ := fun x hx ↦ by
          have hx_E : x ∈ (Q' i).G.edgeSet := (Q' i).dom_subset hx
          have hx_Qi_dom : x ∈ (Q i).dom := ((hdom_eq i) ▸ hx).1
          have hηx_E : ηe x ∈ (Q' j).G.edgeSet := hηe_maps x hx_E
          have hηx_dom : ηe x ∈ (Q' j).dom := by
            rw [hdom_eq j]
            exact ⟨(hexp.mem_dom_iff x ((hE_eq i ▸ hx_E).1)).1 hx_Qi_dom, hηx_E⟩
          rw [uv x hx, hμ_eq j (ηe x) hηx_dom, show V.Δ x = (Q i).Δ x from hΔ_eq i x hx_E, hΔ_eq j (ηe x) hηx_E]
          exact hexp.maps_Δ x hx_Qi_dom
        φ_le := fun x hx ↦ by
          have hx_Qi : x ∈ (Q i).G.edgeSet := (hE_eq i ▸ hx).1
          have hx_ne : x ≠ e i := (hE_eq i ▸ hx).2
          have hηx_ne : ηe x ≠ e j := (hE_eq j ▸ hηe_maps x hx).2
          have hφ_le := hexp.φ_le x hx_Qi
          change DisjointUnionLE (U.φ x)
            (if ηe x = e j then Sum.inr PUnit.unit else Sum.inl ((Q' j).φ (ηe x))) at hφ_le
          rw [hh,ite_eq_right hx_ne, ite_eq_right hηx_ne] at hφ_le
          cases hφ_le with
          | inl hle_φ => exact hle_φ }
  · refine ⟨?_, fun v hv ↦ hH_comp v (hV_eq i ▸ hv)⟩
    obtain ⟨δ, hδ, hH_eq⟩ := hH_real
    have hdiff_eq : (Q' j).G.edgeSet \ (ηe '' (Q' i).G.edgeSet) =
        (Q j).G.edgeSet \ (ηe '' (Q i).G.edgeSet) := by
      rw [hE_eq i, hE_eq j]
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨hy_Qj, hy_ne_ej⟩, hnot⟩
        refine ⟨hy_Qj, ?_⟩
        rintro ⟨x, hx_Qi, rfl⟩
        by_cases hx_ei : x = e i
        · subst hx_ei; exact hy_ne_ej hη_ei_eq
        · exact hnot ⟨x, ⟨hx_Qi, hx_ei⟩, rfl⟩
      · rintro ⟨hy_Qj, hnot⟩
        refine ⟨⟨hy_Qj, ?_⟩, ?_⟩
        · rintro rfl
          exact hnot ⟨e i, hei_edge, hη_ei_eq⟩
        · rintro ⟨x, ⟨hx_Qi, _⟩, rfl⟩
          exact hnot ⟨x, hx_Qi, rfl⟩
    refine ⟨δ, fun y hy ↦ ?_, ?_⟩
    · have hy_Q'j : y ∈ (Q' j).G.edgeSet := hy.1
      have hy_diff : y ∈ (Q j).G.edgeSet \ (ηe '' (Q i).G.edgeSet) := hdiff_eq ▸ hy
      change δ y ∈ (Q' j).Δ y
      rw [hΔ_eq j y hy_Q'j]
      exact hδ y hy_diff
    · rw [hH_eq]
      change GM04.emptySubgraph (Q j).G.vertexSet ⊔
          (⨆ y ∈ (Q j).G.edgeSet \ (ηe '' (Q i).G.edgeSet), δ y) =
        GM04.emptySubgraph (Q' j).G.vertexSet ⊔
          (⨆ y ∈ (Q' j).G.edgeSet \ (ηe '' (Q' i).G.edgeSet), δ y)
      rw [hV_eq j, hdiff_eq]



end Costs
#print axioms Costs.detached
end
end SCG.Hardy
