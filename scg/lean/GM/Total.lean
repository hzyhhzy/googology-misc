import GM.Classes

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
-- Adapted from GraphMinor/GM18/Section6Part2.lean (wellBehaved_image_toPartialPatchwork_iff).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem transfer_completion {R : I → Patchwork Ω α β}
    (P : I → PartialPatchwork Ω α β) (Q : I → Patchwork Φ α β)
    (hR_eq : ∀ i, toPartialPatchwork (R i) = P i)
    (hcomp : ∀ i, IsCompletion ι (P i) (Q i))
    (i j : I) (h : Simulated (R i) (R j)) : Simulated (Q i) (Q j) := by
  obtain ⟨ηv, ηe, hexp, H, ⟨δ, hδ, hH⟩, hcomp_H⟩ := h
  have hG_i : (Q i).G = (R i).G := (hcomp i).G_eq.trans (congrArg GM04.Patchwork.G (hR_eq i).symm)
  have hG_j : (Q j).G = (R j).G := (hcomp j).G_eq.trans (congrArg GM04.Patchwork.G (hR_eq j).symm)
  have hdom_i : (Q i).dom = (R i).dom :=
    (hcomp i).dom_eq.trans (congrArg GM04.Patchwork.dom (hR_eq i).symm)
  have hdom_j : (Q j).dom = (R j).dom :=
    (hcomp j).dom_eq.trans (congrArg GM04.Patchwork.dom (hR_eq j).symm)
  have hμ_i : ∀ e ∈ (R i).dom, (Q i).μ e = (R i).μ e := fun e he ↦ by
    have h := (hcomp i).μ_eq (by rw [← hR_eq i]; exact he)
    rw [← hR_eq i] at h
    exact h
  have hμ_j : ∀ e ∈ (R j).dom, (Q j).μ e = (R j).μ e := fun e he ↦ by
    have h := (hcomp j).μ_eq (by rw [← hR_eq j]; exact he)
    rw [← hR_eq j] at h
    exact h
  have hΔ_i : ∀ e ∈ (R i).G.edgeSet, (Q i).Δ e = (R i).Δ e := fun e he ↦ by
    have h := (hcomp i).Δ_eq (by rw [← hR_eq i]; exact he)
    rw [← hR_eq i] at h
    exact h
  have hΔ_j : ∀ e ∈ (R j).G.edgeSet, (Q j).Δ e = (R j).Δ e := fun e he ↦ by
    have h := (hcomp j).Δ_eq (by rw [← hR_eq j]; exact he)
    rw [← hR_eq j] at h
    exact h
  have hφ_i : ∀ e ∈ (R i).G.edgeSet, (Q i).φ e = ι ((R i).φ e) := fun e he ↦
    (hcomp i).φ_eq (by rw [← hR_eq i]; exact he) (by rw [← hR_eq i]; rfl)
  have hφ_j : ∀ e ∈ (R j).G.edgeSet, (Q j).φ e = ι ((R j).φ e) := fun e he ↦
    (hcomp j).φ_eq (by rw [← hR_eq j]; exact he) (by rw [← hR_eq j]; rfl)
  refine ⟨ηv, ηe, ?_, H, ⟨⟨δ, fun e he ↦ ?_, ?_⟩, fun v hv ↦ hcomp_H v (hG_i ▸ hv)⟩⟩
  · refine
      { vertex_nonempty := fun v hv ↦ hexp.vertex_nonempty v (hG_i ▸ hv)
        vertex_subset := fun v hv ↦ hG_j.symm ▸ hexp.vertex_subset v (hG_i ▸ hv)
        edge_mem := fun e he ↦ hG_j.symm ▸ hexp.edge_mem e (hG_i ▸ he)
        vertex_disjoint := fun v₁ hv₁ v₂ hv₂ hne ↦
          hexp.vertex_disjoint v₁ (hG_i ▸ hv₁) v₂ (hG_i ▸ hv₂) hne
        edge_injOn := hG_i.symm ▸ hexp.edge_injOn
        mem_dom_iff := fun e he ↦ by
          rw [hdom_i, hdom_j]
          exact hexp.mem_dom_iff e (hG_i ▸ he)
        ends_nonempty := fun e he hnd v hinc ↦ by
          have he' : e ∈ (R i).G.edgeSet := hG_i ▸ he
          have hnd' : e ∉ (R i).dom := hdom_i ▸ hnd
          have hinc' : (R i).G.Inc e v := hG_i ▸ hinc
          obtain ⟨v', hv', hinc_j⟩ := hexp.ends_nonempty e he' hnd' v hinc'
          exact ⟨v', hv', hG_j.symm ▸ hinc_j⟩
        μ_length := fun e he ↦ by
          have he' : e ∈ (R i).dom := hdom_i ▸ he
          have heE' : e ∈ (R i).G.edgeSet := (R i).dom_subset he'
          have hηe' : ηe e ∈ (R j).dom := (hexp.mem_dom_iff e heE').1 he'
          rw [hμ_i e he', hμ_j (ηe e) hηe']
          exact hexp.μ_length e he'
        μ_mem := fun e he k hk hk' ↦ by
          have he' : e ∈ (R i).dom := hdom_i ▸ he
          have heE' : e ∈ (R i).G.edgeSet := (R i).dom_subset he'
          have hηe' : ηe e ∈ (R j).dom := (hexp.mem_dom_iff e heE').1 he'
          have hk₁ : k < ((R i).μ e).length := (hμ_i e he') ▸ hk
          have hk₂ : k < ((R j).μ (ηe e)).length := (hμ_j (ηe e) hηe') ▸ hk'
          have hmem := hexp.μ_mem e he' k hk₁ hk₂
          simpa [hμ_i e he', hμ_j (ηe e) hηe'] using hmem
        roots_length := by
          rw [hG_i, hG_j]
          exact hexp.roots_length
        roots_mem := fun k hk hk' ↦ by
          have hk₁ : k < (R i).G.roots.length := hG_i ▸ hk
          have hk₂ : k < (R j).G.roots.length := hG_j ▸ hk'
          have hmem := hexp.roots_mem k hk₁ hk₂
          simpa [hG_i, hG_j] using hmem
        maps_Δ := fun e he ↦ by
          have he' : e ∈ (R i).dom := hdom_i ▸ he
          have heE' : e ∈ (R i).G.edgeSet := (R i).dom_subset he'
          have hηe' : ηe e ∈ (R j).dom := (hexp.mem_dom_iff e heE').1 he'
          have hηeE' : ηe e ∈ (R j).G.edgeSet := hexp.edge_mem e heE'
          rw [hμ_i e he', hμ_j (ηe e) hηe', hΔ_i e heE', hΔ_j (ηe e) hηeE']
          exact hexp.maps_Δ e he'
        φ_le := fun e he ↦ by
          have heE' : e ∈ (R i).G.edgeSet := hG_i ▸ he
          have hηeE' : ηe e ∈ (R j).G.edgeSet := hexp.edge_mem e heE'
          rw [hφ_i e heE', hφ_j (ηe e) hηeE']
          exact ι.monotone (hexp.φ_le e heE') }
  · have he_R : e ∈ ((R j).deleteEdges (ηe '' (R i).G.edgeSet)).G.edgeSet := by
      simpa [GM04.Patchwork.deleteEdges, RootedHypergraph.deleteEdges, Hypergraph.deleteEdges,
        hG_i, hG_j] using he
    change δ e ∈ (Q j).Δ e
    rw [hΔ_j e he_R.1]
    exact hδ e he_R
  · simpa [GM04.Patchwork.deleteEdges, RootedHypergraph.deleteEdges, Hypergraph.deleteEdges,
      hG_i, hG_j] using hH

theorem transfer {R S : Patchwork Ω α β} {U V : Patchwork Φ α β}
    (a : IsCompletion ι (toPartialPatchwork R) U)
    (b : IsCompletion ι (toPartialPatchwork S) V) (h : Simulated R S) : Simulated U V := by
  let H : Bool → Patchwork Ω α β := fun i => if i then S else R
  let K : Bool → Patchwork Φ α β := fun i => if i then V else U
  have c : ∀ i, IsCompletion ι (toPartialPatchwork (H i)) (K i) := by
    rintro (_|_)
    · exact a
    exact b
  exact transfer_completion (R := H) _ K (fun _ => rfl) c false true h

def totals (D : Family P I) (H : I → Patchwork Ω α β) : Family P (PartialPatchwork Ω α β) where
  on s X := ∃ i, D.on s i ∧ toPartialPatchwork (H i) = X
  grow := by
    rintro s t X e ⟨i,h,rfl⟩
    exact ⟨i,D.grow e h,rfl⟩

theorem controlled_totals {H : I → Patchwork Ω α β} (h : Paid b0 D (Grove.sim H)) :
    Controlled b0 (totals D H) := by
  intro _ _ f Φ _ ι Z _
  apply (h.pull f).represent (fun X i => IsCompletion ι (toPartialPatchwork (H i)) X)
  · rintro s X ⟨_,_,⟨i,v,rfl⟩,u⟩
    exact ⟨i,v,u⟩
  exact fun _ _ _ _ a b => transfer a b

#print axioms controlled_totals

end
end SCG.GMT
