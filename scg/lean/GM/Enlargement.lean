import GM.Guarded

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
def enlarge (C₁ C₂ : Family P (PartialPatchwork Ω α β)) :
    Family P (PartialPatchwork Ω α β) where
  on s := (· ∈ enlargementClass {x | C₁.on s x} {x | C₂.on s x})
  grow := by
    rintro s t H h ⟨X,e,L,b,n,c⟩
    exact ⟨X,C₁.grow h e,L,b,n,fun A a => C₂.grow h (c A a)⟩

structure Expanded (ι : Ω ↪o Φ) (α β : Type) where
  whole : GM04.Patchwork Φ α β
  part : PartialPatchwork Ω α β
  base : PartialPatchwork Ω α β
  loc : Set (RootedHypergraph α β)
  fresh : RootedHypergraph α β → β
  comp : IsCompletion ι part whole
  heart : IsPlaceHeart part loc fresh base

-- Adapted from GraphMinor/GM18/Section6Part1.lean (theorem_6_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Guarded.enlarge {q : Prop} (h₁ : Guarded q b0 C₁) (h₂ : Controlled b0 C₂)
    (w₂ : q → WellBehaved (support C₂)) :
    Guarded q b0 (GMT.enlarge C₁ C₂) := by
  intro _ V f Ω' _ ι Z z hz
  let p := fun R : GM04.Patchwork Ω' α β => ∃ A ∈ support C₂, IsCompletion ι A R
  let I := {i : Expanded ι α β // ∀ A ∈ i.loc, p (i.whole.restrict A)}
  let P₁ := fun i : I => i.val.whole
  let P₂ := fun i : I => i.val.part
  let P₃ := fun i : I => i.val.base
  let ℒ := fun i : I => i.val.loc
  let newEdge := fun i : I => i.val.fresh
  have hcomp₁ : ∀ i, IsCompletion ι (P₂ i) (P₁ i) := fun i => i.val.comp
  have hheart₃ : ∀ i, IsPlaceHeart (P₂ i) (ℒ i) (newEdge i) (P₃ i) := fun i => i.val.heart
  have hℒ : ∀ i, IsRootedLocation (P₂ i).G (ℒ i) := fun i => (hheart₃ i).isRootedLocation
  let Ω'' := Subtype p
  let : Preorder Ω'' := {
    le := fun u v => GM04.Simulated u.val v.val
    le_refl := fun x => Simulated.refl x.val
    le_trans := fun _ _ _ a b => Simulated.trans a b
  }
  let Ω_star := DisjointUnionQuasiOrder Ω' Ω''
  have wq : q → WellQuasiOrderedLE Ω_star := fun y =>
    wellQuasiOrderedLE_disjointUnion (hz y)
      ⟨fun u => w₂ y Ω' ι (hz y) (fun i => (u i).val) (fun i => (u i).property)⟩
  let ι_star := ι.trans (DisjointUnionQuasiOrder.inlEmb Ω' Ω'')
  let P₄ : I → GM04.Patchwork Ω_star α β := fun i ↦
    { G := (P₃ i).G
      dom := (P₃ i).dom
      μ := (P₃ i).μ
      Δ := (P₃ i).Δ
      φ := fun e ↦
        if h : ∃ A ∈ ℒ i, newEdge i A = e then
          Sum.inr (⟨(P₁ i).restrict h.choose,i.property _ h.choose_spec.1⟩ : Ω'')
        else
          Sum.inl ((P₁ i).φ e)
      dom_subset := (P₃ i).dom_subset
      μ_nodup := (P₃ i).μ_nodup
      μ_set := (P₃ i).μ_set
      Δ_verts := (P₃ i).Δ_verts
      Δ_free := (P₃ i).Δ_free }
  -- `P₄ i` is an `Ω_star`-completion of `P₃ i`.
  have hP₄_comp : ∀ i, IsCompletion ι_star (P₃ i) (P₄ i) := by
    intro i
    refine ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    intro e he ω hφ₃
    have hnot_new : ¬ ∃ A ∈ ℒ i, newEdge i A = e := by
      rintro ⟨A, hA, rfl⟩
      rw [(hheart₃ i).φ_newEdge hA] at hφ₃
      exact WithBot.coe_ne_bot hφ₃.symm
    have he_core : e ∈ (rootedLocationCore (P₂ i).G (ℒ i)).edgeSet := by
      rw [(hheart₃ i).edgeSet_eq] at he
      rcases he with he_c | ⟨A, hA, rfl⟩
      · exact he_c
      · exact (hnot_new ⟨A, hA, rfl⟩).elim
    have he_P₂ : e ∈ (P₂ i).G.edgeSet := (mem_rootedLocationCore_edgeSet_iff.1 he_core).1
    have hφ₂ : (P₂ i).φ e = (ω : WithBot Ω) := by
      rw [← (hheart₃ i).φ_core he_core, hφ₃]
    have hφ₁ : (P₁ i).φ e = ι ω := (hcomp₁ i).φ_eq he_P₂ hφ₂
    change (if h : ∃ A ∈ ℒ i, newEdge i A = e then _ else Sum.inl ((P₁ i).φ e)) = Sum.inl (ι ω)
    rw [dite_eq_right hnot_new, hφ₁]
  let children : Family V Ω'' := (complete (C₂.pull f) ι Z).cut p
  let W := alt Z children
  have w : Paid b0 W (· ≤ ·) := alt_fixed z ((h₂ f ι Z z).rename
    (f := Subtype.val) (fun _ _ d => d) (fun _ _ _ _ _ e => e))
  refine (h₁ f ι_star W w wq).represent (fun X Y => ∃ i, P₁ i = X ∧ P₄ i = Y) ?_ ?_
  · rintro s X ⟨a,H,⟨G,b,L,l,⟨n,r⟩,g⟩,c⟩
    let i : I := ⟨⟨X,H,G,L,n,c,r⟩,fun A m =>
      ⟨_,⟨f.atP s,g A m⟩,c.restrict (l.isComplemented m).le⟩⟩
    refine ⟨P₄ i,⟨?_,P₃ i,b,hP₄_comp i⟩,i,rfl,rfl⟩
    intro e he
    change (Z.sum children).on s (if h : ∃ A ∈ ℒ i, newEdge i A = e then
      Sum.inr (⟨(P₁ i).restrict h.choose,i.property _ h.choose_spec.1⟩ : Ω'') else Sum.inl ((P₁ i).φ e))
    by_cases d : ∃ A ∈ ℒ i, newEdge i A = e
    · rw [dite_eq_left d]
      have m := d.choose_spec.1
      have u := (l.isComplemented m).le
      exact ⟨a.restrict (c.G_eq.symm ▸ u),_,g _ m,c.restrict u⟩
    rw [dite_eq_right d]
    apply a e
    rw [c.G_eq]
    change e ∈ G.G.edgeSet at he
    rw [r.edgeSet_eq] at he
    rcases he with q|q
    · exact (mem_rootedLocationCore_edgeSet_iff.mp q).1
    exact (d q).elim
  rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨ηv, ηe, hexp, H, hH_real, hH_comp⟩
  -- Construct the heart `Q k` of `(toPartialPatchwork (P₁ k), ℒ k)` using `newEdge k`.
  let Q : I → PartialPatchwork Ω' α β := fun k ↦
    { G := (P₃ k).G
      dom := (P₃ k).dom
      μ := (P₃ k).μ
      Δ := (P₃ k).Δ
      φ := fun e ↦
        if e ∈ (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet then ((P₁ k).φ e : WithBot Ω') else ⊥
      dom_subset := (P₃ k).dom_subset
      μ_nodup := (P₃ k).μ_nodup
      μ_set := (P₃ k).μ_set
      Δ_verts := (P₃ k).Δ_verts
      Δ_free := (P₃ k).Δ_free }
  have hQ_heart : ∀ k, IsPlaceHeart (toPartialPatchwork (P₁ k)) (ℒ k) (newEdge k) (Q k) := by
    intro k
    have hG_eq : (P₁ k).G = (P₂ k).G := (hcomp₁ k).G_eq
    refine
      { isRootedLocation := hG_eq ▸ hℒ k
        injOn_newEdge := (hheart₃ k).injOn_newEdge
        newEdge_notMem_core := hG_eq ▸ (hheart₃ k).newEdge_notMem_core
        vertexSet_eq := hG_eq ▸ (hheart₃ k).vertexSet_eq
        edgeSet_eq := hG_eq ▸ (hheart₃ k).edgeSet_eq
        roots_eq := hG_eq ▸ (hheart₃ k).roots_eq
        ends_core := hG_eq ▸ (hheart₃ k).ends_core
        ends_newEdge := (hheart₃ k).ends_newEdge
        dom_eq := by
          change (P₃ k).dom =
            (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet ∩ (P₁ k).dom ∪ newEdge k '' ℒ k
          rw [hG_eq, (hheart₃ k).dom_eq, (hcomp₁ k).dom_eq]
        μ_core := fun e he ↦ by
          change e ∈ (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet ∩ (P₁ k).dom at he
          rw [hG_eq] at he
          have he₂ : e ∈ (rootedLocationCore (P₂ k).G (ℒ k)).edgeSet ∩ (P₂ k).dom :=
            ⟨he.1, (hcomp₁ k).dom_eq ▸ he.2⟩
          change (P₃ k).μ e = (P₁ k).μ e
          rw [(hheart₃ k).μ_core he₂]
          exact ((hcomp₁ k).μ_eq he₂.2).symm
        μ_newEdge := (hheart₃ k).μ_newEdge
        Δ_core := fun e he ↦ by
          change e ∈ (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet at he
          rw [hG_eq] at he
          have he_P₂ : e ∈ (P₂ k).G.edgeSet := (mem_rootedLocationCore_edgeSet_iff.1 he).1
          change (P₃ k).Δ e = (P₁ k).Δ e
          rw [(hheart₃ k).Δ_core he]
          exact ((hcomp₁ k).Δ_eq he_P₂).symm
        Δ_newEdge := fun A hA ↦ by
          rw [(hheart₃ k).Δ_newEdge hA]
          have hle_A : A.toHypergraph ≤ (P₂ k).G.toHypergraph := ((hℒ k).isComplemented hA).le
          have hle_A₁ : A.toHypergraph ≤ (P₁ k).G.toHypergraph := hG_eq ▸ hle_A
          have hreal_iff : ∀ H₀, ((P₂ k).restrict A).IsRealization H₀ ↔
              ((toPartialPatchwork (P₁ k)).restrict A).IsRealization H₀ := by
            intro H₀
            refine ⟨fun ⟨δ₀, hδ₀, hH₀⟩ ↦ ⟨δ₀, fun e he ↦ ?_, hH₀⟩,
              fun ⟨δ₀, hδ₀, hH₀⟩ ↦ ⟨δ₀, fun e he ↦ ?_, hH₀⟩⟩
            · have h := hδ₀ e he
              change δ₀ e ∈ ((P₂ k).restrict A).Δ e at h
              rw [(P₂ k).restrict_Δ hle_A he] at h
              change δ₀ e ∈ ((toPartialPatchwork (P₁ k)).restrict A).Δ e
              rw [(toPartialPatchwork (P₁ k)).restrict_Δ hle_A₁ he]
              change δ₀ e ∈ (P₁ k).Δ e
              rw [(hcomp₁ k).Δ_eq (hle_A.edgeSet_subset he)]
              exact h
            · have h := hδ₀ e he
              change δ₀ e ∈ ((toPartialPatchwork (P₁ k)).restrict A).Δ e at h
              rw [(toPartialPatchwork (P₁ k)).restrict_Δ hle_A₁ he] at h
              change δ₀ e ∈ (P₁ k).Δ e at h
              rw [(hcomp₁ k).Δ_eq (hle_A.edgeSet_subset he)] at h
              change δ₀ e ∈ ((P₂ k).restrict A).Δ e
              rw [(P₂ k).restrict_Δ hle_A he]
              exact h
          have hfg_eq : {δ | IsFeasibleGrouping ((P₂ k).restrict A) δ} =
              {δ | IsFeasibleGrouping ((toPartialPatchwork (P₁ k)).restrict A) δ} := by
            ext δ
            exact ⟨fun ⟨hgrp, hv, H₀, hH₀, hc⟩ ↦ ⟨hgrp, hv, H₀, (hreal_iff H₀).1 hH₀, hc⟩,
              fun ⟨hgrp, hv, H₀, hH₀, hc⟩ ↦ ⟨hgrp, hv, H₀, (hreal_iff H₀).2 hH₀, hc⟩⟩
          exact GM04.Patch.ext rfl hfg_eq
        φ_core := fun e he ↦ ite_eq_left he
        φ_newEdge := fun A hA ↦ by
          have hnot : newEdge k A ∉ (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet := by
            rw [(hcomp₁ k).G_eq]
            exact (hheart₃ k).newEdge_notMem_core hA
          exact ite_eq_right hnot }
  -- Verify that `(ηv, ηe)` is a realizable expansion of `Q i` in `Q j` satisfying `theorem_5_7_proof`.
  have hη_Q : GM04.IsRealizableExpansion (Q i) (Q j) ηv ηe := by
    refine ⟨?_, H, hH_real, hH_comp⟩
    refine
      { vertex_nonempty := hexp.vertex_nonempty
        vertex_subset := hexp.vertex_subset
        edge_mem := hexp.edge_mem
        vertex_disjoint := hexp.vertex_disjoint
        edge_injOn := hexp.edge_injOn
        mem_dom_iff := hexp.mem_dom_iff
        ends_nonempty := hexp.ends_nonempty
        μ_length := hexp.μ_length
        μ_mem := hexp.μ_mem
        roots_length := hexp.roots_length
        roots_mem := hexp.roots_mem
        maps_Δ := hexp.maps_Δ
        φ_le := fun e he ↦ by
          by_cases he_core : e ∈ (rootedLocationCore (P₁ i).G (ℒ i)).edgeSet
          · have hnot_new_i : ¬ ∃ A ∈ ℒ i, newEdge i A = e := by
              rintro ⟨A, hA, rfl⟩
              exact (hQ_heart i).newEdge_notMem_core hA he_core
            have hφ_le := hexp.φ_le e he
            change DisjointUnionLE
              (if h : ∃ A ∈ ℒ i, newEdge i A = e then _ else Sum.inl ((P₁ i).φ e))
              (if h : ∃ A ∈ ℒ j, newEdge j A = ηe e then _ else Sum.inl ((P₁ j).φ (ηe e))) at hφ_le
            rw [dite_eq_right hnot_new_i] at hφ_le
            by_cases hnew_j : ∃ A ∈ ℒ j, newEdge j A = ηe e
            · rw [dite_eq_left hnew_j] at hφ_le
              nomatch hφ_le
            · rw [dite_eq_right hnew_j] at hφ_le
              have hηe_edge : ηe e ∈ (Q j).G.edgeSet := hexp.edge_mem e he
              rw [(hQ_heart j).edgeSet_eq] at hηe_edge
              have hηe_core : ηe e ∈ (rootedLocationCore (P₁ j).G (ℒ j)).edgeSet := by
                rcases hηe_edge with hc | ⟨A', hA', hEq⟩
                · exact hc
                · exact (hnew_j ⟨A', hA', hEq⟩).elim
              rw [(hQ_heart i).φ_core he_core, (hQ_heart j).φ_core hηe_core]
              cases hφ_le with
              | inl hle_φ => exact WithBot.coe_le_coe.2 hle_φ
          · change (if e ∈ (rootedLocationCore (P₁ i).G (ℒ i)).edgeSet then _ else ⊥) ≤ _
            rw [ite_eq_right he_core]
            exact bot_le }
  have hpre : ∀ ⦃e : β⦄ ⦃A₂ : RootedHypergraph α β⦄,
      e ∈ (Q i).G.edgeSet → A₂ ∈ ℒ j → ηe e = newEdge j A₂ → ∃ A₁ ∈ ℒ i, e = newEdge i A₁ := by
    intro e A₂ he hA₂ hηe_eq
    have hφ_le := hexp.φ_le e he
    have hex_j : ∃ A ∈ ℒ j, newEdge j A = ηe e := ⟨A₂, hA₂, hηe_eq.symm⟩
    change DisjointUnionLE
      (if h : ∃ A ∈ ℒ i, newEdge i A = e then _ else Sum.inl ((P₁ i).φ e))
      (if h : ∃ A ∈ ℒ j, newEdge j A = ηe e then _ else Sum.inl ((P₁ j).φ (ηe e))) at hφ_le
    rw [dite_eq_left hex_j] at hφ_le
    by_cases hex_i : ∃ A ∈ ℒ i, newEdge i A = e
    · obtain ⟨A₁, hA₁, hEq₁⟩ := hex_i
      exact ⟨A₁, hA₁, hEq₁.symm⟩
    · rw [dite_eq_right hex_i] at hφ_le
      nomatch hφ_le
  have hsim : ∀ ⦃A₁ : RootedHypergraph α β⦄, A₁ ∈ ℒ i →
      ∃ A₂ ∈ ℒ j, ηe (newEdge i A₁) = newEdge j A₂ ∧
        GM04.Simulated ((toPartialPatchwork (P₁ i)).restrict A₁)
          ((toPartialPatchwork (P₁ j)).restrict A₂) := by
    intro A₁ hA₁
    have he₁ : newEdge i A₁ ∈ (Q i).G.edgeSet := by
      rw [(hQ_heart i).edgeSet_eq]
      exact Or.inr ⟨A₁, hA₁, rfl⟩
    have hex_i : ∃ A ∈ ℒ i, newEdge i A = newEdge i A₁ := ⟨A₁, hA₁, rfl⟩
    have hchoose_i : hex_i.choose = A₁ :=
      (hQ_heart i).injOn_newEdge hex_i.choose_spec.1 hA₁ hex_i.choose_spec.2
    have hφ_le := hexp.φ_le (newEdge i A₁) he₁
    change DisjointUnionLE
      (if h : ∃ A ∈ ℒ i, newEdge i A = newEdge i A₁ then _ else _)
      (if h : ∃ A ∈ ℒ j, newEdge j A = ηe (newEdge i A₁) then _ else _) at hφ_le
    rw [dite_eq_left hex_i] at hφ_le
    by_cases hex_j : ∃ A ∈ ℒ j, newEdge j A = ηe (newEdge i A₁)
    · rw [dite_eq_left hex_j] at hφ_le
      let A₂ := hex_j.choose
      have hA₂ : A₂ ∈ ℒ j := hex_j.choose_spec.1
      have hEq₂ : newEdge j A₂ = ηe (newEdge i A₁) := hex_j.choose_spec.2
      cases hφ_le with
      | inr hsim_sub =>
        change GM04.Simulated ((P₁ i).restrict hex_i.choose) ((P₁ j).restrict A₂) at hsim_sub
        rw [hchoose_i] at hsim_sub
        refine ⟨A₂, hA₂, hEq₂.symm, ?_⟩
        exact simulated_toPartialPatchwork_iff.2 hsim_sub
    · rw [dite_eq_right hex_j] at hφ_le
      nomatch hφ_le
  have hsim_part := theorem_5_7_proof (hQ_heart i) (hQ_heart j) hη_Q hpre hsim
  exact simulated_toPartialPatchwork_iff.1 hsim_part



theorem Controlled.enlarge (h₁ : Controlled b0 C₁) (h₂ : Controlled b0 C₂) :
    Controlled b0 (GMT.enlarge C₁ C₂) :=
  Guarded.free (Guarded.enlarge h₁.guard h₂ False.elim)

#print axioms Guarded.enlarge
#print axioms Controlled.enlarge

end
end SCG.GMT
