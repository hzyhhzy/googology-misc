import GM.OrbitGlue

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
namespace Motion
variable {A : Motion Ω} {B : Motion Φ} {R S T : Patchwork Ω α β} {t u : β → Spin}

-- Adapted from GraphMinor/GM18/Section6Part1.lean (theorem_6_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem Price.enlarge (h₁ : A.Price b0 C₁) (h₂ : A.Price b0 C₂)
    (w₂ : WellBehaved (support C₂)) :
    A.Price b0 (GMT.enlarge C₁ C₂) := by
  intro _ V f Ω' _ ι Z z hz B cb ab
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
    le := fun u v => B.flex u.val v.val
    le_refl := fun x => B.of_sim (Simulated.refl x.val)
    le_trans := fun _ _ _ a b => trans cb a b
  }
  let Ω_star := DisjointUnionQuasiOrder Ω' Ω''
  have wq : WellQuasiOrderedLE Ω_star := by
    apply wellQuasiOrderedLE_disjointUnion hz
    constructor
    intro u
    obtain ⟨i,j,a,h⟩ := w₂ Ω' ι hz (fun i => (u i).val) (fun i => (u i).property)
    exact ⟨i,j,a,B.of_sim h⟩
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
  have w : Paid b0 W (· ≤ ·) := alt_fixed z ((h₂ f ι Z z hz B cb ab).rename
    (f := Subtype.val) (fun _ _ d => d) (fun _ _ _ _ _ e => e))
  refine (h₁ f ι_star W w wq _ (cb.plus Ω'') (ab.trans (B.incl _))).represent (fun X Y => ∃ i, P₁ i = X ∧ P₄ i = Y) ?_ ?_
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
  rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ m
  let Q := fun i => strip (P₄ i)
  have mark : ∀ k H, ∀ h : H ∈ ℒ k, (P₄ k).φ (newEdge k H) =
      Sum.inr (⟨(P₁ k).restrict H,k.property H h⟩ : Ω'') := by
    intro k H h
    have d : ∃ U ∈ ℒ k, newEdge k U = newEdge k H := ⟨H,h,rfl⟩
    have r : d.choose = H := (hheart₃ k).injOn_newEdge d.choose_spec.1 h d.choose_spec.2
    change (if w : ∃ U ∈ ℒ k, newEdge k U = newEdge k H then
      Sum.inr (⟨(P₁ k).restrict w.choose,k.property _ w.choose_spec.1⟩ : Ω'') else
      Sum.inl ((P₁ k).φ (newEdge k H))) = _
    rw [dite_eq_left d]
    exact congrArg Sum.inr (Subtype.ext (congrArg (P₁ k).restrict r))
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
          change (P₃ k).Δ _ = _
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
        φ_core := fun e he ↦ by
          have u : ¬ ∃ U ∈ ℒ k, newEdge k U = e := by
            rintro ⟨U,a,rfl⟩
            change _ ∈ (rootedLocationCore (P₁ k).G (ℒ k)).edgeSet at he
            rw [hG_eq] at he
            exact (hheart₃ k).newEdge_notMem_core a he
          have q : (P₄ k).φ e = Sum.inl ((P₁ k).φ e) := dite_eq_right u
          change original ((P₄ k).φ e) = _
          rw [q]
          rfl
        φ_newEdge := fun H h ↦ by
          change original ((P₄ k).φ (newEdge k H)) = _
          rw [mark k H h]
          rfl }
  refine replay (hQ_heart i) (hQ_heart j) ?_ m
  intro H e U d x y r v l
  rw [mark i H e] at r
  rw [mark j U d] at v
  obtain rfl := Sum.inr.inj r
  obtain rfl := Sum.inr.inj v
  exact l

#print axioms Price.enlarge

end Motion

end
end SCG.GMT
