import GM.HallRetag
import GraphMinor.GM20.Section5j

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
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open GraphMinor.GM10 Hypergraph
variable {𝓕 𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)}
-- Adapted from GraphMinor/GM20/Section5b.lean (wellBehaved_chainSet).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem chain {𝓕 : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕) (k : ℕ) :
    Steady b0 (chainSet 𝓕 k) :=
  (Steady.vertices h.completions k).completions

-- Adapted from GraphMinor/GM20/Section5d.lean (theorem_5_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem separators {𝓕 : Set (UnlabeledPatchwork α β)} (h𝓕 : Steady b0 𝓕) {θ : ℕ} (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (UnlabeledPatchwork α β), Steady b0 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, HasPatchworkHeart P ℒ Q) →
        ∃ (ℒ' : Set (RootedHypergraph α β)) (W' : Set (α ⊕ β)), W' ⊆ W ∧
          IsSuitable lam 𝒯 W' θ P.G ℒ' ∧ (∃ Q ∈ 𝓕', HasPatchworkHeart P ℒ' Q) ∧
          ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W' θ A B →
            (∀ C ∈ ℒ', (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
            ∀ C ∈ ℒ', ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B) := by
  classical
  refine ⟨chainSet 𝓕 (θ ^ 2), chain h𝓕 _, ?_⟩
  intro P Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hfine hiso hheart
  obtain ⟨Q₀, hQ₀, e, hQ₀e⟩ := hheart
  have hloc := hiso.isRootedLocation
  -- Choose `W'` minimal.
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  have hSfin : {W' | W' ⊆ W ∧ IsolatesModulo lam 𝒯 W' θ P.G ℒ}.Finite :=
    hWfin.finite_subsets.subset fun _ h ↦ h.1
  obtain ⟨W', -, hmin⟩ := hSfin.exists_le_minimal (a := W) ⟨subset_rfl, hiso⟩
  obtain ⟨⟨hW'W, hiso'⟩, hmin'⟩ := hmin
  have hW'G : W' ⊆ zSet P.G.toHypergraph := hW'W.trans hWG
  have hno : ∀ z ∈ W', ¬ IsolatesModulo lam 𝒯 (W' \ {z}) θ P.G ℒ := by
    intro z hz hI
    have hle := hmin' (y := W' \ {z}) ⟨sdiff_subset.trans hW'W, hI⟩ sdiff_subset
    exact (hle hz).2 rfl
  obtain ⟨hXfin, hXcard⟩ := separatorSet_finite_ncard (lam := lam) (W := W') (θ := θ) hTB h𝒯 hW'G
  set X := separatorSet lam P.G.toHypergraph 𝒯 W' θ with hX
  have hW'θ : W'.ncard ≤ θ := (Set.ncard_le_ncard hW'W hWfin).trans hWθ
  have hXθ : X.ncard ≤ θ * (θ - 1) :=
    hXcard.trans (Nat.mul_le_mul_right _ hW'θ)
  have hsq : θ * (θ - 1) + θ = θ ^ 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, θ = t + 1 := ⟨θ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  let l : List α := hXfin.toFinset.toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hlX : ∀ {v}, v ∈ l ↔ v ∈ X := fun {v} ↦ by simp [l]
  set f := addRoots (β := β) hl with hf
  have hC : ∀ {C}, C ∈ ℒ → IsComplemented P.G C := fun hC ↦ hloc.isComplemented hC
  have hfine' : IsFine P.G (f '' ℒ) := by
    refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨C, hC, hvC⟩ := hfine.1 v hv
      exact ⟨f C, ⟨C, hC, rfl⟩, hvC⟩
    · obtain ⟨C, hC, heC⟩ := hfine.2 e he
      exact ⟨f C, ⟨C, hC, rfl⟩, heC⟩
  obtain ⟨Q', hQ'heart, hchain⟩ := heart_addRoots hl hfine hQ₀e hfine'
  have hmem := mem_chain (𝓕 := 𝓕) (k := θ ^ 2) ⟨Q₀, hQ₀, IsCompletionOf.refl _⟩ hchain
    (by exact hXfin.subset fun v hv ↦ hlX.mp hv.2.1)
    (by refine (Set.ncard_le_ncard ?_ hXfin).trans (by nlinarith); intro v hv; exact hlX.mp hv.2.1)
  have hordC : ∀ {X : RootedHypergraph α β}, X ∈ ℒ →
      separationOrder X.toHypergraph (complementHypergraph P.G X) < θ := fun hX ↦
    separationOrder_complement_le.trans_lt (hiso.order_lt hX)
  have hθθ : θ ≤ θ ^ 2 := Nat.le_self_pow two_ne_zero _
  have hroots : ∀ {C}, C ∈ ℒ → (f C).rootSet.ncard < θ ^ 2 := by
    intro C hCℒ
    have hsub : (f C).rootSet ⊆ C.rootSet ∪ X := by
      intro v hv
      rcases (mem_addRoots_rootSet hl C).mp hv with h | h
      · exact Or.inl h
      · exact Or.inr (hlX.mp h.1)
    have h₁ := Set.ncard_le_ncard hsub ((List.finite_toSet _).union hXfin)
    have h₂ := Set.ncard_union_le C.rootSet X
    have h₃ := hiso.order_lt hCℒ
    omega
  refine ⟨f '' ℒ, W', hW'W, ?_, ⟨Q', hmem, hQ'heart⟩, ?_⟩
  · refine
    { isRootedLocation := isRootedLocation_addRoots hl hloc
      fine := hfine'
      subset := ?_
      order_lt := ?_
      distinction := ?_ }
    · rintro _ ⟨_, ⟨C, hCℒ, rfl⟩, rfl⟩
      have hCT : (C.toHypergraph, complementHypergraph P.G C) ∈ 𝒯 := hiso.subset ⟨C, hCℒ, rfl⟩
      have hc : IsComplemented P.G (f C) := isComplemented_addRoots hl C (hC hCℒ)
      rcases h𝒯.axiom1 (isSeparation_complement hc)
        (separationOrder_complement_le.trans_lt ((hroots hCℒ).trans_le hθ₀)) with h | h
      · exact h
      · exact (not_le_of_mem_tangle h𝒯 h hCT
          (complementHypergraph_le_addRoots hl (hC hCℒ))).elim
    · rintro _ ⟨C, hCℒ, rfl⟩
      exact hroots hCℒ
    · rintro θ' 𝒯' h𝒯' hθ' C' D' ⟨_, ⟨C, hCℒ, rfl⟩, heq⟩ hD A B hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_cases h3 : ∃ A' B', InM lam P.G.toHypergraph 𝒯 W' θ A' B' ∧ A ≤ A' ∧ B' ≤ B
      · exact Or.inr h3
      refine Or.inl ?_
      have hCT : (C.toHypergraph, complementHypergraph P.G C) ∈ 𝒯 := hiso.subset ⟨C, hCℒ, rfl⟩
      have hDC : (complementHypergraph P.G C, C.toHypergraph) ∈ 𝒯' :=
        mem_tangle_of_le h𝒯' (isSeparation_complement (hC hCℒ))
          ((hordC hCℒ).trans_le (hθθ.trans hθ')) hD
          (complementHypergraph_le_addRoots hl (hC hCℒ))
      have hlt : separationOrder A B < θ :=
        (order_le_of_distinction hTB h𝒯 h𝒯' hd hCT hDC).trans_lt (hordC hCℒ)
      have hW'B : W' ⊆ zSet B := by
        by_contra hn
        obtain ⟨A', B', h₁, h₂, h₃⟩ := exists_inM_above h𝒯
          (show InMPre lam P.G.toHypergraph 𝒯 W' θ A B from
            ⟨hd.1.1, hlt, hn, θ', 𝒯', h𝒯', hd⟩)
        exact h3 ⟨A', B', h₁, h₂, h₃⟩
      obtain ⟨h₁, h₂⟩ : A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B := by
        rcases hiso'.distinction hCℒ h𝒯' (hθθ.trans hθ') hDC hd with h | h
        · exact h
        · exact absurd hW'B h
      refine ⟨h₁, ?_⟩
      have hBG : B ≤ P.G.toHypergraph := (h𝒯.isSeparation hd.1.1).right_le
      rw [le_iff_of_le (complementHypergraph_le (isComplemented_addRoots hl C (hC hCℒ))) hBG]
      refine ⟨fun v hv ↦ ?_, h₂.edgeSet_subset⟩
      rcases mem_of_mem_complement_addRoots hl hv with h | ⟨hvl, -, -⟩
      · exact h₂.vertexSet_subset h
      · obtain ⟨A', B', hM, hvs⟩ := mem_separatorSet_iff.mp (hlX.mp hvl)
        rcases theorem_5_1_of_lt hTB h𝒯 h𝒯' hM hd hlt with h | h
        · exact absurd ⟨A', B', hM, h⟩ h3
        · exact h.2.vertexSet_subset hvs.1
  · intro A B hM
    refine ⟨?_, ?_⟩
    · rintro _ ⟨C, hCℒ, rfl⟩ v ⟨hv, hvC⟩
      exact (mem_addRoots_rootSet hl C).mpr
        (Or.inr ⟨hlX.mpr (mem_separatorSet_iff.mpr ⟨A, B, hM, hv⟩), hvC⟩)
    · rintro _ ⟨C, hCℒ, rfl⟩ ⟨h₁, h₂⟩
      exact no_location_above hTB h𝒯 hW'G hiso' hno hM hCℒ h₁
        ((complementHypergraph_le_addRoots hl (hC hCℒ)).trans h₂)

-- Adapted from GraphMinor/GM20/Section5g.lean (theorem_5_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem divide [Infinite β] {𝓕 : Set (UnlabeledPatchwork α β)} (h𝓕 : Steady b0 𝓕) (θ : ℕ) :
    ∃ 𝓕' : Set (UnlabeledPatchwork α β), Steady b0 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        P.IsRemovable → IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, HasPatchworkHeart P ℒ Q) →
        (∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (∀ C ∈ ℒ, (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
          ∀ C ∈ ℒ, ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsSuitable lam 𝒯 W θ P.G ℒ' ∧
          (∃ Q ∈ 𝓕', HasPatchworkHeart P ℒ' Q) ∧
          ∀ C ∈ ℒ', ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
            (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
            (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C) := by
  classical
  have hrem : Steady b0 {P ∈ 𝓕 | P.IsRemovable} := h𝓕.mono fun _ h ↦ h.1
  refine ⟨{P₂ | ∃ P₁ ∈ {P ∈ 𝓕 | P.IsRemovable}, IsCondensation P₁ P₂},
    Steady.split hrem (fun _ h ↦ h.2) (fun _ h ↦ h), ?_⟩
  intro P Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hremP hS hheart hM
  obtain ⟨Q, hQ, e, hQe⟩ := hheart
  have hV : ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B → ∀ C ∈ ℒ,
      (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet := fun _ _ h ↦ (hM h).1
  have hF := splitFamily_splitParts hTB h𝒯 hV
  have hfinM := finite_inM (lam := lam) (W := W) (θ := θ) h𝒯
  have : Finite {p : Hypergraph α β × Hypergraph α β |
      InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2} := hfinM
  obtain ⟨Q', hQ', hcond⟩ := exists_condensation hF hS.fine hQe
  refine ⟨_, isSuitable_splitSet hTB h𝒯 hθ₀ hS hV (fun _ _ h ↦ (hM h).2),
    ⟨Q', ⟨Q, ⟨hQ, heart_isRemovable hremP hS.fine hQe⟩, hcond⟩, hQ'⟩, ?_⟩
  have hloc := hS.isRootedLocation
  rintro _ ⟨C, hC, i, rfl⟩ A B hAB
  have hc := hloc.isComplemented hC
  have hL := isComplemented_piece hF hloc hC i
  have hsep : P.G.toHypergraph.IsSeparation A B := h𝒯.isSeparation hAB.1.1
  have hle52 : ∀ {A' B'}, InM lam P.G.toHypergraph 𝒯 W θ A' B' → (A', B') ≠ (A, B) → A' ≤ B :=
    fun h hne ↦ theorem_5_2_proof hTB h𝒯 h hAB hne
  by_cases hi : i = some ⟨(A, B), hAB⟩
  · subst hi
    refine Or.inl ⟨GM10.inter_le_right hc.le hsep.left_le, ?_⟩
    refine le_complementHypergraph_piece hL hsep.right_le ?_ ?_
    · exact fun e he he' ↦ IsSeparation.not_mem_of_mem hsep he'.2 he
    · exact fun v hv hv' ↦ (hM hAB).1 C hC ⟨⟨hv'.2, hv⟩, hv'.1⟩
  · have hAi : (splitParts P.G.toHypergraph {p | InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2} i) ≤ B := by
      rcases i with _ | ⟨⟨A', B'⟩, hp⟩
      · have hBle : ∀ p ∈ {p : Hypergraph α β × Hypergraph α β |
            InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2}, p.2 ≤ P.G.toHypergraph := fun p hp ↦
          (h𝒯.isSeparation hp.1.1).right_le
        exact (le_iff_of_le (commonPart_le hBle) hsep.right_le).mpr
          ⟨fun v hv ↦ hv.2 (A, B) hAB, fun e he ↦ he.2 (A, B) hAB⟩
      · refine hle52 hp fun h ↦ hi ?_
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
    have hLB : (piece C (splitParts P.G.toHypergraph
        {p | InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2} i)).toHypergraph ≤ B :=
      (GM10.inter_le_right hc.le (hF.le i)).trans hAi
    refine Or.inr ⟨hLB, ?_⟩
    refine le_complementHypergraph_piece hL hsep.left_le ?_ ?_
    · exact fun e he he' ↦ IsSeparation.not_mem_of_mem hsep he (hLB.edgeSet_subset he')
    · exact fun v hv hv' ↦ (hM hAB).1 C hC ⟨⟨hv, hLB.vertexSet_subset hv'⟩, hv'.1⟩

-- Adapted from GraphMinor/GM20/Section5h.lean (wellBehaved_locationReplaced).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem collection {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) (k w : ℕ) : Steady b0 (locationReplaced 𝓕₁ k w) :=
  Steady.replaceLoc h ha k w fun _ h ↦ h

-- Adapted from GraphMinor/GM20/Section5j.lean (theorem_5_5_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem replace [Infinite β] {𝓕 : Set (UnlabeledPatchwork α β)} (h𝓕 : Steady b0 𝓕) {θ : ℕ}
    (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (UnlabeledPatchwork α β), Steady b0 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsRootless P →
        IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, HasPatchworkHeart P ℒ Q) →
        (∀ C ∈ ℒ, ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
          (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ 𝓕', HasPatchworkHeart P ℒ' Q := by
  refine ⟨locationReplaced {P ∈ 𝓕 | IsActive P} θ θ,
    collection (h𝓕.mono (Set.sep_subset _ _)) (fun _ (h : _ ∈ {P ∈ 𝓕 | IsActive P}) ↦ h.2) θ θ, ?_⟩
  intro P Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 _ hWG hWθ hr hS hheart hside
  obtain ⟨Q, hQ, e, hQe⟩ := hheart
  have hD := sideData_of_tangle hTB h𝒯 hWG hr hS hside
  have hfinM := finite_inM (lam := lam) (W := W) (θ := θ) h𝒯
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  have hcard := theorem_5_2_card (θ := θ) hTB h𝒯 hWfin hWG
  obtain ⟨Q', hQ', hrep⟩ := exists_sideSet_heart hD hQe hfinM (k := θ) fun p hp ↦ hp.1.2.1.le
  refine ⟨_, hD.isFine, hD.isRootedLocation, isolates_sideSet hTB h𝒯 hθ hS hD, Q', ?_, hQ'⟩
  refine locationReplaced_mono ?_ le_rfl (hcard.trans hWθ) hrep
  rintro _ rfl
  exact ⟨hQ, heart_isActive hS.fine hQe⟩

-- Adapted from GraphMinor/GM20/Section5j.lean (theorem_5_6_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem refinement [Infinite β] {𝓕 : Set (UnlabeledPatchwork α β)} (h𝓕 : Steady b0 𝓕) {θ : ℕ}
    (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (UnlabeledPatchwork α β), Steady b0 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsRootless P → P.IsRemovable → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, HasPatchworkHeart P ℒ Q) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
          Isolates P.G.toHypergraph lam (θ ^ 2) 𝒯 (rootedLocationToLocation P.G ℒ') ∧
          ∃ Q ∈ 𝓕', HasPatchworkHeart P ℒ' Q := by
  obtain ⟨𝓕₁, h₁, H₁⟩ := separators h𝓕 hθ
  obtain ⟨𝓕₂, h₂, H₂⟩ := divide h₁ θ
  obtain ⟨𝓕₃, h₃, H₃⟩ := replace h₂ hθ
  refine ⟨𝓕₃, h₃, ?_⟩
  intro P Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hr hrem hfine hiso hheart
  obtain ⟨ℒ₁, W', hW', hS₁, hh₁, hM₁⟩ := H₁ P Λ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hfine hiso hheart
  obtain ⟨ℒ₂, hS₂, hh₂, hM₂⟩ := H₂ P Λ lam 𝒯 θ₀ W' ℒ₁ hTB h𝒯 hθ₀ hrem hS₁ hh₁ hM₁
  have hWfin : W.Finite := (finite_zSet _).subset hWG
  exact H₃ P Λ lam 𝒯 θ₀ W' ℒ₂ hTB h𝒯 hθ₀ (hW'.trans hWG)
    ((Set.ncard_le_ncard hW' hWfin).trans hWθ) hr hS₂ hh₂ hM₂

#print axioms refinement

end Halls

end
end SCG.GMT
