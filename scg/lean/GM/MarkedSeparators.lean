import GM.MarkedChain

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

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

variable {ℒ : Set (RootedHypergraph α β)} {ℳ : Set (Hypergraph α β × Hypergraph α β)}
    {P₀ : UnlabeledPatchwork α β} {Hot : Set β}

-- Adapted from GraphMinor/GM20/Section5d.lean (heart_addRoots).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem record_addRoots {P Q : UnlabeledPatchwork α β} {e : RootedHypergraph α β → β}
    {l : List α} (hl : l.Nodup) (hfine : IsFine P.G ℒ)
    (h : IsPatchworkHeart P ℒ e Q) (hfine' : IsFine P.G (addRoots hl '' ℒ)) :
    ∃ Q' e', IsPatchworkHeart P (addRoots hl '' ℒ) e' Q' ∧
      (∀ C ∈ ℒ, e' (addRoots hl C) = e C) ∧
      ChainData Q Q' {v | v ∈ P.G.vertexSet ∧ v ∈ l ∧ v ∉ (rootedLocationCore P.G ℒ).vertexSet} := by
  classical
  have hloc := h.isRootedLocation
  have : Nonempty (RootedHypergraph α β) := ⟨P.G⟩
  have hinj := injOn_addRoots hl hloc
  set f := addRoots (β := β) hl with hf
  let e' : RootedHypergraph α β → β := fun C ↦ e (Function.invFunOn f ℒ C)
  have hinv : ∀ {C}, C ∈ ℒ → Function.invFunOn f ℒ (f C) = C := fun hC ↦
    hinj (Function.invFunOn_mem ⟨_, hC, rfl⟩) hC (Function.invFunOn_eq ⟨_, hC, rfl⟩)
  have he' : ∀ {C}, C ∈ ℒ → e' (f C) = e C := fun hC ↦ congrArg e (hinv hC)
  have hinj' : InjOn e' (f '' ℒ) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ heq
    rw [he' hA, he' hB] at heq
    rw [h.injOn_newEdge hA hB heq]
  have hfin := h.finite hfine
  obtain ⟨Q', hQ'⟩ := exists_heart (isRootedLocation_addRoots hl hloc) hfine' (hfin.image f) hinj'
  refine ⟨Q', e', hQ', fun _ m => he' m, ?_⟩
  have himage : e' '' (f '' ℒ) = e '' ℒ := by
    ext g
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      exact ⟨C, hC, (he' hC).symm⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨f C, ⟨C, hC, rfl⟩, he' hC⟩
  have hinc' : ∀ {g v}, Q'.G.Inc g v ↔ ∃ C ∈ ℒ, e C = g ∧ v ∈ (f C).rootSet := by
    intro g v
    rw [hQ'.inc_iff hfine']
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, h₁, h₂⟩
      exact ⟨C, hC, (he' hC).symm.trans h₁, h₂⟩
    · rintro ⟨C, hC, h₁, h₂⟩
      exact ⟨f C, ⟨C, hC, rfl⟩, (he' hC).trans h₁, h₂⟩
  have hsame : ∀ {C}, C ∈ ℒ → Q'.G.ends (e C) = Q.G.ends (e C) → f C = C := by
    intro C hC hends
    refine addRoots_eq hl C fun x hxl hxV ↦ ?_
    have h₁ : x ∈ Q'.G.ends (e C) := hinc'.mpr
      ⟨C, hC, rfl, (mem_addRoots_rootSet hl C).mpr (Or.inr ⟨hxl, hxV⟩)⟩
    rw [hends] at h₁
    obtain ⟨C', hC', h₂, h₃⟩ := (h.inc_iff hfine).mp h₁
    exact h.injOn_newEdge hC' hC h₂ ▸ h₃
  refine
  { roots_eq := hQ'.roots_eq.trans h.roots_eq.symm
    edgeSet_eq := by
      rw [hQ'.edgeSet_eq_image hfine', h.edgeSet_eq_image hfine, himage]
    dom_eq := by
      rw [hQ'.dom_eq_image hfine', h.dom_eq_image hfine, himage]
    vertexSet_eq := ?_
    disjoint := ?_
    inc_iff := ?_
    exists_edge := ?_
    same_of_ends := ?_
    sameΔ_of_ends := ?_ }
  · rw [hQ'.vertexSet_eq, h.vertexSet_eq]
    ext v
    rw [mem_core_iff, mem_union, mem_core_iff]
    constructor
    · rintro ⟨hv, hall⟩
      by_cases hc : ∀ A ∈ ℒ, v ∈ A.vertexSet → v ∈ A.rootSet
      · exact Or.inl ⟨hv, hc⟩
      · refine Or.inr ⟨hv, ?_, fun h' ↦ hc (mem_core_iff.mp h').2⟩
        push Not at hc
        obtain ⟨C, hC, h₁, h₂⟩ := hc
        rcases (mem_addRoots_rootSet hl C).mp (hall (f C) ⟨C, hC, rfl⟩ h₁) with h₃ | h₃
        · exact absurd h₃ h₂
        · exact h₃.1
    · rintro (⟨hv, hall⟩ | ⟨hv, hl', -⟩)
      · refine ⟨hv, ?_⟩
        rintro _ ⟨C, hC, rfl⟩ hvC
        exact (mem_addRoots_rootSet hl C).mpr (Or.inl (hall C hC hvC))
      · refine ⟨hv, ?_⟩
        rintro _ ⟨C, hC, rfl⟩ hvC
        exact (mem_addRoots_rootSet hl C).mpr (Or.inr ⟨hl', hvC⟩)
  · rw [Set.disjoint_left, h.vertexSet_eq]
    exact fun x hx hx' ↦ hx.2.2 hx'
  · intro g v hv
    rw [h.vertexSet_eq] at hv
    rw [h.inc_iff hfine, hinc']
    constructor
    · rintro ⟨C, hC, h₁, h₂⟩
      exact ⟨C, hC, h₁, (mem_addRoots_rootSet hl C).mpr (Or.inl h₂)⟩
    · rintro ⟨C, hC, h₁, h₂⟩
      refine ⟨C, hC, h₁, ?_⟩
      rcases (mem_addRoots_rootSet hl C).mp h₂ with h₃ | h₃
      · exact h₃
      · exact (mem_core_iff.mp hv).2 C hC h₃.2
  · rintro x ⟨hxG, hxl, hxc⟩
    have hc : ¬ ∀ A ∈ ℒ, x ∈ A.vertexSet → x ∈ A.rootSet := fun h' ↦
      hxc (mem_core_iff.mpr ⟨hxG, h'⟩)
    push Not at hc
    obtain ⟨C, hC, h₁, h₂⟩ := hc
    refine ⟨e C, ?_, hinc'.mpr ⟨C, hC, rfl, (mem_addRoots_rootSet hl C).mpr (Or.inr ⟨hxl, h₁⟩)⟩,
      ?_⟩
    · rw [h.dom_eq_image hfine]
      exact ⟨C, hC, rfl⟩
    · intro g hg
      obtain ⟨C', hC', rfl, h₃⟩ := hinc'.mp hg
      by_cases hCC : C' = C
      · rw [hCC]
      · exfalso
        have hxC' : x ∈ C'.vertexSet := by
          rcases (mem_addRoots_rootSet hl C').mp h₃ with h₄ | h₄
          · exact C'.roots_subset x h₄
          · exact h₄.2
        rcases (hloc.le_complement hC' hC hCC).vertexSet_subset hxC' with h₄ | h₄
        · exact h₄.2 h₁
        · exact h₂ h₄
  · intro g hg hends hd
    rw [h.edgeSet_eq_image hfine] at hg
    obtain ⟨C, hC, rfl⟩ := hg
    have hs := hsame hC hends
    have hfC : f C ∈ f '' ℒ := ⟨C, hC, rfl⟩
    rw [← he' hC, hQ'.μ_newEdge hfC, he' hC, h.μ_newEdge hC, hs]
  · intro g hg hends
    rw [h.edgeSet_eq_image hfine] at hg
    obtain ⟨C, hC, rfl⟩ := hg
    have hs := hsame hC hends
    have hfC : f C ∈ f '' ℒ := ⟨C, hC, rfl⟩
    rw [← he' hC, hQ'.Δ_newEdge hfC, he' hC, h.Δ_newEdge hC, hs]

-- Adapted from GraphMinor/GM20/Section5d.lean (theorem_5_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem separators {𝓕 : Set (Form α β)} (h𝓕 : Rated 𝓕) {θ : ℕ} (hθ : 1 ≤ θ) :
    ∃ 𝓕' : Set (Form α β), Rated 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Stamped P Hot ℒ Q) →
        ∃ (ℒ' : Set (RootedHypergraph α β)) (W' : Set (α ⊕ β)), W' ⊆ W ∧
          IsSuitable lam 𝒯 W' θ P.G ℒ' ∧ (∃ Q ∈ 𝓕', Stamped P Hot ℒ' Q) ∧
          ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W' θ A B →
            (∀ C ∈ ℒ', (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
            ∀ C ∈ ℒ', ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B) := by
  classical
  refine ⟨_, h𝓕.chains (θ ^ 2), ?_⟩
  intro P Hot Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hfine hiso hheart
  obtain ⟨Q₀, hQ₀, e, hQ₀e, mark⟩ := hheart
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
  obtain ⟨Q', e', hQ'heart, he', hchain⟩ := record_addRoots hl hfine hQ₀e hfine'
  have hmem := mem_chain (𝓕 := {Q₀.base}) (k := θ ^ 2) ⟨Q₀.base, rfl, IsCompletionOf.refl _⟩ hchain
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
  let B : Form α β := ⟨Q',Q₀.marks,by rw [hchain.edgeSet_eq]; exact Q₀.subset⟩
  have t : Stamped P Hot (f '' ℒ) B := by
    refine ⟨e',hQ'heart,?_⟩
    intro g m
    obtain ⟨C,l,rfl,u⟩ := mark g m
    have c : f C = C := addRoots_eq hl C (fun _ _ h => u.all ▸ h)
    exact ⟨f C,mem_image_of_mem _ l,he' _ l,by rw [c]; exact u⟩
  refine ⟨f '' ℒ, W', hW'W, ?_, ⟨B,⟨Q₀,hQ₀,rfl,hmem⟩,t⟩, ?_⟩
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

#print axioms separators

end Marked

end Halls

end
end SCG.GMT
