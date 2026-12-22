import HardyGM.FlexHearts

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

-- Adapted from GraphMinor/GM20/Section5d.lean (theorem_5_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Modified here to retain the exact class of output hearts.
theorem separate_at {𝓕 : Set (Form α β)} {θ : ℕ} (hθ : 1 ≤ θ) :
    ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → IsFine P.G ℒ →
        IsolatesModulo lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Marked.Stamped P Hot ℒ Q) →
        ∃ (ℒ' : Set (RootedHypergraph α β)) (W' : Set (α ⊕ β)), W' ⊆ W ∧
          IsSuitable lam 𝒯 W' θ P.G ℒ' ∧ (∃ Q ∈ Marked.chains 𝓕 (θ ^ 2), Marked.Stamped P Hot ℒ' Q) ∧
          ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W' θ A B →
            (∀ C ∈ ℒ', (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
            ∀ C ∈ ℒ', ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B) := by
  classical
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
  have t : Marked.Stamped P Hot (f '' ℒ) B := by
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

#print axioms separate_at

end Flex
end
end SCG.Hardy
