import GM.HallVertex
import GraphMinor.GM20.Section7b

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
-- Adapted from GraphMinor/GM20/Section7b.lean (theorem_7_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem lift {𝓕 : Set (UnlabeledPatchwork α β)} (h𝓕 : Steady b0 𝓕) (θ : ℕ) :
    ∃ 𝓕' : Set (UnlabeledPatchwork α β), Steady b0 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β), IsFree P →
      ∀ (θ' : ℕ) (𝒯 : Set (Hypergraph α β × Hypergraph α β)), IsTangle P.G.toHypergraph θ' 𝒯 →
        θ ≤ θ' → ∀ W : Set α, W ⊆ P.G.vertexSet → W.ncard < θ →
        ∀ ℒ : Set (RootedHypergraph α β), IsFine (P.G.slash W) ℒ →
          (∃ Q ∈ 𝓕, HasPatchworkHeart (P.slash W) ℒ Q) →
          ∃ ℒ' : Set (RootedHypergraph α β), IsFine P.G ℒ' ∧ IsRootedLocation P.G ℒ' ∧
            (∀ A ∈ ℒ', W ⊆ A.rootSet) ∧ locationSlash ℒ' W = ℒ ∧
            ∃ Q ∈ 𝓕', HasPatchworkHeart P ℒ' Q := by
  refine ⟨_, Steady.slash h𝓕 θ, fun P hfree θ' 𝒯 h𝒯 hθ' W hWV hWθ ℒ hfine ⟨Q, hQ, e, hheart⟩ ↦ ?_⟩
  have hWfin : W.Finite := P.G.vertexSet_finite.subset hWV
  have hℒ : IsRootedLocation (P.G.slash W) ℒ := hheart.isRootedLocation
  have hfin : ℒ.Finite := hheart.finite hfine
  have hle : ∀ {A}, A ∈ ℒ → A.toHypergraph ≤ quotientVertices P.G.toHypergraph W := fun hA ↦
    (hℒ.isComplemented hA).le
  obtain ⟨l, hl, hset⟩ : ∃ l : List α, l.Nodup ∧ ∀ v, v ∈ l ↔ v ∈ W :=
    ⟨hWfin.toFinset.toList, Finset.nodup_toList _, fun v ↦ by simp⟩
  have hs : ∀ {A}, A ∈ ℒ → (liftRooted P.G hl A).slash W = A := fun hA ↦
    slash_liftRooted (hle hA) hset
  have hne : ℒ.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    subst hn
    refine not_tangle_of_vertexSet_subset h𝒯 (hWθ.trans_le hθ') hWfin (fun v hv ↦ ?_) ?_
    · by_contra hvW
      obtain ⟨A, hA, -⟩ := hfine.1 v ⟨hv, hvW⟩
      exact hA
    · apply Set.eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨A, hA, -⟩ := hfine.2 f hf
      exact hA
  obtain ⟨A₀, hA₀⟩ := hne
  have hroot : ∀ {A}, A ∈ ℒ → W ⊆ (liftRooted P.G hl A).rootSet := fun hA v hv ↦
    (mem_liftRooted_rootSet' (hle hA) hset).mpr (Or.inr hv)
  have hloc := isRootedLocation_lift (hl := hl) hℒ hset hWV
  have hfine' : IsFine P.G (liftRooted P.G hl '' ℒ) := by
    constructor
    · intro v hv
      by_cases hvW : v ∈ W
      · exact ⟨_, ⟨A₀, hA₀, rfl⟩, Or.inr ((hset v).mpr hvW)⟩
      · obtain ⟨A, hA, hvA⟩ := hfine.1 v ⟨hv, hvW⟩
        exact ⟨_, ⟨A, hA, rfl⟩, Or.inl hvA⟩
    · intro f hf
      obtain ⟨A, hA, hfA⟩ := hfine.2 f hf
      exact ⟨_, ⟨A, hA, rfl⟩, hfA⟩
  let e' : RootedHypergraph α β → β := fun B ↦ e (B.slash W)
  have he' : ∀ {A}, A ∈ ℒ → e' (liftRooted P.G hl A) = e A := fun hA ↦ congrArg e (hs hA)
  have hinj : InjOn e' (liftRooted P.G hl '' ℒ) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
    rw [he' hA, he' hB] at h
    rw [hheart.injOn_newEdge hA hB h]
  obtain ⟨Q', hQ'⟩ := exists_heart hloc hfine' (hfin.image _) hinj
  have himg : e' '' (liftRooted P.G hl '' ℒ) = e '' ℒ := by
    ext g
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨A, hA, (he' hA).symm⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨_, ⟨A, hA, rfl⟩, he' hA⟩
  have hE' := hQ'.edgeSet_eq_image hfine'
  have hD' := hQ'.dom_eq_image hfine'
  have hE := hheart.edgeSet_eq_image hfine
  have hD := hheart.dom_eq_image hfine
  refine ⟨_, ⟨hfine', hloc, ?_, ?_, Q', ⟨hD'.trans hE'.symm, W, hWfin, hWθ.le, ?_, Q, hQ, ?_⟩,
    e', hQ'⟩⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hroot hA
  · ext B
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      change (liftRooted P.G hl A).slash W ∈ ℒ
      rw [hs hA]
      exact hA
    · intro hB
      exact ⟨_, ⟨B, hB, rfl⟩, hs hB⟩
  · intro v hv
    rw [hQ'.vertexSet_eq]
    exact root_mem_core hloc ⟨A₀, hA₀, rfl⟩ (hroot hA₀ hv)
  · refine ⟨RootedHypergraph.ext_of ?_ (hE'.trans (himg.trans hE.symm)) ?_ ?_,
      hD'.trans (himg.trans hD.symm), ?_, ?_⟩
    · ext v
      change v ∈ Q'.G.vertexSet \ W ↔ _
      rw [mem_sdiff, hQ'.vertexSet_eq, hheart.vertexSet_eq, mem_core_iff, mem_core_iff]
      constructor
      · rintro ⟨⟨hv, h⟩, hvW⟩
        refine ⟨⟨hv, hvW⟩, fun A hA hvA ↦ ?_⟩
        exact ((mem_liftRooted_rootSet' (hl := hl) (hle hA) hset).mp
          (h _ ⟨A, hA, rfl⟩ (Or.inl hvA))).resolve_right hvW
      · rintro ⟨⟨hv, hvW⟩, h⟩
        refine ⟨⟨hv, ?_⟩, hvW⟩
        rintro _ ⟨A, hA, rfl⟩ (hvA | hvA)
        · exact (mem_liftRooted_rootSet' (hle hA) hset).mpr (Or.inl (h A hA hvA))
        · exact absurd ((hset v).mp hvA) hvW
    · ext g v
      change Q'.G.Inc g v ∧ v ∉ W ↔ _
      rw [hQ'.inc_iff hfine', hheart.inc_iff hfine]
      constructor
      · rintro ⟨⟨_, ⟨A, hA, rfl⟩, rfl, hv⟩, hvW⟩
        exact ⟨A, hA, (he' hA).symm, ((mem_liftRooted_rootSet' (hl := hl) (hle hA) hset).mp
          hv).resolve_right hvW⟩
      · rintro ⟨A, hA, rfl, hv⟩
        exact ⟨⟨_, ⟨A, hA, rfl⟩, he' hA, (mem_liftRooted_rootSet' (hle hA) hset).mpr (Or.inl hv)⟩,
          (hle hA |>.vertexSet_subset (A.roots_subset v hv)).2⟩
    · change marchSlash Q'.G.roots W = Q.G.roots
      rw [hQ'.roots_eq, hheart.roots_eq]
      rfl
    · intro g hg
      rw [hD] at hg
      obtain ⟨A, hA, rfl⟩ := hg
      change marchSlash (Q'.μ (e A)) W = Q.μ (e A)
      have h₁ := hQ'.μ_newEdge (A := liftRooted P.G hl A) ⟨A, hA, rfl⟩
      rw [he' hA] at h₁
      rw [h₁, hheart.μ_newEdge hA]
      exact congrArg RootedHypergraph.roots (hs hA)
    · intro g hg
      rw [hE] at hg
      obtain ⟨A, hA, rfl⟩ := hg
      change patchSlash (Q'.Δ (e A)) W = Q.Δ (e A)
      have h₁ := hQ'.Δ_newEdge (A := liftRooted P.G hl A) ⟨A, hA, rfl⟩
      rw [he' hA] at h₁
      rw [h₁, hheart.Δ_newEdge hA]
      exact patchSlash_feasibleGroupings hfree (hle hA) hset hWV

#print axioms lift

end Halls

end
end SCG.GMT
