import GM.MarkedFeasible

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

variable {G₀ C₀ D₀ : RootedHypergraph α β} {Z₀ : Set α}
  {l : List α} {hl : l.Nodup}

def Lit (P : UnlabeledPatchwork α β) (Hot : Set β) (W : Set α)
    (ℒ : Set (RootedHypergraph α β)) (B : Form α β) :=
  ∃ e, IsPatchworkHeart (P.slash W) ℒ e B.base ∧
    ∀ g ∈ B.marks, ∃ C ∈ ℒ, e C = g ∧ Single P.G Hot C

-- Adapted from GraphMinor/GM20/Section7b.lean (theorem_7_2_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem lift {P : UnlabeledPatchwork α β} {W : Set α} {B : Form α β}
    (hfree : IsFree P) (hWV : W ⊆ P.G.vertexSet) (hWθ : W.ncard < θ)
    (hset : ∀ v, v ∈ l ↔ v ∈ W) (hfine : IsFine (P.G.slash W) ℒ)
    (k : ∀ v ∈ P.G.vertexSet, ∃ e, P.G.Inc e v) (m : B ∈ 𝓕)
    (q : Lit P Hot W ℒ B) :
    ∃ B' ∈ restore 𝓕 θ, Stamped P Hot (tidy P.G Hot hl '' ℒ) B' := by
  obtain ⟨e,hheart,mark⟩ := q
  let Q := B.base
  change IsPatchworkHeart (P.slash W) ℒ e Q at hheart
  have hWfin : W.Finite := P.G.vertexSet_finite.subset hWV
  have hℒ : IsRootedLocation (P.G.slash W) ℒ := hheart.isRootedLocation
  have hfin : ℒ.Finite := hheart.finite hfine
  have hle : ∀ {A}, A ∈ ℒ → A.toHypergraph ≤ quotientVertices P.G.toHypergraph W := fun hA ↦
    (hℒ.isComplemented hA).le
  have hs : ∀ {A}, A ∈ ℒ → (tidy P.G Hot hl A).slash W = A := fun hA ↦
    tidy_slash Hot (hle hA) hset
  have hloc := tidy_location (hl := hl) Hot hℒ hset hWV
  have hfine' := tidy_fine (hl := hl) Hot k hℒ hfine hset hWV
  let e' : RootedHypergraph α β → β := fun B ↦ e (B.slash W)
  have he' : ∀ {A}, A ∈ ℒ → e' (tidy P.G Hot hl A) = e A := fun hA ↦ congrArg e (hs hA)
  have hinj : InjOn e' (tidy P.G Hot hl '' ℒ) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ h
    rw [he' hA, he' hB] at h
    rw [hheart.injOn_newEdge hA hB h]
  obtain ⟨Q', hQ'⟩ := exists_heart hloc hfine' (hfin.image _) hinj
  have himg : e' '' (tidy P.G Hot hl '' ℒ) = e '' ℒ := by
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
  let B' : Form α β := ⟨Q', B.marks,by rw [hE',himg,← hE]; exact B.subset⟩
  have st : Stamped P Hot (tidy P.G Hot hl '' ℒ) B' := by
    refine ⟨e',hQ',?_⟩
    intro g h
    obtain ⟨C,j,rfl,d⟩ := mark g h
    exact ⟨_,⟨C,j,rfl⟩,he' j,by rw [tidy,ite_eq_left d]; exact d⟩
  refine ⟨B',⟨W,⟨hD'.trans hE'.symm,hWfin,?_,⟨B,m,rfl,?_⟩,?_⟩,hWθ.le⟩,st⟩
  · intro v hv
    change v ∈ Q'.G.vertexSet
    rw [hQ'.vertexSet_eq]
    refine mem_core_iff.mpr ⟨hWV hv,?_⟩
    rintro _ ⟨C,j,rfl⟩
    exact tidy_inside _ (hle j) hset hv
  · change IsCompletionOf Q (Q'.slash W)
    refine ⟨GM20.RootedHypergraph.ext_of ?_ (hE'.trans (himg.trans hE.symm)) ?_ ?_,
      hD'.trans (himg.trans hD.symm), ?_, ?_⟩
    · ext v
      change v ∈ Q'.G.vertexSet \ W ↔ _
      rw [mem_sdiff, hQ'.vertexSet_eq, hheart.vertexSet_eq, mem_core_iff, mem_core_iff]
      constructor
      · rintro ⟨⟨hv, h⟩, hvW⟩
        refine ⟨⟨hv, hvW⟩, fun A hA hvA ↦ ?_⟩
        obtain ⟨x,y⟩ := tidy_outside (hl := hl) Hot (hle hA) hset hvW
        exact y.mp (h _ ⟨A,hA,rfl⟩ (x.mpr hvA))
      · rintro ⟨⟨hv,hvW⟩,h⟩
        refine ⟨⟨hv,?_⟩,hvW⟩
        rintro _ ⟨A,hA,rfl⟩ hvA
        obtain ⟨x,y⟩ := tidy_outside (hl := hl) Hot (hle hA) hset hvW
        exact y.mpr (h _ hA (x.mp hvA))
    · ext g v
      change Q'.G.Inc g v ∧ v ∉ W ↔ _
      rw [hQ'.inc_iff hfine', hheart.inc_iff hfine]
      constructor
      · rintro ⟨⟨_, ⟨A, hA, rfl⟩, rfl, hv⟩, hvW⟩
        exact ⟨A,hA,(he' hA).symm,
          (tidy_outside (hl := hl) Hot (hle hA) hset hvW).2.mp hv⟩
      · rintro ⟨A,hA,rfl,hv⟩
        have b := (hle hA |>.vertexSet_subset (A.roots_subset v hv)).2
        exact ⟨⟨_,⟨A,hA,rfl⟩,he' hA,(tidy_outside Hot (hle hA) hset b).2.mpr hv⟩,b⟩
    · change marchSlash Q'.G.roots W = Q.G.roots
      rw [hQ'.roots_eq, hheart.roots_eq]
      rfl
    · intro g hg
      rw [hD] at hg
      obtain ⟨A, hA, rfl⟩ := hg
      change marchSlash (Q'.μ (e A)) W = Q.μ (e A)
      have h₁ := hQ'.μ_newEdge (A := tidy P.G Hot hl A) ⟨A, hA, rfl⟩
      rw [he' hA] at h₁
      rw [h₁, hheart.μ_newEdge hA]
      exact congrArg RootedHypergraph.roots (hs hA)
    · intro g hg
      rw [hE] at hg
      obtain ⟨A, hA, rfl⟩ := hg
      change patchSlash (Q'.Δ (e A)) W = Q.Δ (e A)
      have h₁ := hQ'.Δ_newEdge (A := tidy P.G Hot hl A) ⟨A, hA, rfl⟩
      rw [he' hA] at h₁
      rw [h₁, hheart.Δ_newEdge hA]
      exact tidy_feasible Hot hfree (hle hA) hset hWV
  · intro g h v hv i
    obtain ⟨C,u,rfl,d⟩ := mark g h
    change v ∈ Q'.G.ends (e C) at i
    have b := hQ'.ends_newEdge (A := tidy P.G Hot hl C) ⟨C,u,rfl⟩
    rw [he' u,tidy,ite_eq_left d] at b
    rw [b] at i
    exact (hle u |>.vertexSet_subset (C.roots_subset v i)).2 hv

#print axioms lift

end Marked

end Halls

end
end SCG.GMT
