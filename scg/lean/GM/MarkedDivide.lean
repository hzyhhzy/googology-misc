import GM.MarkedCondense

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

-- Adapted from GraphMinor/GM20/Section5g.lean (theorem_5_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem divide [Infinite β] {𝓕 : Set (Form α β)} (h𝓕 : Rated 𝓕) (θ : ℕ) :
    ∃ 𝓕' : Set (Form α β), Rated 𝓕' ∧
      ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → Sparse P.G Hot →
        P.IsRemovable → IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Stamped P Hot ℒ Q) →
        (∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (∀ C ∈ ℒ, (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
          ∀ C ∈ ℒ, ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsSuitable lam 𝒯 W θ P.G ℒ' ∧
          (∃ Q ∈ 𝓕', Stamped P Hot ℒ' Q) ∧
          ∀ C ∈ ℒ', ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
            (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
            (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C) := by
  classical
  have hrem : Rated {W ∈ 𝓕 | W.base.IsRemovable} := h𝓕.mono fun _ h ↦ h.1
  refine ⟨_, hrem.chopped (fun _ h => h.2) (2 * θ^2 + 1),?_⟩
  intro P Hot Λ _ lam 𝒯 θ₀ W ℒ hTB h𝒯 hθ₀ hWG hWθ hs hremP hS hheart hM
  obtain ⟨Q, hQ, e, hQe, mark⟩ := hheart
  have hV : ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B → ∀ C ∈ ℒ,
      (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet := fun _ _ h ↦ (hM h).1
  have hF := splitFamily_splitParts hTB h𝒯 hV
  have hfinM := finite_inM (lam := lam) (W := W) (θ := θ) h𝒯
  have : Finite {p : Hypergraph α β × Hypergraph α β |
      InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2} := hfinM
  let ℳ := {p : Hypergraph α β × Hypergraph α β | InM lam P.G.toHypergraph 𝒯 W θ p.1 p.2}
  have b : Junction (splitParts P.G.toHypergraph ℳ) (separatorSet lam P.G.toHypergraph 𝒯 W θ) := by
    rintro (_ | ⟨p,hp⟩) (_ | ⟨q,hq⟩) n v a d
    · exact absurd rfl n
    · exact mem_separatorSet_iff.mpr ⟨_,_,hq,d,a.2 q hq⟩
    · exact mem_separatorSet_iff.mpr ⟨_,_,hp,a,d.2 p hp⟩
    · have np : p ≠ q := fun h => n (by subst h; rfl)
      exact mem_separatorSet_iff.mpr ⟨_,_,hq,d,(theorem_5_2_proof hTB h𝒯 hp hq np).vertexSet_subset a⟩
  obtain ⟨fin,hz⟩ := separatorSet_finite_ncard (lam := lam) (W := W) (θ := θ) hTB h𝒯 hWG
  have y := hz.trans (Nat.mul_le_mul hWθ (Nat.sub_le θ 1))
  rw [← sq] at y
  obtain ⟨Q', hQ', hcond⟩ := marked_condensation (W := Q) hs b fin
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 y) 1) hF hS.fine ⟨e,hQe,mark⟩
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

#print axioms divide

end Marked

end Halls

end
end SCG.GMT
