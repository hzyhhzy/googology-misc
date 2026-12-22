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

-- Adapted from GraphMinor/GM20/Section5g.lean (theorem_5_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Modified here to retain the exact class of output hearts.
theorem divide_at [Infinite β] {𝓕 : Set (Form α β)} (θ : ℕ) :
    ∀ (P : UnlabeledPatchwork α β) (Hot : Set β) (Λ : Type) [LinearOrder Λ]
        (lam : Hypergraph α β × Hypergraph α β → Λ) (𝒯 : Set (Hypergraph α β × Hypergraph α β))
        (θ₀ : ℕ) (W : Set (α ⊕ β)) (ℒ : Set (RootedHypergraph α β)),
        IsTieBreaker P.G.toHypergraph lam → IsTangle P.G.toHypergraph θ₀ 𝒯 → θ ^ 2 ≤ θ₀ →
        W ⊆ zSet P.G.toHypergraph → W.ncard ≤ θ → Sparse P.G Hot →
        P.IsRemovable → IsSuitable lam 𝒯 W θ P.G ℒ → (∃ Q ∈ 𝓕, Marked.Stamped P Hot ℒ Q) →
        (∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
          (∀ C ∈ ℒ, (A ∩ B).vertexSet ∩ C.vertexSet ⊆ C.rootSet) ∧
          ∀ C ∈ ℒ, ¬ (A ≤ C.toHypergraph ∧ complementHypergraph P.G C ≤ B)) →
        ∃ ℒ' : Set (RootedHypergraph α β), IsSuitable lam 𝒯 W θ P.G ℒ' ∧
          (∃ Q ∈ Marked.chopped {W ∈ 𝓕 | W.base.IsRemovable} (2 * θ^2 + 1), Marked.Stamped P Hot ℒ' Q) ∧
          ∀ C ∈ ℒ', ∀ ⦃A B⦄, InM lam P.G.toHypergraph 𝒯 W θ A B →
            (C.toHypergraph ≤ A ∧ B ≤ complementHypergraph P.G C) ∨
            (C.toHypergraph ≤ B ∧ A ≤ complementHypergraph P.G C) := by
  classical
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

#print axioms divide_at

end Flex
end
end SCG.Hardy
