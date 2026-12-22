import HardyGM.Tags

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]
-- Adapted from GraphMinor/GM19/FeatureCode.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Keep the code set determined by the given model.
theorem bounded_codes {I : Type} [Finite I] {a₀ b₀ c₀ : ℕ} (e₀ : S ≃ₜ SurfaceModel a₀ b₀ c₀) (hS : IsSurface S) [ConnectedSpace S] (inner : I → Prop) [Nonempty I] :
    ∀ b : I → 𝕀 → S, IsLineFamily b inner → ∀ (V : Set S) (E 𝓕 : Set (Set S)), IsDissection V E 𝓕 → (∀ i, b i 0 ∈ V ∧ b i 1 ∈ V) →
      (∀ i, range (b i) ⊆ gr V E) → ∃ κ ∈ 𝒫 (boundedCodes inner (2*a₀+b₀) (Nat.card (ArcIx inner))), HasCode b inner κ := by
  classical
  set N := Nat.card (ArcIx inner) with hN
  set B := 2 * a₀ + b₀ with hB
  intro b hb V E 𝓕 hd hV hE
  obtain ⟨Y, tY, t2, ψ, ξ, η, hY, hc⟩ := exists_abstractCut hS hb hd hV hE
  have := hY.1
  have := hY.locallyConnected
  have hA := boundaryArcs_of_cut hb hc
  have hbdS : ∀ y, ψ y ∈ bd S → y ∈ bd Y := fun y hy ↦ by
    obtain ⟨i, v, hv⟩ := hb.cover _ hy
    have hv' : (v : ℝ) ∈ Icc (0 : ℝ) 1 := v.2
    have h₁ : ψ y = ψ (ξ i v) := by rw [hc.hξ i v hv', extI_coe, hv]
    rcases fib_bd hc h₁ with h₂ | h₂
    · rw [h₂]
      exact hc.bdξ i v hv'
    · exact h₂.1
  let κ : Set (PieceCode inner) := {k | k ∈ boundedCodes inner B N ∧ ∃ x : Y, PieceForm (liftArc ξ η : ArcIx inner → ℝ → Y) (connectedComponent x) k.1 k.2.1 k.2.2}
  refine ⟨κ, fun k hk ↦ hk.1, Y, tY, t2, ψ, ξ, η, hY, hc, fun x ↦ ?_, fun k hk ↦ hk.2, fun x ↦ ?_⟩
  · have hW : IsClopen (connectedComponent x) := isClopen_connectedComponent
    obtain ⟨a, b', Ls, hF, h₁, h₂⟩ := exists_pieceForm hY hA hW isConnected_connectedComponent
    obtain ⟨f, hf, -, -⟩ := id hF
    obtain ⟨ht, f₀, hf₀⟩ := presents_ew a b' Ls.length
    obtain ⟨e, -⟩ := presents_homeo (finW_sW _) hf hf₀
    have h₃ := genus_le hc.cont hc.surj (fun y y' h ↦ fib_bd hc h) hbdS hW e e₀
    refine ⟨(a, b', Ls), ⟨⟨?_, ?_, h₁, h₂⟩, x, hF⟩, hF⟩ <;> simp only <;> omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨i⟩ := ‹Nonempty I›
    have hW : IsClopen (connectedComponent x) := isClopen_connectedComponent
    have hnb : ∀ y ∈ connectedComponent x, y ∉ bd Y := fun y hy hb' ↦ by
      obtain ⟨s, u, hu, hsu⟩ := hA.cover y hb'
      have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
      refine hcon s ((isPreconnected_Icc.image _ (hA.cont s)).subset_isClopen hW ⟨y, ⟨u, hu, hsu⟩, hy⟩ (mem_image_of_mem _ h₀))
    have hcl₁ : IsClosed (ψ '' connectedComponent x) := (hW.1.isCompact.image hc.cont).isClosed
    have hcl₂ : IsClosed (ψ '' (connectedComponent x)ᶜ) := (hW.2.isClosed_compl.isCompact.image hc.cont).isClosed
    have hcompl : (ψ '' connectedComponent x)ᶜ = ψ '' (connectedComponent x)ᶜ := by
      ext s
      constructor
      · intro hs
        obtain ⟨y, rfl⟩ := hc.surj s
        exact ⟨y, fun hy ↦ hs (mem_image_of_mem _ hy), rfl⟩
      · rintro ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
        rcases fib_bd hc he with rfl | h₁
        · exact hy hy'
        · exact hnb y' hy' h₁.1
    have hclopen : IsClopen (ψ '' connectedComponent x) := ⟨hcl₁, by
      rw [← isClosed_compl_iff, hcompl]
      exact hcl₂⟩
    have huniv := hclopen.eq_univ ⟨ψ x, mem_image_of_mem _ mem_connectedComponent⟩
    have hempty : (connectedComponent x)ᶜ = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
      have hψy : ψ y ∈ ψ '' (connectedComponent x)ᶜ := mem_image_of_mem _ hy
      rw [← hcompl, huniv] at hψy
      exact hψy (mem_univ _)
    have h₁ : liftArc ξ η (⟨(i, false), .inr rfl⟩ : ArcIx inner) 0 ∈ connectedComponent x := by
      by_contra hn
      have : liftArc ξ η (⟨(i, false), .inr rfl⟩ : ArcIx inner) 0 ∈ (connectedComponent x)ᶜ := hn
      rw [hempty] at this
      exact this
    exact hcon _ h₁

-- Adapted from GraphMinor/GM19/FeatureCount.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Two representatives per code suffice even on orientable surfaces.
theorem representatives {D L : Type} [Finite L] (Q : L → D → Prop) (Eqv Rev : D → D → Prop)
    (hsame : ∀ l K K', Q l K → Q l K' → Eqv K K' ∨ Rev K K') (hrr : ∀ K K' K'', Rev K K' → Rev K' K'' → Eqv K K'') :
    ∃ 𝓕 : Set D, 𝓕.Finite ∧ 𝓕.ncard ≤ Nat.card L * 2 ∧ ∀ K, (∃ l, Q l K) → ∃ K₀ ∈ 𝓕, Eqv K₀ K := by
  classical
  have h1 : ∀ l, ∃ s : Set D, s.Finite ∧ s.ncard ≤ 2 ∧ ∀ K, Q l K → ∃ K₀ ∈ s, Eqv K₀ K := by
    intro l
    by_cases hne : ∃ K, Q l K
    · obtain ⟨K₀, h0⟩ := hne
      by_cases hrev : ∃ K₁, Q l K₁ ∧ Rev K₀ K₁
      · obtain ⟨K₁, h2, h3⟩ := hrev
        refine ⟨{K₀, K₁}, by simp, by by_cases h : K₀ = K₁ <;> simp [h], fun K hK ↦ ?_⟩
        rcases hsame l K₀ K h0 hK with h | h
        · exact ⟨K₀, .inl rfl, h⟩
        · rcases hsame l K₁ K h2 hK with h' | h'
          · exact ⟨K₁, .inr rfl, h'⟩
          · exact ⟨K₀, .inl rfl, hrr _ _ _ h3 h'⟩
      · refine ⟨{K₀}, by simp, by simp, fun K hK ↦ ?_⟩
        rcases hsame l K₀ K h0 hK with h | h
        · exact ⟨K₀, rfl, h⟩
        · exact absurd ⟨K, hK, h⟩ hrev
    · exact ⟨∅, finite_empty, by simp, fun K hK ↦ absurd ⟨K, hK⟩ hne⟩
  choose s hs size hs' using h1
  refine ⟨⋃ l, s l, finite_iUnion hs, union_small s hs size, ?_⟩
  rintro K ⟨l, hl⟩
  obtain ⟨K₀, h0, h2⟩ := hs' l K hl
  exact ⟨K₀, mem_iUnion.mpr ⟨l, h0⟩, h2⟩

#print axioms bounded_codes
#print axioms representatives
end Rates.Features
end
end SCG.Hardy
