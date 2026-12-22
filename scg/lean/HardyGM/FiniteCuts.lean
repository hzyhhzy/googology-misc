import HardyGM.Labels
import HardyGM.Lines
import HardyGM.Catalog

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

def featureCap (a b c v s n : ℕ) :=
  labelCap v s (2*a+b) (2*c+v+3*n)*2

-- Adapted from GraphMinor/GM19/FeatureCount.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Retain all sizes in GM XIX (5.2).
theorem finite_features (hS : IsSurface S) [ConnectedSpace S] {a₀ b₀ c₀ : ℕ}
    (e₀ : S ≃ₜ SurfaceModel a₀ b₀ c₀) (Φ : Frame S) (n : ℕ) :
    ∃ 𝓕 : Set (GM19.Drawing S), 𝓕.Finite ∧
      𝓕.ncard ≤ featureCap a₀ b₀ c₀ Φ.V.ncard Φ.sides.ncard n ∧
      ∀ K, IsFeature Φ K → K.V.ncard + K.E.ncard ≤ n → ∃ K₀ ∈ 𝓕, FeatureEquiv Φ K₀ K := by
  let M := 2*c₀+Φ.V.ncard+3*n
  let L := Labels Φ (2*a₀+b₀) M
  have : Finite L := labels_fin _ _ _
  have cuff := GraphMinor.GM17.ncard_cuffs_of_homeo e₀
  let Q : L → GM19.Drawing S → Prop := fun l K ↦ ∃ b : Fin l.1.1 → 𝕀 → S, FeatureLines Φ K b l.2.1 ∧
    (∀ i, IsLineTag Φ K b l.2.1 i (l.2.2.1 i)) ∧ ((IsEmpty (Fin l.1.1) ∧ l.2.2.2 = none) ∨ ∃ κ, l.2.2.2 = some κ ∧ HasCode b l.2.1 κ.1)
  have hsame : ∀ l K K', Q l K → Q l K' → FeatureEquiv Φ K K' ∨ FeatureRev Φ K K' := by
    rintro ⟨m, inner, tag, κo⟩ K K' ⟨b, D, ht, hc⟩ ⟨b', D', ht', hc'⟩
    obtain ⟨e, he⟩ : ∃ e : S ≃ₜ S, ∀ i, ∀ t : 𝕀, e (b i t) = b' i t := by
      rcases hc with ⟨hemp, -⟩ | ⟨κ, h1, h2⟩
      · exact ⟨Homeomorph.refl S, fun i ↦ (hemp.false i).elim⟩
      · rcases hc' with ⟨-, h3⟩ | ⟨κ', h3, h4⟩
        · simp only at h1 h3
          rw [h1] at h3
          exact absurd h3 (by simp)
        · have hκ : κ = κ' := Option.some.inj (h1.symm.trans h3)
          subst hκ
          obtain ⟨e, he⟩ := homeo_of_code D.family D'.family h2 h4
          refine ⟨e, fun i t ↦ ?_⟩
          have := he i t t.2
          rwa [extI_coe, extI_coe] at this
    obtain ⟨h1, h2, h3, h4⟩ := frame_homeo_of_lines D D' ht ht' e he
    rcases homeo_orientation hS e with h5 | h5
    · exact .inl ⟨e, ⟨h1, h2, h5⟩, h3, h4⟩
    · exact .inr ⟨e, h1, h2, h3, h4, h5⟩
  have hrr : ∀ K K' K'', FeatureRev Φ K K' → FeatureRev Φ K' K'' → FeatureEquiv Φ K K'' := by
    rintro K K' K'' ⟨f, h1, h2, h3, h4, h5⟩ ⟨g, h1', h2', h3', h4', h5'⟩
    refine ⟨f.trans g, ⟨fun v hv ↦ ?_, fun s hs ↦ ?_, fun ω ↦ preserved_of_reversed (h5 ω) (h5' ω)⟩, ?_, ?_⟩
    · show g (f v) = v
      rw [h1 v hv, h1' v hv]
    · have : (f.trans g) '' s = g '' (f '' s) := by
        rw [image_image]
        rfl
      rw [this, h2 s hs, h2' s hs]
    · have : (f.trans g) '' K.U = g '' (f '' K.U) := by
        rw [image_image]
        rfl
      rw [this, h3, h3']
    · have : (f.trans g) '' K.V = g '' (f '' K.V) := by
        rw [image_image]
        rfl
      rw [this, h4, h4']
  obtain ⟨𝓕,hf,cc,h𝓕⟩ := representatives Q (FeatureEquiv Φ) (FeatureRev Φ) hsame hrr
  refine ⟨𝓕,hf,cc.trans (Nat.mul_le_mul_right _ (label_count Φ (2*a₀+b₀) M)),fun K hK hn ↦ h𝓕 K ?_⟩
  obtain ⟨m, b, inner, hm, D⟩ := counted_feature hS Φ K hK
  have hmM : m < M + 1 := by
    have : K.E.ncard ≤ n := by omega
    have : K.V.ncard ≤ n := by omega
    simp only [M]
    omega
  have htag := fun i ↦ exists_line_tag D i
  choose tag htag using htag
  by_cases hne : Nonempty (Fin m)
  · obtain ⟨V, E, 𝓕', hd, h0, h1⟩ := D.cuts
    obtain ⟨κ, hκ, hc⟩ := bounded_codes e₀ hS inner b D.family V E 𝓕' hd h0 h1
    exact ⟨⟨⟨m, hmM⟩, inner, tag, some ⟨κ, hκ⟩⟩, b, D, htag, .inr ⟨⟨κ, hκ⟩, rfl, hc⟩⟩
  · exact ⟨⟨⟨m, hmM⟩, inner, tag, none⟩, b, D, htag, .inl ⟨not_nonempty_iff.mp hne, rfl⟩⟩

#print axioms finite_features

end Rates.Features
end
end SCG.Hardy
