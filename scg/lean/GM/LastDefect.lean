import GM.Companion

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]

-- Adapted from GraphMinor/GM19/Section15b.lean (exists_isolating).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
open GM10 GM11 Topology

theorem isolate_with (test : TangleDatum cap χ → Prop) (hd : χ.IsDisjoint) {𝒮 : Set (ColouredPainting χ)}
    {P₀ : ColouredPainting χ} {n : ℕ} (hn : 8 ≤ n) (_hEven : Even n) {ω : Set S → List α}
    (hω : ∀ side ∈ χ.Φ.longSides, IsBorderLabels P₀ side (ω side))
    {𝒞₁ : Set (Place χ)} {𝒞₂ 𝒞₃ : ℕ → Set (Place χ)} {𝒞₄ 𝒞₅ : Set (Place χ)}
    {B : ℕ} (hB : B = 5 ^ (2 * P₀.Γ.E.ncard + 2) * n)
    (p₁ : ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → ((B + 1 : ℕ) : ℕ∞) ≤ Painting.rep D.rad → B + 1 ≤ D.ord →
      D.rep < B + 1 → ((B + 1 + 2 : ℕ) : ℕ∞) ≤ 2 * Painting.dist D.rad →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₁)
    (p₂ : ∀ a, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → D.IsFlawedInDistance (a + 1) →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (a + 1 + 1) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₂ a)
    (p₃ : ∀ a, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → D.IsFlawedInFreedom a →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (a + 1) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₃ a)
    (p₄ : ∀ side ∈ χ.Φ.longSides, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedOnSide side (n / 2) (ω side) →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (((ω side).length + 1) * (n / 2)) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₄)
    (p₅ : ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      B < D.rep → ((B+2 : ℕ) : ℕ∞) < 2 * Painting.dist D.rad →
      ¬ D.IsFlawedInDistance B → test D →
      ∃ L : RootedLocation D.P.Γ,
        L.Isolates D.tb (4 * n * 5 ^ (2 * P₀.Γ.E.ncard) + 3) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₅)
    {𝒞 : Set (Place χ)} (h₁ : 𝒞₁ ⊆ 𝒞) (h₂ : ∀ a ≤ B, 𝒞₂ a ⊆ 𝒞) (h₃ : ∀ a ≤ B, 𝒞₃ a ⊆ 𝒞)
    (h₄ : 𝒞₄ ⊆ 𝒞) (h₅ : 𝒞₅ ⊆ 𝒞)
    (D : TangleDatum cap χ) (hD : D.P ∈ 𝒮) (hrep : (B : ℕ∞) < Painting.rep D.rad)
    (hdist : (B : ℕ∞) < Painting.dist D.rad) (hord : B + 1 ≤ D.ord)
    (h152 : 3 * n < 2 * D.rep →
      (∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n) ∨
      (∃ F : GM19.Drawing Shat, F.IsCircuitOf D.rad.G ∧ F.E.ncard ≤ 2 * n ∧
        ((∃ side ∈ χ.Φ.longSides, cap.emb '' side ⊆ D.ins F) ∨
          F.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins F).ncard)) ∨
      (∃ side ∈ χ.Φ.longSides, D.NoSideMatch side (n / 2) (ω side)) ∨
      test D) :
    ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
  have hlev : 25 * ((P₀.Γ.E.ncard + 1) * n) ≤ B := hB ▸ level_bound _ _
  set m := P₀.Γ.E.ncard with hm
  have hnc : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left _ (by omega)
  have hB25 : 25 * n ≤ B := by omega
  -- The two reductions: a flaw in distance or in freedom at any level up to `B`.
  have G : ∀ a, 1 ≤ a → a ≤ B → D.IsFlawedInDistance a → ∃ L : RootedLocation D.P.Γ,
      L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
    intro a ha₁ haB hf
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨L, hL, hmem⟩ := p₂ b D hD hf
    exact ⟨L, hL.mono (by omega) hord, h₂ b (by omega) hmem⟩
  have H : ∀ a, a ≤ B → D.IsFlawedInFreedom a → ∃ L : RootedLocation D.P.Γ,
      L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
    intro a haB hf
    obtain ⟨L, hL, hmem⟩ := p₃ a D hD hf
    exact ⟨L, hL.mono (by omega) hord, h₃ a haB hmem⟩
  by_cases hrepT : D.rep < B + 1
  · -- `rep(𝒯)` is small, so (10.3) applies.
    obtain ⟨L, hL, hmem⟩ := p₁ D hD (Order.add_one_le_of_lt hrep |>.trans' (by norm_cast)) hord hrepT
      (two_mul_le_of_lt hdist (by omega))
    exact ⟨L, hL, h₁ hmem⟩
  have hrepB : B < D.rep := by omega
  rcases h152 (by omega) with ⟨r₁, h₁', r₂, h₂', hne, hle⟩ | ⟨F, hF, hcard, hbad⟩ | ⟨s, hs, hno⟩ | hno
  · -- Two poles are close.
    exact G n (by omega) (by omega) ⟨by omega, two_mul_lt_of_lt hdist (by omega), r₁, h₁', r₂, h₂', hne, hle⟩
  · -- A short circuit includes a long side or many vertices of the frame.
    by_cases hclose : ∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ (m + 1) * n
    · obtain ⟨r₁, h₁', r₂, h₂', hne, hle⟩ := hclose
      exact G ((m + 1) * n) (by omega) (by omega)
        ⟨by omega, two_mul_lt_of_lt hdist (by omega), r₁, h₁', r₂, h₂', hne, hle⟩
    · push Not at hclose
      exact H ((m + 1) * n) (by omega) ⟨by omega, hclose, F, hF, by omega, hbad⟩
  · -- A long side has no good edges. All edges of a list are distinct edges of `Γ₀`.
    have hlen : (ω s).length ≤ m := by
      obtain ⟨-, -, c, g, u₀, u₁, -, -, hg, -, -⟩ := hω s hs
      have hinj := hg.2.2.1
      have hmaps : ∀ i, g i ∈ P₀.Γ.E := fun i ↦ (hg.2.2.2.1 i).1
      have hcardg := Set.ncard_le_ncard (s := range g) (t := P₀.Γ.E)
        (by rintro _ ⟨i, rfl⟩; exact hmaps i) P₀.Γ.finite_edges
      rw [← image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ] at hcardg
      simpa using hcardg
    set a := ((ω s).length + 1) * (n / 2) with ha
    have ha₁ : a ≤ (m + 1) * n := Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
    have ha₂ : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
    by_cases hfd : D.IsFlawedInDistance a
    · exact G a ha₂ (by omega) hfd
    by_cases hff : D.IsFlawedInFreedom a
    · exact H a (by omega) hff
    have hflaw : D.IsFlawedOnSide s (n / 2) (ω s) := by
      refine ⟨?_, two_mul_lt_of_lt hdist (by omega), hfd, hff, hno⟩
      have : 2 * ((ω s).length + 1) * (n / 2) = 2 * a := by rw [ha]; ring
      omega
    obtain ⟨L, hL, hmem⟩ := p₄ s hs D hD hflaw
    exact ⟨L, hL.mono (by omega) hord, h₄ hmem⟩
  · -- An internal edge of `Γ₀` has no far apart copies.
    by_cases hfd : D.IsFlawedInDistance B
    · exact G B (by omega) le_rfl hfd
    obtain ⟨L, hL, hmem⟩ := p₅ D hD hrepB (two_mul_lt_of_lt hdist (by omega)) hfd hno
    have hu : 5 ^ (2 * m + 2) * n = 25 * (5 ^ (2 * m) * n) := by rw [pow_add]; ring
    have hv : 4 * n * 5 ^ (2 * m) = 4 * (5 ^ (2 * m) * n) := by ring
    have hw : n ≤ 5 ^ (2 * m) * n := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨L, hL.mono (by omega) hord, h₅ hmem⟩

#print axioms isolate_with

end Paint

end
end SCG.GMT
