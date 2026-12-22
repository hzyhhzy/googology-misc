import HardyGM.Assemble
import GraphMinor.Surface.Triangulate

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

variable {X : Type} [TopologicalSpace X] [T2Space X]

-- Adapted from GraphMinor/Surface/Triangulate.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Quantitative version of IsDissection.exists_coned using its vertex count.
theorem cone_size [Nonempty X] {V : Set X} {E 𝓕 : Set (Set X)} (h : IsDissection V E 𝓕) (hV : V ⊆ ⋃₀ E)
    (hs : ∀ e ∈ E, ∀ f ∈ E, e ∩ V = f ∩ V → e = f) :
    ∃ (V₂ : Set X) (E₂ 𝓕₂ : Set (Set X)), IsTriang V₂ E₂ 𝓕₂ ∧
      V₂.ncard = V.ncard + 𝓕.ncard := by
  classical
  have hg := h.graph
  have hVb : ∀ Φ ∈ 𝓕, Φ ∩ V ⊆ discBd Φ := fun Φ hΦ y hy => by
    by_contra hn
    exact Set.disjoint_left.mp (h.int Φ hΦ) ⟨hy.1, hn⟩ (hV hy.2)
  have hch : ∀ Φ ∈ 𝓕, ∃ (c : X) (𝓛 𝓒 : Set (Set X)), c ∈ discInt Φ ∧ IsChordFan Φ (insert c (Φ ∩ V)) 𝓛 𝓒 ∧
      𝓛.ncard = (Φ ∩ V).ncard ∧ 𝓒.ncard = (Φ ∩ V).ncard ∧
      (∀ L ∈ 𝓛, ∃ p ∈ Φ ∩ V, IsLineWithEnds L c p ∧ L ∩ discBd Φ = {p}) ∧
      ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ≠ L' → L ∩ L' = {c} := fun Φ hΦ => by
    obtain ⟨a, b, ha, hb, hab⟩ := h.two_vertices hΦ
    exact exists_cone (h.disc Φ hΦ) (hg.fin.subset inter_subset_right) (hVb Φ hΦ) ha hb hab
  choose! c 𝓛 𝓒 hc hfan hnL hnS hsp hpr using hch
  have hIntOff : ∀ Φ ∈ 𝓕, ∀ Φ' ∈ 𝓕, Φ ≠ Φ' → ∀ y ∈ Φ, y ∈ Φ' → y ∈ discBd Φ := fun Φ hΦ Φ' hΦ' hne y h1 h2 => by
    by_contra hn
    exact Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' hne) ⟨h1, hn⟩ h2
  have hcIn : ∀ Φ ∈ 𝓕, ∀ Φ' ∈ 𝓕, c Φ ∈ Φ' → Φ' = Φ := fun Φ hΦ Φ' hΦ' h1 => by
    by_contra hne
    exact Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' (Ne.symm hne)) (hc Φ hΦ) h1
  have hcE : ∀ Φ ∈ 𝓕, c Φ ∉ ⋃₀ E := fun Φ hΦ h1 => Set.disjoint_left.mp (h.int Φ hΦ) (hc Φ hΦ) h1
  have hcΦ : ∀ Φ ∈ 𝓕, c Φ ∈ Φ := fun Φ hΦ => (hc Φ hΦ).1
  have hbdn : ∀ Φ ∈ 𝓕, c Φ ∉ discBd Φ := fun Φ hΦ => (hc Φ hΦ).2
  have hcV : ∀ Φ ∈ 𝓕, c Φ ∉ V := fun Φ hΦ h1 => hcE Φ hΦ (hV h1)
  have hfS : ∀ Φ ∈ 𝓕, ∀ Ψ ∈ 𝓒 Φ, Ψ ⊆ Φ := fun Φ hΦ Ψ hΨ => (hfan Φ hΦ).sub Ψ hΨ
  have hfL : ∀ Φ ∈ 𝓕, ∀ L ∈ 𝓛 Φ, L ⊆ Φ := fun Φ hΦ L hL => (hfan Φ hΦ).subL L hL
  have hintΨ : ∀ Φ ∈ 𝓕, ∀ Ψ ∈ 𝓒 Φ, discInt Ψ ⊆ discInt Φ := fun Φ hΦ Ψ hΨ y hy =>
    ⟨hfS Φ hΦ Ψ hΨ hy.1, fun h' => Set.disjoint_left.mp ((hfan Φ hΦ).int Ψ hΨ) hy (.inl h')⟩
  have hLV : ∀ Φ ∈ 𝓕, ∀ L ∈ 𝓛 Φ, ∀ y ∈ L, y ∈ discBd Φ → y ∈ V := fun Φ hΦ L hL y h1 h2 => by
    obtain ⟨p, hp, -, h3⟩ := hsp Φ hΦ L hL
    have h4 : y ∈ L ∩ discBd Φ := ⟨h1, h2⟩
    rw [h3] at h4
    exact h4 ▸ hp.2
  have hEbd : ∀ Φ ∈ 𝓕, ∀ y ∈ Φ, y ∈ ⋃₀ E → y ∈ discBd Φ := fun Φ hΦ y h1 h2 => by
    by_contra hn
    exact Set.disjoint_left.mp (h.int Φ hΦ) ⟨h1, hn⟩ h2
  have hEnd : ∀ Φ ∈ 𝓕, ∀ L ∈ 𝓛 Φ, ∃ p ∈ Φ ∩ V, p ≠ c Φ ∧ L ∩ (V ∪ c '' 𝓕) = {c Φ, p} ∧ IsLineWithEnds L (c Φ) p := by
    intro Φ hΦ L hL
    obtain ⟨p, hp, hl, h3⟩ := hsp Φ hΦ L hL
    refine ⟨p, hp, fun h4 => hcV Φ hΦ (h4 ▸ hp.2), ?_, hl⟩
    ext y
    constructor
    · rintro ⟨h4, h5 | ⟨Φ', hΦ', rfl⟩⟩
      · have h6 : c Φ ∈ L ∧ y ∈ discBd Φ := ⟨hl.left_mem, hVb Φ hΦ ⟨hfL Φ hΦ L hL h4, h5⟩⟩
        have h7 : y ∈ L ∩ discBd Φ := ⟨h4, h6.2⟩
        rw [h3] at h7
        exact .inr h7
      · have := hcIn Φ' hΦ' Φ hΦ (hfL Φ hΦ L hL h4)
        subst this
        exact .inl rfl
    · rintro (rfl | rfl)
      · exact ⟨hl.left_mem, .inr ⟨Φ, hΦ, rfl⟩⟩
      · exact ⟨hl.right_mem, .inl hp.2⟩
  let V₂ : Set X := V ∪ c '' 𝓕
  let S₂ : Set (Set X) := ⋃ Φ ∈ 𝓕, 𝓛 Φ
  let E₂ : Set (Set X) := E ∪ S₂
  let 𝓕₂ : Set (Set X) := ⋃ Φ ∈ 𝓕, 𝓒 Φ
  have hdS₂ : ∀ Φ ∈ 𝓕, ∀ Φ' ∈ 𝓕, Φ ≠ Φ' → Disjoint (𝓛 Φ) (𝓛 Φ') := fun Φ hΦ Φ' hΦ' hne =>
    Set.disjoint_left.mpr fun L h1 h2 => by
      obtain ⟨p, -, hl, -⟩ := hsp Φ hΦ L h1
      exact hne (hcIn Φ hΦ Φ' hΦ' (hfL Φ' hΦ' L h2 hl.left_mem)).symm
  have hd𝓒 : ∀ Φ ∈ 𝓕, ∀ Φ' ∈ 𝓕, Φ ≠ Φ' → Disjoint (𝓒 Φ) (𝓒 Φ') := fun Φ hΦ Φ' hΦ' hne =>
    Set.disjoint_left.mpr fun Ψ h1 h2 => by
      obtain ⟨y, hy⟩ := ((hfan Φ hΦ).disc Ψ h1).discInt_nonempty
      exact Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' hne) (hintΨ Φ hΦ Ψ h1 hy) (hfS Φ' hΦ' Ψ h2 hy.1)
  have hdES : Disjoint E S₂ := Set.disjoint_left.mpr fun e he hS => by
    obtain ⟨Φ, hΦ, hL⟩ : ∃ Φ ∈ 𝓕, e ∈ 𝓛 Φ := by simpa [S₂] using hS
    obtain ⟨p, -, hl, -⟩ := hsp Φ hΦ e hL
    exact hcE Φ hΦ ⟨e, he, hl.left_mem⟩
  have hfinS : S₂.Finite := h.fin.biUnion fun Φ hΦ => (hfan Φ hΦ).finL
  have hfin𝓕₂ : 𝓕₂.Finite := h.fin.biUnion fun Φ hΦ => (hfan Φ hΦ).finS
  have hcinj : InjOn c 𝓕 := fun Φ hΦ Φ' hΦ' h1 => (hcIn Φ hΦ Φ' hΦ' (h1 ▸ hcΦ Φ' hΦ')).symm
  have hdVc : Disjoint V (c '' 𝓕) := Set.disjoint_right.mpr fun _ ⟨Φ, hΦ, h1⟩ h2 => hcV Φ hΦ (h1 ▸ h2)
  have hmS : ∀ {L}, L ∈ S₂ → ∃ Φ ∈ 𝓕, L ∈ 𝓛 Φ := fun {L} hL => by simpa [S₂] using hL
  have hm𝓕 : ∀ {Ψ}, Ψ ∈ 𝓕₂ → ∃ Φ ∈ 𝓕, Ψ ∈ 𝓒 Φ := fun {Ψ} hΨ => by simpa [𝓕₂] using hΨ
  have hEV₂ : ∀ e ∈ E, e ∩ V₂ = e ∩ V := fun e he => by
    ext y
    constructor
    · rintro ⟨h1, h2 | ⟨Φ, hΦ, rfl⟩⟩
      · exact ⟨h1, h2⟩
      · exact absurd ⟨e, he, h1⟩ (hcE Φ hΦ)
    · exact fun h1 => ⟨h1.1, .inl h1.2⟩
  have hgraph : IsGraph V₂ E₂ := by
    refine ⟨hg.fin.union (h.fin.image _), hg.fine.union hfinS, ?_, ?_⟩
    · rintro e (he | he)
      · obtain ⟨u, v, huv, hl, hi⟩ := hg.edge e he
        exact ⟨u, v, huv, hl, (hEV₂ e he).trans hi⟩
      · obtain ⟨Φ, hΦ, hL⟩ := hmS he
        obtain ⟨p, -, hne, hi, hl⟩ := hEnd Φ hΦ e hL
        exact ⟨c Φ, p, hne.symm, hl, hi⟩
    · have hmix : ∀ e ∈ E, ∀ L ∈ S₂, ∀ y ∈ e, y ∈ L → y ∈ V₂ := fun e he L hL y h1 h2 => by
        obtain ⟨Φ, hΦ, hL⟩ := hmS hL
        exact .inl (hLV Φ hΦ L hL y h2 (hEbd Φ hΦ y (hfL Φ hΦ L hL h2) ⟨e, he, h1⟩))
      rintro e (he | he) f (hf | hf) hne y ⟨h1, h2⟩
      · exact .inl (hg.disj e he f hf hne ⟨h1, h2⟩)
      · exact hmix e he f hf y h1 h2
      · exact hmix f hf e he y h2 h1
      · obtain ⟨Φ, hΦ, hL⟩ := hmS he
        obtain ⟨Φ', hΦ', hL'⟩ := hmS hf
        by_cases hq : Φ = Φ'
        · subst hq
          have h3 : y ∈ e ∩ f := ⟨h1, h2⟩
          rw [hpr Φ hΦ e hL f hL' hne] at h3
          exact .inr ⟨Φ, hΦ, h3.symm⟩
        · exact .inl (hLV Φ hΦ e hL y h1 (hIntOff Φ hΦ Φ' hΦ' hq y (hfL Φ hΦ e hL h1) (hfL Φ' hΦ' f hL' h2)))
  have hsimple : ∀ e ∈ E₂, ∀ f ∈ E₂, e ∩ V₂ = f ∩ V₂ → e = f := by
    have hcross : ∀ e ∈ E, ∀ L ∈ S₂, e ∩ V₂ ≠ L ∩ V₂ := fun e he L hL h1 => by
      obtain ⟨Φ, hΦ, hL⟩ := hmS hL
      obtain ⟨p, -, hl, -⟩ := hsp Φ hΦ L hL
      have h2 : c Φ ∈ L ∩ V₂ := ⟨hl.left_mem, .inr ⟨Φ, hΦ, rfl⟩⟩
      rw [← h1] at h2
      exact hcE Φ hΦ ⟨e, he, h2.1⟩
    rintro e (he | he) f (hf | hf) h1
    · rw [hEV₂ e he, hEV₂ f hf] at h1
      exact hs e he f hf h1
    · exact absurd h1 (hcross e he f hf)
    · exact absurd h1.symm (hcross f hf e he)
    · obtain ⟨Φ, hΦ, hL⟩ := hmS he
      obtain ⟨Φ', hΦ', hL'⟩ := hmS hf
      obtain ⟨p, hp, -, -, hl⟩ := hEnd Φ hΦ e hL
      obtain ⟨p', hp', -, -, hl'⟩ := hEnd Φ' hΦ' f hL'
      have h2 : c Φ ∈ f ∩ V₂ := h1 ▸ ⟨hl.left_mem, .inr ⟨Φ, hΦ, rfl⟩⟩
      have := (hcIn Φ hΦ Φ' hΦ' (hfL Φ' hΦ' f hL' h2.1)).symm
      subst this
      by_contra hne
      have h3 : p ∈ f ∩ V₂ := h1 ▸ ⟨hl.right_mem, .inl hp.2⟩
      have h4 : p ∈ e ∩ f := ⟨hl.right_mem, h3.1⟩
      rw [hpr Φ hΦ e hL f hL' hne] at h4
      exact hbdn Φ hΦ (h4 ▸ hVb Φ hΦ hp)
  have hdis : IsDissection V₂ E₂ 𝓕₂ := by
    refine ⟨hgraph, hfin𝓕₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Ψ hΨ
      obtain ⟨Φ, hΦ, hΨ⟩ := hm𝓕 hΨ
      exact (hfan Φ hΦ).disc Ψ hΨ
    · rw [eq_univ_iff_forall]
      intro y
      obtain ⟨Φ, hΦ, hy⟩ := (eq_univ_iff_forall.mp h.cover) y
      rw [← (hfan Φ hΦ).cover] at hy
      obtain ⟨Ψ, hΨ, hy⟩ := hy
      exact ⟨Ψ, by simpa [𝓕₂] using ⟨Φ, hΦ, hΨ⟩, hy⟩
    · intro Ψ hΨ y hy
      obtain ⟨Φ, hΦ, hΨ⟩ := hm𝓕 hΨ
      rcases (hfan Φ hΦ).bd Ψ hΨ hy with h1 | ⟨L, hL, h1⟩
      · obtain ⟨e, he, h2⟩ := h.bd Φ hΦ h1
        exact ⟨e, .inl he, h2⟩
      · exact ⟨L, .inr (by simpa [S₂] using ⟨Φ, hΦ, hL⟩), h1⟩
    · intro Ψ hΨ
      obtain ⟨Φ, hΦ, hΨ⟩ := hm𝓕 hΨ
      refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨e, he | he, h1⟩
      · exact Set.disjoint_left.mp (h.int Φ hΦ) (hintΨ Φ hΦ Ψ hΨ hy) ⟨e, he, h1⟩
      · obtain ⟨Φ', hΦ', hL⟩ := hmS he
        by_cases hq : Φ = Φ'
        · subst hq
          exact Set.disjoint_left.mp ((hfan Φ hΦ).int Ψ hΨ) hy (.inr ⟨e, hL, h1⟩)
        · exact Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' hq) (hintΨ Φ hΦ Ψ hΨ hy) (hfL Φ' hΦ' e hL h1)
    · intro Ψ hΨ Ψ' hΨ' hne
      obtain ⟨Φ, hΦ, hΨ⟩ := hm𝓕 hΨ
      obtain ⟨Φ', hΦ', hΨ'⟩ := hm𝓕 hΨ'
      by_cases hq : Φ = Φ'
      · subst hq
        exact (hfan Φ hΦ).disj Ψ hΨ Ψ' hΨ' hne
      · exact Set.disjoint_left.mpr fun y hy hy' =>
          Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' hq) (hintΨ Φ hΦ Ψ hΨ hy) (hfS Φ' hΦ' Ψ' hΨ' hy')
    · intro y hy
      have hyV : y ∉ V := fun h1 => hy (.inl h1)
      have hyQ : ∀ Φ ∈ 𝓕, y ∉ insert (c Φ) (Φ ∩ V) := fun Φ hΦ h1 => by
        rcases h1 with h1 | h1
        · exact hy (.inr ⟨Φ, hΦ, h1.symm⟩)
        · exact hyV h1.2
      by_cases hint : ∃ Φ ∈ 𝓕, y ∈ discInt Φ
      · obtain ⟨Φ, hΦ, hyi⟩ := hint
        have hsub : {Ψ ∈ 𝓕₂ | y ∈ Ψ} ⊆ {Ψ ∈ 𝓒 Φ | y ∈ Ψ} := by
          rintro Ψ ⟨hΨ, h1⟩
          obtain ⟨Φ', hΦ', hΨ⟩ := hm𝓕 hΨ
          by_cases hq : Φ = Φ'
          · subst hq
            exact ⟨hΨ, h1⟩
          · exact absurd (hfS Φ' hΦ' Ψ hΨ h1) (Set.disjoint_left.mp (h.disj Φ hΦ Φ' hΦ' hq) hyi)
        exact (encard_le_encard hsub).trans ((hfan Φ hΦ).count₂ y (hyQ Φ hΦ))
      · push Not at hint
        have hle : ∀ Φ ∈ {Φ ∈ 𝓕 | y ∈ Φ}, ({Ψ ∈ 𝓒 Φ | y ∈ Ψ}).encard ≤ 1 := by
          rintro Φ ⟨hΦ, h1⟩
          have hb : y ∈ discBd Φ := by
            by_contra hn
            exact hint Φ hΦ ⟨h1, hn⟩
          exact (hfan Φ hΦ).count₁ y hb (hyQ Φ hΦ)
        have hown : ∀ Ψ, Ψ ∈ 𝓕₂ → ∃ Φ ∈ 𝓕, Ψ ∈ 𝓒 Φ := fun Ψ hΨ => hm𝓕 hΨ
        choose! own hown₁ hown₂ using hown
        have hle2 : ({Ψ ∈ 𝓕₂ | y ∈ Ψ}).encard ≤ ({Φ ∈ 𝓕 | y ∈ Φ}).encard := by
          refine encard_le_encard_of_injOn (f := own) ?_ ?_
          · rintro Ψ ⟨hΨ, h1⟩
            exact ⟨hown₁ Ψ hΨ, hfS _ (hown₁ Ψ hΨ) Ψ (hown₂ Ψ hΨ) h1⟩
          · rintro Ψ ⟨hΨ, h1⟩ Ψ' ⟨hΨ', h2⟩ h3
            have hm : own Ψ ∈ {Φ ∈ 𝓕 | y ∈ Φ} := ⟨hown₁ Ψ hΨ, hfS _ (hown₁ Ψ hΨ) Ψ (hown₂ Ψ hΨ) h1⟩
            refine encard_le_one_iff.mp (hle _ hm) Ψ Ψ' ⟨hown₂ Ψ hΨ, h1⟩ ⟨?_, h2⟩
            rw [h3]
            exact hown₂ Ψ' hΨ'
        exact hle2.trans (h.count y hyV)
  have htri : IsTriang V₂ E₂ 𝓕₂ := by
    refine ⟨hdis, ?_, ?_, hsimple⟩
    · rintro y (hy | ⟨Φ, hΦ, rfl⟩)
      · obtain ⟨e, he, h1⟩ := hV hy
        exact ⟨e, .inl he, h1⟩
      · obtain ⟨a, b, ha, -, -⟩ := h.two_vertices hΦ
        have hn : (Φ ∩ V).Nonempty := ⟨a, ha⟩
        have hL : (𝓛 Φ).Nonempty := by
          rw [← ncard_pos ((hfan Φ hΦ).finL), hnL Φ hΦ]
          exact (ncard_pos (hg.fin.subset inter_subset_right)).mpr hn
        obtain ⟨L, hL⟩ := hL
        obtain ⟨p, -, hl, -⟩ := hsp Φ hΦ L hL
        exact ⟨L, .inr (by simpa [S₂] using ⟨Φ, hΦ, hL⟩), hl.left_mem⟩
    intro Ψ hΨ
    obtain ⟨Φ, hΦ, hΨ⟩ := hm𝓕 hΨ
    have h1 : Ψ ∩ V₂ = Ψ ∩ insert (c Φ) (Φ ∩ V) := by
      ext y
      constructor
      · rintro ⟨h2, h3 | ⟨Φ', hΦ', rfl⟩⟩
        · exact ⟨h2, .inr ⟨hfS Φ hΦ Ψ hΨ h2, h3⟩⟩
        · have := hcIn Φ' hΦ' Φ hΦ (hfS Φ hΦ Ψ hΨ h2)
          subst this
          exact ⟨h2, .inl rfl⟩
      · rintro ⟨h2, h3 | h3⟩
        · exact ⟨h2, .inr ⟨Φ, hΦ, h3.symm⟩⟩
        · exact ⟨h2, .inl h3.2⟩
    rw [h1]
    exact (hfan Φ hΦ).three Ψ hΨ
  refine ⟨V₂,E₂,𝓕₂,htri,?_⟩
  rw [ncard_union_eq hdVc hg.fin (h.fin.image _), hcinj.ncard_image]

theorem SmallCells.triang [Nonempty X] {m : ℕ} (s : SmallCells m X) :
    ∃ (V : Set X) (E H : Set (Set X)), IsTriang V E H ∧ V.ncard ≤ 28*m+2 := by
  obtain ⟨V,E,H,h,l,k,n⟩ := s
  obtain ⟨V₁,E₁,g,_,w,_,d,t,_,_⟩ := h.trim.exists_halves inter_subset_right
  obtain ⟨V₂,E₂,H₂,v,b⟩ := cone_size g w d
  refine ⟨_,_,_,v,?_⟩
  have c := ncard_le_ncard (inter_subset_left : V ∩ ⋃₀ E ⊆ V) h.graph.fin
  omega

#print axioms SmallCells.triang

end Rates.Polygon
end
end SCG.Hardy
