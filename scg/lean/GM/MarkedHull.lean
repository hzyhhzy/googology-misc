import GM.Marked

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

-- Adapted from GraphMinor/GM20/Section9c.lean (exists_side).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
omit [Preorder Ω] in
theorem exact_side (X : GradedSurface) (F : CuffParam X.S)
    {P : UnlabeledPatchwork α β} {Q : Patchwork Ω α β} {Γ : GM20.Painting X.S}
    {h : GM20.Hull (X := X) Γ P.G.toHypergraph}
    (hb : IsHulledBy P h) (hQ : IsCompletionOf P Q) :
    ∃ B : Side X F Q, B.Γ = Γ ∧ B.h.cell = h.cell := by
  classical
  have hG : P.G.toHypergraph = Q.G.toHypergraph := by rw [hQ.G_eq]
  have hEe : ∀ e ∈ Q.G.edgeSet, e ∈ P.G.edgeSet := fun e he ↦ by
    rw [hQ.G_eq] at he
    exact he
  let h' : Hull Γ Q.G.toHypergraph := h.transfer hG
  have hcell : ∀ c ∈ Γ.C, h'.cell c ∈ Q.G.edgeSet := fun c hc ↦ h'.cell_bijOn.mapsTo hc
  have hΔ : ∀ c ∈ Γ.C, Q.Δ (h.cell c) = P.Δ (h.cell c) := fun c hc ↦
    hQ.Δ_eq (hEe _ (hcell c hc))
  have hpm : ∀ {n₁ n₂ M}, IsCellPairing h n₁ n₂ M → IsCellPairing h' n₁ n₂ M := fun hM ↦
    ⟨hM.isPairing, hM.verts_eq, hM.adj, hM.components⟩
  obtain ⟨C⟩ : Nonempty (∀ Θ (hΘ : Θ ∈ cuffs X.S), CuffCycle Γ (F Θ hΘ)) :=
    ⟨fun Θ hΘ ↦ (exists_cuffCycle Γ hΘ (F Θ hΘ)).some⟩
  have hbΘ : ∀ {Θ}, Θ ∈ cuffs X.S → Θ ⊆ bd X.S := fun hΘ ↦ cuff_subset_bd hΘ
  have hborder : ∀ {Θ} (hΘ : Θ ∈ cuffs X.S) m, Painting.IsBorder ((C Θ hΘ).cell m) := by
    intro Θ hΘ m
    obtain ⟨y, hy, hyΘ⟩ := (C Θ hΘ).meets m
    exact ⟨y, hy, hbΘ hΘ hyΘ⟩
  let R : Set X.S → (⊤ : SimpleGraph α).Subgraph → Prop := fun c M ↦
    ∀ n₁ n₂, Γ.γ c = [n₁, n₂] → IsCellPairing h' n₁ n₂ M ∧ (M ∈ Q.Δ (h.cell c) ∨
    (M.deleteEdges {s(h.node n₁, h.node n₂)} ∈ Q.Δ (h.cell c) ∧
      ∃ c' ∈ Γ.C, ¬ Painting.IsBorder c' ∧ n₁ ∈ tilde c' ∧ n₂ ∈ tilde c'))
  have hR : ∀ c, c ∈ Γ.C ∧ Painting.IsBorder c → ∃ M, R c M := by
    rintro c ⟨hc, hbc⟩
    obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hbc
    obtain ⟨m, -, rfl⟩ := (C Θ hΘ).exists_cell c hc hcΘ
    have hsome : ∃ a b, Γ.γ ((C Θ hΘ).cell m) = [a, b] ∧ a ≠ b ∧
        a ∈ tilde ((C Θ hΘ).cell m) ∧ b ∈ tilde ((C Θ hΘ).cell m) := by
      have h₁ : (C Θ hΘ).pos m ∈ tilde ((C Θ hΘ).cell m) := by
        rw [(C Θ hΘ).tilde_eq]
        exact Or.inl rfl
      have h₂ : (C Θ hΘ).pos (m + 1) ∈ tilde ((C Θ hΘ).cell m) := by
        rw [(C Θ hΘ).tilde_eq]
        exact Or.inr rfl
      have hne := (C Θ hΘ).pos_ne_succ m
      rcases (C Θ hΘ).γ_eq m with h₃ | h₃
      · exact ⟨_, _, h₃, hne, h₁, h₂⟩
      · exact ⟨_, _, h₃, hne.symm, h₂, h₁⟩
    obtain ⟨a, b, hab, hne, ha, hb'⟩ := hsome
    obtain ⟨M, h₁, h₂⟩ := hb.border_pairing _ hc hbc a ha b hb' hne
    refine ⟨M, fun n₁ n₂ hn ↦ ?_⟩
    rw [hab] at hn
    simp only [List.cons.injEq, and_true] at hn
    obtain ⟨rfl, rfl⟩ := hn
    rw [hΔ _ hc]
    exact ⟨hpm h₁, h₂⟩
  choose! M hM using hR
  have hpair : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, IsCellPairing h' ((C Θ hΘ).pos m) ((C Θ hΘ).pos (m + 1))
      (M ((C Θ hΘ).cell m)) := by
    intro Θ hΘ m
    have h₁ := hM _ ⟨(C Θ hΘ).cell_mem m, hborder hΘ m⟩
    rcases (C Θ hΘ).γ_eq m with h₂ | h₂
    · exact (h₁ _ _ h₂).1
    · exact (h₁ _ _ h₂).1.symm
  have hdisj : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, h'.node ((C Θ hΘ).pos m) ∉ h'.border ((C Θ hΘ).pos m) := by
    intro Θ hΘ m hmem
    have hN := (C Θ hΘ).mem_N m
    exact Set.disjoint_left.mp (h'.border_disjoint _ ⟨hN, hbΘ hΘ ((C Θ hΘ).mem_cuff m)⟩) hmem
      ⟨_, hN, rfl⟩
  have hfin : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, (h'.border ((C Θ hΘ).pos m)).Finite := fun Θ hΘ m ↦
    Q.G.vertexSet_finite.subset (h'.border_subset _ ⟨(C Θ hΘ).mem_N m, hbΘ hΘ ((C Θ hΘ).mem_cuff m)⟩)
  have hseq := fun Θ (hΘ : Θ ∈ cuffs X.S) ↦ exists_cuffLabels (ρ := X.ρ Θ) h' (C Θ hΘ) M (hfin Θ hΘ)
    (fun m ↦ h'.border_ncard Θ hΘ _ ⟨(C Θ hΘ).mem_N m, (C Θ hΘ).mem_cuff m⟩) (hdisj Θ hΘ) (hpair Θ hΘ)
  choose s hs₁ hs₂ hs₃ hs₄ using hseq
  let π : X.S → List α := fun n ↦
    if hn : ∃ (Θ : Set X.S) (hΘ : Θ ∈ cuffs X.S) (m : ℕ), m < (C Θ hΘ).k ∧ (C Θ hΘ).pos m = n then
      s hn.choose hn.choose_spec.choose hn.choose_spec.choose_spec.choose else []
  have huniq : ∀ Θ₁ (h₁ : Θ₁ ∈ cuffs X.S) m₁ Θ₂ (h₂ : Θ₂ ∈ cuffs X.S) m₂, m₁ < (C Θ₁ h₁).k →
      m₂ < (C Θ₂ h₂).k → (C Θ₁ h₁).pos m₁ = (C Θ₂ h₂).pos m₂ → s Θ₁ h₁ m₁ = s Θ₂ h₂ m₂ := by
    intro Θ₁ h₁ m₁ Θ₂ h₂ m₂ hm₁ hm₂ heq
    obtain rfl := cuff_eq_of_mem h₁ h₂ ((C Θ₁ h₁).mem_cuff m₁) (heq ▸ (C Θ₂ h₂).mem_cuff m₂)
    rcases lt_trichotomy m₁ m₂ with h₃ | h₃ | h₃
    · exact absurd heq ((C Θ₁ h₁).pos_ne h₃ (by omega))
    · rw [h₃]
    · exact absurd heq.symm ((C Θ₁ h₁).pos_ne h₃ (by omega))
  have hπ : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, m < (C Θ hΘ).k → π ((C Θ hΘ).pos m) = s Θ hΘ m := by
    intro Θ hΘ m hm
    have hn : ∃ (Θ' : Set X.S) (hΘ' : Θ' ∈ cuffs X.S) (m' : ℕ), m' < (C Θ' hΘ').k ∧
        (C Θ' hΘ').pos m' = (C Θ hΘ).pos m := ⟨Θ, hΘ, m, hm, rfl⟩
    simp only [π, dite_eq_left hn]
    have h₂ := hn.choose_spec.choose_spec.choose_spec
    exact huniq _ _ _ _ _ _ h₂.1 hm h₂.2
  have hπ' : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, π ((C Θ hΘ).pos m) = s Θ hΘ (m % (C Θ hΘ).k) := by
    intro Θ hΘ m
    rw [← (C Θ hΘ).pos_mod m]
    exact hπ Θ hΘ _ (Nat.mod_lt _ (C Θ hΘ).k_pos)
  refine ⟨⟨Γ, h', M, π, C, hb.three_connected, fun c hc hbc ↦ ?_, fun c hc hbc n₁ n₂ hn ↦ (hM c ⟨hc, hbc⟩ n₁ n₂ hn).2,
    ?_, ?_, fun c hc hbc ↦ ?_, fun Θ hΘ ↦ ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, hpair Θ hΘ, ?_⟩⟩,rfl,rfl⟩
  · change (Q.Δ (h.cell c)).IsFree
    rw [hΔ c hc]
    exact hb.free_internal c hc hbc
  · rw [hQ.G_eq]
    exact hb.roots_nil
  · rw [hQ.dom_eq, hb.dom_eq, hQ.G_eq]
  · have hmem : h.cell c ∈ P.dom := by
      rw [hb.dom_eq]
      exact hEe _ (hcell c hc)
    exact (hQ.μ_eq hmem).trans (hb.μ_internal c hc hbc)
  · rw [hπ']
    exact hs₁ Θ hΘ _
  · rw [hπ', hs₂, (C Θ hΘ).pos_mod]
  · rw [hπ']
    exact hs₃ Θ hΘ _
  · intro m hm i x y hx hy
    rw [hπ Θ hΘ m (by omega)] at hx
    rw [hπ Θ hΘ (m + 1) hm] at hy
    exact hs₄ Θ hΘ m i x y hx hy

#print axioms exact_side

end Marked

end Halls

end
end SCG.GMT
