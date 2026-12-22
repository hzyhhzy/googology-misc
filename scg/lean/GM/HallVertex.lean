import GM.HallRoots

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

def codeSupply (Y : Family P Ω) (K : ℕ) : Family P (StepLabel Ω K) :=
  Y.sum ((allOf P (GM20.Discrete (EdgeCode K))).pair Y)

theorem code_paid (y : Paid b0 Y (· ≤ ·)) (K : ℕ) :
    Paid b0 (codeSupply Y K) (· ≤ ·) := by
  have : Finite (GM20.Discrete (EdgeCode K)) := (inferInstance : Finite (EdgeCode K))
  exact paid_choice y (Φ := GM20.Discrete (EdgeCode K) × Ω)
    (Z := (allOf P (GM20.Discrete (EdgeCode K))).pair Y)
    ((Paid.finite y.vis _ Eq (fun _ => rfl)).product y)

omit [Preorder Φ] [Preorder Ω] in
theorem code_used {M : Patchwork Φ α β} {e : β}
    (v : α) (A : Set β) (u : uses Y s H) (m : e ∈ H.G.edgeSet) :
    (codeSupply Y K).on s (stepLabel H M v A K e) := by
  unfold stepLabel
  by_cases h : e ∈ A
  · erw [ite_eq_left h]; exact ⟨trivial,u e m⟩
  erw [ite_eq_right h]
  exact u e m

namespace Steady

-- Adapted from GraphMinor/GM20/Section4c.lean (theorem_4_7_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem vertex {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (h₂ : ∀ P₂ ∈ 𝓕₂, ∃ P₁ ∈ 𝓕₁, ∃ f v, IsOneVertexExtension P₁ P₂ f v) : Steady b0 𝓕₂ := by
  classical
  obtain ⟨N, hN⟩ := theorem_4_1_proof h.static
  refine by_code h (theorem_4_7_proof h.static h₂) fun Ω₂ _ hΩ₂ ↦
    ⟨StepLabel Ω₂ (N + 1), inferInstance, wqo_stepLabel hΩ₂ _, fun Q S ↦ ∃ f v,
      VertexStep Q S v {f} (N + 1) ∧ Q.G.roots = S.G.roots ∧
        ∀ e, S.φ e = stepLabel Q S v {f} (N + 1) e, ?_, ?_, ?_⟩
  · rintro Q ⟨P₂, hP₂, hQ⟩
    obtain ⟨P₁, hP₁, f, v, hx⟩ := h₂ P₂ hP₂
    have hb : SameBase P₂ Q := hQ.sameBase
    have hends : ∀ e, Q.G.ends e = P₂.G.ends e := fun e ↦ by simp only [Hypergraph.ends, hb.inc_eq]
    refine ⟨P₁.relabel (stepLabel Q P₁ v {f} (N + 1)), ⟨P₁, hP₁, isCompletionOf_relabel _ _⟩, f, v,
      ?_, ?_, fun _ ↦ rfl⟩
    · refine
      { v_notMem := hx.v_notMem
        vertexSet_eq := hb.vertexSet_eq.trans hx.vertexSet_eq
        edgeSet_eq := hb.edgeSet_eq.trans hx.edgeSet_eq
        dom_eq := hb.dom_eq.trans hx.dom_eq
        A_subset := singleton_subset_iff.mpr hx.f_mem
        ends_ne := fun e he hef ↦ (hends e).trans (hx.ends_ne e he hef)
        μ_ne := fun e he hef ↦ (hb.μ_eq (hx.dom_eq ▸ he)).trans (hx.μ_ne e he hef)
        Δ_ne := fun e he hef ↦ (hb.Δ_eq (hx.edgeSet_eq ▸ he)).trans (hx.Δ_ne e he hef)
        μ_subset := ?_
        length_le := ?_ }
      · rintro e rfl x hxm
        have hfd : e ∈ Q.dom := by rw [hb.dom_eq, hx.dom_eq]; exact hx.f_mem
        have h₁ : x ∈ {x | x ∈ Q.μ e} := hxm
        rw [Q.μ_set e hfd, hends, hx.ends_f, ← P₁.μ_set e hx.f_mem] at h₁
        rcases h₁ with h₁ | rfl
        · exact List.mem_append_left _ h₁
        · simp
      · rintro e rfl
        have := hN P₁ hP₁ e hx.f_mem
        simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ this
    · rw [hQ.G_eq, hx.roots_eq]
      rfl
  · rintro Q - Q' - S S' ⟨f, v, hS, hr, hφ⟩ ⟨f', v', hS', hr', hφ'⟩ ⟨ηv, ηe, hη⟩
    have hl : ∀ e ∈ S.G.edgeSet, _ := fun e he ↦ by
      have := hη.1.φ_le e he
      rw [hφ, hφ'] at this
      exact stepLabel_le this
    have hf : f ∈ S.G.edgeSet := S.dom_subset (hS.A_subset rfl)
    have hηf : ηe f = f' := (hl f hf).1.mp rfl
    refine simulated_of_vertexStep hS hS' hη (fun e he ↦ (hl e he).1) ?_ (fun e he ↦ (hl e he).2.1)
      ?_ ?_ ?_
    · rintro e rfl
      exact (hl e hf).2.2 rfl
    · rw [hr, hr']
      exact hη.1.roots_length
    · intro i hi hi'
      simp only [hr, hr'] at hi hi' ⊢
      rw [addVertex_of_ne fun h ↦ hS.v_notMem (by
        rw [← h]
        exact S.G.roots_subset _ (List.getElem_mem hi))]
      exact hη.1.roots_mem i hi hi'
    · rintro e ⟨he, hne⟩ δ hδ
      have hef : e ∉ ({f'} : Set β) := fun h ↦ hne ⟨f, hf, hηf.trans h.symm⟩
      rw [hS'.ends_ne e he hef, hS'.Δ_ne e he hef]
      have : ({v'} : Set α) ∩ S'.G.ends e = ∅ := by
        rw [Set.singleton_inter_eq_empty]
        exact fun h ↦ hS'.v_notMem (S'.G.vertex_mem_of_inc h)
      rw [this, sup_emptySubgraph_empty]
      exact hδ
  intro j P Y y
  refine ⟨_,code_paid y _,?_⟩
  rintro s Q S ⟨f,v,b,_,g⟩ u e a
  rw [g]
  exact code_used _ _ u (b.edgeSet_eq ▸ a)

-- Adapted from GraphMinor/GM20/Section4c.lean (theorem_4_8_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem vertices {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁) (k : ℕ) :
    Steady b0 {P₂ | ∃ s : ℕ → UnlabeledPatchwork α β, ∃ k' ≤ k, s 0 ∈ 𝓕₁ ∧ s k' = P₂ ∧
      ∀ i < k', ∃ f v, IsOneVertexExtension (s i) (s (i + 1)) f v} := by
  have hn : ∀ n, Steady b0 (extensions 𝓕₁ n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact vertex ih fun _ hP ↦ hP
  refine (Steady.iUnion_lt (𝓕 := extensions 𝓕₁) (k + 1) fun i _ ↦ hn i).mono ?_
  rintro P₂ ⟨s, k', hk', h0, rfl, hs⟩
  have hmem : ∀ i ≤ k', s i ∈ extensions 𝓕₁ i := by
    intro i
    induction i with
    | zero => exact fun _ ↦ h0
    | succ i ih => exact fun hi ↦ ⟨s i, ih (by omega), hs i (by omega)⟩
  simp only [mem_iUnion, exists_prop]
  exact ⟨k', by omega, hmem k' le_rfl⟩

-- Adapted from GraphMinor/GM20/Section4d.lean (wellBehaved_oneSlash).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem oneSlashBound {𝓕 : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕) (p K : ℕ)
    (hK : ∀ P ∈ 𝓕, P.G.roots.length + 1 ≤ K) : Steady b0 (oneSlash 𝓕 p K) := by
  classical
  obtain ⟨N, hN⟩ := theorem_4_1_proof h.static
  refine by_code h (wellBehaved_oneSlash h.static p K hK) fun Ω₂ _ hΩ₂ ↦
    ⟨StepLabel Ω₂ (N + 1), inferInstance, wqo_stepLabel hΩ₂ _, fun Q S ↦ Q.dom = Q.G.edgeSet ∧
      ∃ v ∈ Q.G.vertexSet, (Q.G.roots[p]? = some v ∨ (p = K ∧ v ∉ Q.G.roots)) ∧
        Q.G.roots.length ≤ K ∧ (∀ e ∈ Q.dom, (marchSlash (Q.μ e) {v}).length + 1 ≤ N + 1) ∧
        S = (Q.slash {v}).relabel
          (stepLabel Q (Q.slash {v}) v {e | Q.G.Inc e v} (N + 1)), ?_, ?_, ?_⟩
  · rintro Q ⟨P₂, ⟨hdom, v, hv, ⟨P₁, hP₁, hc⟩, hpos⟩, hQ⟩
    have hc' : IsCompletionOf P₁ (Q.slash {v}) := hc.trans (hQ.slash _)
    have hr : Q.G.roots = P₂.G.roots := congrArg (·.roots) hQ.G_eq
    have hE : Q.G.edgeSet = P₂.G.edgeSet := hQ.sameBase.edgeSet_eq
    have hV : Q.G.vertexSet = P₂.G.vertexSet := hQ.sameBase.vertexSet_eq
    refine ⟨_, ⟨P₁, hP₁, hc'.trans (isCompletionOf_relabel _ _)⟩, hQ.dom_eq.trans (hdom.trans hE.symm),
      v, hV ▸ hv, hr ▸ hpos, ?_, ?_, rfl⟩
    · have h₁ := length_le_of_marchSlash Q.G.roots_nodup v
      have h₂ : (Q.slash {v}).G.roots = P₁.G.roots := congrArg (·.roots) hc'.G_eq
      have h₃ := hK P₁ hP₁
      rw [← h₂] at h₃
      exact h₁.trans h₃
    · intro e he
      have hd : e ∈ P₁.dom := by
        have : (Q.slash {v}).dom = P₁.dom := hc'.dom_eq
        rw [← this]
        exact he
      have h₂ : (Q.slash {v}).μ e = P₁.μ e := hc'.μ_eq hd
      have h₃ := hN P₁ hP₁ e hd
      rw [← h₂] at h₃
      exact Nat.succ_le_succ h₃
  · rintro Q - Q' - S S' ⟨hdom, v, hv, hpos, hlen, hb, rfl⟩ ⟨hdom', v', hv', hpos', hlen', hb', rfl⟩
      ⟨ηv, ηe, hη⟩
    have hl : ∀ e ∈ Q.G.edgeSet, _ := fun e he ↦ stepLabel_le (hη.1.φ_le e he)
    obtain ⟨hL, hm⟩ := roots_transfer Q.G.roots_nodup Q'.G.roots_nodup hlen hlen' hpos hpos'
      hη.1.roots_length hη.1.roots_mem
    refine simulated_of_vertexStep (vertexStep_slash Q _ hv hdom hb)
      (vertexStep_slash Q' _ hv' hdom' hb') hη (fun e he ↦ (hl e he).1) ?_
      (fun e he ↦ (hl e he).2.1) hL hm ?_
    · intro e he
      exact (hl e (Q.G.edge_mem_of_inc he)).2.2 he
    · rintro e ⟨he, -⟩ δ ⟨-, -, hδ⟩
      rw [Q'.Δ_verts e he] at hδ
      exact hδ
  intro j P Y y
  refine ⟨_,code_paid y _,?_⟩
  rintro s Q _ ⟨_,v,_,_,_,_,rfl⟩ u e a
  exact code_used v {e | Q.G.Inc e v} u (M := Q.slash {v}) a

-- Adapted from GraphMinor/GM20/Section4d.lean (theorem_4_9_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem slash {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁) (θ : ℕ) :
    Steady b0 {P₂ | P₂.dom = P₂.G.edgeSet ∧ ∃ W : Set α, W.Finite ∧ W.ncard ≤ θ ∧
      W ⊆ P₂.G.vertexSet ∧ P₂.slash W ∈ GM20.completions Unit 𝓕₁} := by
  have hn : ∀ n, Steady b0 (slashSet 𝓕₁ n) := by
    intro n
    induction n with
    | zero =>
      refine h.completions.mono ?_
      rintro P₂ ⟨-, W, hW, hc, -, P₁, hP₁, hc'⟩
      have hW0 : W = ∅ := (Set.ncard_eq_zero hW).mp hc
      subst hW0
      exact ⟨P₁, hP₁, hc'.trans (slash_empty P₂)⟩
    | succ n ih =>
      -- `K` bounds the number of roots, and we split according to the position of `v`.
      obtain ⟨K₀, hK₀⟩ := ih.static.completions.exists_roots_le
      refine (Steady.iUnion_lt (𝓕 := fun p ↦ oneSlash (slashSet 𝓕₁ n) p (K₀ + 1)) (K₀ + 2)
        fun p _ ↦ oneSlashBound ih p _ fun P hP ↦ ?_).mono ?_
      · exact Nat.succ_le_succ (hK₀ P ⟨P, hP, IsCompletionOf.refl P⟩)
      · rintro P₂ ⟨hdom, W, hW, hc, hsub, P₁, hP₁, hc'⟩
        obtain ⟨v, hvW⟩ : W.Nonempty := by
          rw [← Set.ncard_pos hW, hc]
          omega
        have hmem : P₂.slash {v} ∈ slashSet 𝓕₁ n := by
          refine ⟨hdom, W \ {v}, hW.subset sdiff_subset, ?_, ?_, P₁, hP₁, ?_⟩
          · rw [Set.ncard_sdiff (singleton_subset_iff.mpr hvW) (Set.finite_singleton v), hc, Set.ncard_singleton]
            rfl
          · exact fun x hx ↦ ⟨hsub hx.1, hx.2⟩
          · have e : ({v} : Set α) ∪ W \ {v} = W := by
              rw [Set.union_sdiff_self, Set.union_eq_self_of_subset_left
                (singleton_subset_iff.mpr hvW)]
            have := (slash_slash P₂ {v} (W \ {v})).symm
            rw [e] at this
            exact hc'.trans this
        have hslash : P₂.slash {v} ∈ GM20.completions Unit (slashSet 𝓕₁ n) :=
          ⟨_, hmem, IsCompletionOf.refl _⟩
        have hlen : P₂.G.roots.length ≤ K₀ + 1 := by
          have h₁ := length_le_of_marchSlash P₂.G.roots_nodup v
          have h₂ := hK₀ _ hslash
          exact h₁.trans (Nat.succ_le_succ h₂)
        have hv : v ∈ P₂.G.vertexSet := hsub hvW
        simp only [mem_iUnion, exists_prop]
        by_cases hroot : v ∈ P₂.G.roots
        · obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem hroot
          exact ⟨p, by omega, hdom, v, hv, hslash,
            Or.inl (List.getElem?_eq_some_iff.mpr ⟨hp, hpv⟩)⟩
        · exact ⟨K₀ + 1, by omega, hdom, v, hv, hslash, Or.inr ⟨rfl, hroot⟩⟩
  refine (Steady.iUnion_lt (𝓕 := slashSet 𝓕₁) (θ + 1) fun i _ ↦ hn i).mono ?_
  rintro P₂ ⟨hdom, W, hW, hc, hsub, hmem⟩
  simp only [mem_iUnion, exists_prop]
  exact ⟨W.ncard, Nat.lt_succ_of_le hc, hdom, W, hW, rfl, hsub, hmem⟩

#print axioms vertices
#print axioms slash
end Steady

end Halls

end
end SCG.GMT
