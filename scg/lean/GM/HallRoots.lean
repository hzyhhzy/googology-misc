import GM.Steady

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

theorem paid_choice (y : Paid b0 Y (· ≤ ·)) (z : Paid b0 Z (· ≤ ·)) :
    Paid b0 (show Family P (DisjointUnionQuasiOrder Ω Φ) from Y.sum Z) (· ≤ ·) := by
  apply (y.sum z).rename (f := fun x => x) (fun _ _ h => h)
  rintro _ _ _ _ _ (u|u)
  · exact DisjointUnionLE.inl u
  exact DisjointUnionLE.inr u

namespace Steady

-- Adapted from GraphMinor/GM20/Section4a.lean (wellBehaved_addRootSet).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem addRoot {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁) (r : ℕ) :
    Steady b0 (addRootSet 𝓕₁ r) := by
  refine by_code h (wellBehaved_addRootSet h.static r) fun Ω₂ _ hΩ₂ ↦ ?_
  refine ⟨DisjointUnionQuasiOrder Ω₂ Ω₂, inferInstance, wqo_disjointUnion hΩ₂ hΩ₂, ?_⟩
  -- `R Q₂ Q₁`: `Q₁` is `Q₂` with the last root removed and the label of `f` moved to the copy.
  let R : Patchwork Ω₂ α β → Patchwork (DisjointUnionQuasiOrder Ω₂ Ω₂) α β → Prop := fun Q₂ Q₁ ↦
    ∃ v f, Q₂.G.roots = Q₁.G.roots ++ [v] ∧ SameBase Q₂ Q₁ ∧ f ∈ Q₁.dom ∧
      (Q₁.μ f)[r]? = some v ∧
      (∀ e, Q₁.φ e = if e = f then Sum.inr (Q₂.φ e) else Sum.inl (Q₂.φ e))
  refine ⟨R, ?_, ?_, ?_⟩
  · rintro Q₂ ⟨P₂, ⟨P₁, hP₁, hb, v, f, hr, hf, hμ⟩, hQ⟩
    have hb' : SameBase P₁ Q₂ := hb.trans hQ.sameBase
    refine ⟨P₁.relabel fun e ↦ if e = f then Sum.inr (Q₂.φ e) else Sum.inl (Q₂.φ e),
      ⟨P₁, hP₁, isCompletionOf_relabel _ _⟩, v, f, ?_,
      hb'.symm.trans (isCompletionOf_relabel _ _).sameBase, hf, hμ, fun e ↦ rfl⟩
    rw [hQ.G_eq, hr]
    rfl
  · rintro Q₂ - Q₂' - S S' ⟨v, f, hr, hb, hf, hμ, hφ⟩ ⟨v', f', hr', hb', hf', hμ', hφ'⟩
      ⟨ηv, ηe, hη⟩
    have hfE : f ∈ S.G.edgeSet := S.dom_subset hf
    -- `η(f) = f'`, since `f'` is the only edge with a label in the copy.
    have hηf : ηe f = f' := by
      have hle := hη.1.φ_le f hfE
      rw [hφ f, hφ' (ηe f)] at hle
      by_contra hne
      simp only [ite_true, hne, ite_false] at hle
      exact nomatch hle
    -- The other labels stay in `Ω₂`.
    have hle : ∀ e ∈ S.G.edgeSet, Q₂.φ e ≤ Q₂'.φ (ηe e) := by
      intro e he
      have hl := hη.1.φ_le e he
      rw [hφ e, hφ' (ηe e)] at hl
      by_cases hef : e = f
      · subst hef
        rw [hηf] at hl ⊢
        simp only [ite_true] at hl
        cases hl with
        | inr h => exact h
      · have hne : ηe e ≠ f' := fun heq ↦ hef (hη.1.edge_injOn he hfE (heq.trans hηf.symm))
        simp only [hef, hne, ite_false] at hl
        cases hl with
        | inl h => exact h
    have hlen : S.G.roots.length = S'.G.roots.length := hη.1.roots_length
    refine ⟨ηv, ηe, realizable_transfer hη hb.symm hb'.symm (fun e he ↦ hle e (hb.edgeSet_eq ▸ he)) ?_ ?_⟩
    · simp [hr, hr', hlen]
    · intro i hi hi'
      simp only [hr, hr'] at hi hi' ⊢
      by_cases his : i < S.G.roots.length
      · have his' : i < S'.G.roots.length := hlen ▸ his
        rw [List.getElem_append_left his, List.getElem_append_left his']
        exact hη.1.roots_mem i his his'
      · have hieq : i = S.G.roots.length := by
          simp at hi
          omega
        have hi'' : ¬ i < S'.G.roots.length := hlen ▸ his
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        -- `v'` is the `r`th term of `μ'(f') = μ'(η(f))`, so it lies in `η(v)`.
        obtain ⟨hr₁, hr₂⟩ := List.getElem?_eq_some_iff.mp hμ
        obtain ⟨hr₁', hr₂'⟩ := List.getElem?_eq_some_iff.mp hμ'
        have hm := hη.1.μ_mem f hf r hr₁ (by rw [hηf]; exact hr₁')
        simp only [hηf, hr₂, hr₂'] at hm
        exact hm
  intro j P Y y
  refine ⟨_,paid_choice y y,?_⟩
  rintro s Q S ⟨v,f,_,b,_,_,g⟩ u e a
  have m := u e (b.edgeSet_eq ▸ a)
  rw [g]
  by_cases t : e = f
  · rw [ite_eq_left t]; exact m
  rw [ite_eq_right t]; exact m

-- Adapted from GraphMinor/GM20/Section4a.lean (theorem_4_3_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem extend {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁) :
    Steady b0 {P₂ | ∃ P₁ ∈ 𝓕₁, SameBase P₁ P₂ ∧ ∃ v e, P₂.G.roots = P₁.G.roots ++ [v] ∧
      e ∈ P₁.dom ∧ P₁.G.Inc e v} := by
  obtain ⟨N, hN⟩ := theorem_4_1_proof h.static
  refine (Steady.iUnion_lt (𝓕 := addRootSet 𝓕₁) N
    fun r _ ↦ addRoot h r).mono ?_
  rintro P₂ ⟨P₁, hP₁, hb, v, e, hr, he, hinc⟩
  have hmem : v ∈ P₁.μ e := by
    have : v ∈ {v | v ∈ P₁.μ e} := (P₁.μ_set e he).symm ▸ hinc
    exact this
  obtain ⟨r, hr₁, hr₂⟩ := List.getElem_of_mem hmem
  simp only [mem_iUnion, exists_prop]
  exact ⟨r, (hr₁.trans_le (hN P₁ hP₁ e he)), P₁, hP₁, hb, v, e, hr, he,
    List.getElem?_eq_some_iff.mpr ⟨hr₁, hr₂⟩⟩

-- Adapted from GraphMinor/GM20/Section4a.lean (theorem_4_4_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem clear {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁) :
    Steady b0 {P₂ | P₂.G.roots = [] ∧ ∃ P₁ ∈ 𝓕₁, SameBase P₁ P₂} := by
  refine by_code h (theorem_4_4_proof h.static) fun Ω₂ _ hΩ₂ ↦ ⟨Ω₂, inferInstance, hΩ₂, ?_⟩
  let R : Patchwork Ω₂ α β → Patchwork Ω₂ α β → Prop := fun Q S ↦
    Q.G.roots = [] ∧ SameBase Q S ∧ ∀ e, S.φ e = Q.φ e
  refine ⟨R, ?_, ?_, ?_⟩
  · rintro Q ⟨P₂, ⟨hr, P₁, hP₁, hb⟩, hQ⟩
    refine ⟨P₁.relabel Q.φ, ⟨P₁, hP₁, isCompletionOf_relabel _ _⟩, ?_, ?_, fun _ ↦ rfl⟩
    · rw [hQ.G_eq, hr]
    · exact (hb.trans hQ.sameBase).symm.trans (isCompletionOf_relabel _ _).sameBase
  · rintro Q - Q' - S S' ⟨hr, hb, hφ⟩ ⟨hr', hb', hφ'⟩ ⟨ηv, ηe, hη⟩
    refine ⟨ηv, ηe, realizable_transfer hη hb.symm hb'.symm (fun e he ↦ ?_) (by simp [hr, hr']) ?_⟩
    · have := hη.1.φ_le e (hb.edgeSet_eq ▸ he)
      rwa [hφ, hφ'] at this
    · intro i hi
      simp [hr] at hi
  intro j P Y y
  refine ⟨Y,y,?_⟩
  rintro s Q S ⟨_,b,g⟩ u e a
  rw [g]
  exact u e (b.edgeSet_eq ▸ a)

-- Adapted from GraphMinor/GM20/Section4a.lean (theorem_4_5_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem roots {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) (k : ℕ) :
    Steady b0 {P₂ | P₂.G.roots.length ≤ k ∧ ∃ P₁ ∈ 𝓕₁, SameBase P₁ P₂} := by
  -- By induction on `k'`, using (4.4) for `k' = 0` and (4.3) for the step.
  have hk : ∀ k', Steady b0 (rootedSet 𝓕₁ k') := by
    intro k'
    induction k' with
    | zero =>
      refine (clear h).mono ?_
      rintro P₂ ⟨hl, P₁, hP₁, hb⟩
      exact ⟨List.length_eq_zero_iff.mp hl, P₁, hP₁, hb⟩
    | succ k' ih =>
      refine (extend ih).mono ?_
      rintro P₂ ⟨hl, P₁, hP₁, hb⟩
      -- Remove the last root.
      obtain ⟨r, v, hr⟩ : ∃ r v, P₂.G.roots = r ++ [v] := by
        rcases List.eq_nil_or_concat P₂.G.roots with h0 | ⟨r, v, hr⟩
        · simp [h0] at hl
        · exact ⟨r, v, by simpa using hr⟩
      have hnd : r.Nodup := by
        have := P₂.G.roots_nodup
        rw [hr] at this
        exact (List.nodup_append.mp this).1
      have hs : ∀ w ∈ r, w ∈ P₂.G.vertexSet := fun w hw ↦ P₂.G.roots_subset w (by simp [hr, hw])
      have hbp : SameBase P₂ (P₂.reroot r hnd hs) := ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      have hvmem : v ∈ P₁.G.vertexSet := by
        have := P₂.G.roots_subset v (by simp [hr])
        rwa [hb.vertexSet_eq] at this
      obtain ⟨e, he, hinc⟩ := ha P₁ hP₁ v hvmem
      refine ⟨P₂.reroot r hnd hs, ⟨?_, P₁, hP₁, hb.trans hbp⟩, hbp.symm, v, e, hr, ?_, ?_⟩
      · change r.length = k'
        have := congrArg List.length hr
        simp at this
        omega
      · exact (hb.trans hbp).dom_eq ▸ he
      · have hI := (hb.trans hbp).inc_eq
        change (P₂.reroot r hnd hs).G.Inc e v
        rw [hI]
        exact hinc
  refine (Steady.iUnion_lt (𝓕 := rootedSet 𝓕₁) (k + 1) fun i _ ↦ hk i).mono ?_
  rintro P₂ ⟨hl, hex⟩
  simp only [mem_iUnion, exists_prop]
  exact ⟨_, Nat.lt_succ_of_le hl, rfl, hex⟩

#print axioms roots
end Steady

end Halls

end
end SCG.GMT
