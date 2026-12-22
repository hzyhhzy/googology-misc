import HardyGM.Cuffs

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]
-- Adapted from GraphMinor/GM19/FeatureLines.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Keep the size 2*(cuffs S).ncard for the initial cuff graph.
theorem counted_graph (hS : IsSurface S) :
    ∀ {N : Set S} {𝓔 : Set (Set S)}, N.Finite → 𝓔.Finite →
      (∀ L ∈ 𝓔, ∃ u v, u ≠ v ∧ IsLineWithEnds L u v ∧ L ∩ N = {u, v}) →
      (∀ L ∈ 𝓔, ∀ L' ∈ 𝓔, L ≠ L' → L ∩ L' ⊆ N) → (∀ L ∈ 𝓔, L ∩ bd S ⊆ N) → N ⊆ bd S ∪ ⋃₀ 𝓔 →
      ∃ (V : Set S) (E : Set (Set S)), N ⊆ V ∧ IsGraph V E ∧ V ⊆ ⋃₀ E ∧ ⋃₀ E = bd S ∪ ⋃₀ 𝓔 ∧ 𝓔 ⊆ E ∧
        E.ncard ≤ 2*(cuffs S).ncard + N.ncard + 𝓔.ncard ∧ (∀ e ∈ E, e ∉ 𝓔 → e ⊆ bd S) ∧ ∀ x ∈ bd S, ∃ e ∈ E, e ∉ 𝓔 ∧ x ∈ e := by
  classical
  obtain ⟨V₁, E₁, hg, hV, hgr, hsmall⟩ := cuff_graph hS
  intro N 𝓔 hN h𝓔 hline hdisj hbd hNs
  have hgr1 : gr V₁ E₁ = bd S := by
    rw [← hgr]
    exact union_eq_right.mpr hV
  have hpts : ∀ M : Set S, M.Finite → ∃ E', IsGraph (M ∪ V₁) E' ∧ gr (M ∪ V₁) E' = M ∪ bd S ∧ bd S ⊆ ⋃₀ E' ∧
      E'.ncard ≤ E₁.ncard + M.ncard ∧ ∀ f ∈ E', f ⊆ bd S := by
    intro M hM
    induction M, hM using Set.Finite.induction_on with
    | empty =>
      refine ⟨E₁, by simpa using hg, by simpa using hgr1, hgr.ge, by simp, fun f hf ↦ ?_⟩
      rw [← hgr]
      exact subset_sUnion_of_mem hf
    | @insert x M hx hfin ih =>
      obtain ⟨E', h1, h2, h3, h3', h3''⟩ := ih
      obtain ⟨E'', h4, h5, h6, h7, h8⟩ := exists_add_point_counted h1 x
      refine ⟨E'', by rwa [insert_union], ?_, h3.trans h6, ?_, fun f hf ↦ ?_⟩
      · rw [insert_union, h5, h2, insert_union]
      · rw [ncard_insert_of_notMem hx hfin]
        omega
      · obtain ⟨e, he, hfe⟩ := h8 f hf
        exact hfe.trans (h3'' e he)
  obtain ⟨E₂, hg2, hgr2, hbdE, hcard2, hE₂bd⟩ := hpts N hN
  have hE₂ : ⋃₀ E₂ ⊆ N ∪ bd S := hgr2 ▸ subset_union_right
  have harcs : ∀ 𝓔' : Set (Set S), 𝓔'.Finite → 𝓔' ⊆ 𝓔 →
      IsGraph (N ∪ V₁) (𝓔' ∪ E₂) ∧ gr (N ∪ V₁) (𝓔' ∪ E₂) = (N ∪ bd S) ∪ ⋃₀ 𝓔' := by
    intro 𝓔' h𝓔'
    induction 𝓔', h𝓔' using Set.Finite.induction_on with
    | empty =>
      intro _
      simpa [hgr2] using hg2
    | @insert L 𝓔' hL hfin ih =>
      intro hsub
      obtain ⟨h1, h2⟩ := ih ((subset_insert _ _).trans hsub)
      have hLm : L ∈ 𝓔 := hsub (mem_insert _ _)
      obtain ⟨u, v, huv, hl, hi⟩ := hline L hLm
      have hu : u ∈ L ∩ N := hi ▸ mem_insert _ _
      have hv : v ∈ L ∩ N := hi ▸ mem_insert_of_mem _ rfl
      have hcap : L ∩ gr (N ∪ V₁) (𝓔' ∪ E₂) = {u, v} := by
        rw [h2]
        apply subset_antisymm
        · rintro x ⟨hxL, (hx | hx) | ⟨L', hL', hx⟩⟩
          · exact hi ▸ ⟨hxL, hx⟩
          · exact hi ▸ ⟨hxL, hbd L hLm ⟨hxL, hx⟩⟩
          · exact hi ▸ ⟨hxL, hdisj L hLm L' (hsub (.inr hL')) (fun he => hL (he ▸ hL')) ⟨hxL, hx⟩⟩
        · rintro x (rfl | rfl)
          · exact ⟨hu.1, .inl (.inl hu.2)⟩
          · exact ⟨hv.1, .inl (.inl hv.2)⟩
      obtain ⟨h3, h4⟩ := h1.add_arc huv hl (.inl hu.2) (.inl hv.2) hcap
      rw [insert_union]
      refine ⟨h3, ?_⟩
      rw [h4, h2, sUnion_insert, union_comm L, union_assoc]
  obtain ⟨hg3, hgr3⟩ := harcs 𝓔 h𝓔 subset_rfl
  have hU : ⋃₀ (𝓔 ∪ E₂) = bd S ∪ ⋃₀ 𝓔 := by
    rw [sUnion_union]
    apply subset_antisymm
    · refine union_subset subset_union_right fun x hx ↦ ?_
      rcases hE₂ hx with h | h
      · exact hNs h
      · exact .inl h
    · exact union_subset (hbdE.trans subset_union_right) subset_union_left
  refine ⟨N ∪ V₁, 𝓔 ∪ E₂, subset_union_left, hg3, ?_, hU, subset_union_left, ?_, ?_, ?_⟩
  · rw [hU]
    refine union_subset hNs ?_
    exact (hgr ▸ hV).trans subset_union_left
  · have := ncard_union_le 𝓔 E₂
    omega
  · rintro e (he | he) hne
    · exact absurd he hne
    · exact hE₂bd e he
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hbdE hx
    refine ⟨e, .inr he, fun hin ↦ ?_, hxe⟩
    obtain ⟨u, v, huv, hl, hi⟩ := hline e hin
    obtain ⟨a, ha, rfl, rfl, rfl⟩ := hl.exists_arc
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hm : a ⟨1 / 2, h12⟩ ∈ range a ∩ N := ⟨⟨_, rfl⟩, hbd _ hin ⟨⟨_, rfl⟩, hE₂bd _ he ⟨_, rfl⟩⟩⟩
    rw [hi] at hm
    rcases hm with h1 | h1
    · have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val (ha.2 h1)
      norm_num at this
    · have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val (ha.2 h1)
      norm_num at this

theorem counted_feature (hS : IsSurface S) [ConnectedSpace S] (Φ : Frame S) :
    ∀ K : GM19.Drawing S, IsFeature Φ K → ∃ (m : ℕ) (b : Fin m → 𝕀 → S) (inner : Fin m → Prop),
      m ≤ 2*(cuffs S).ncard + Φ.V.ncard + K.V.ncard + 3 * K.E.ncard ∧ FeatureLines Φ K b inner := by
  classical
  let B := 2*(cuffs S).ncard
  intro K hK
  have : Nonempty S := inferInstance
  have hEf : K.E.Finite := K.finite_edges
  have hVf : K.V.Finite := K.finite_V
  have hch := fun e (he : e ∈ K.E) ↦ exists_edge_lines K he
  choose! L₁ L₂ m hun hg1 hg2 hne12 hm using hch
  let 𝓔 : Set (Set S) := L₁ '' K.E ∪ L₂ '' K.E
  let N : Set S := Φ.V ∪ K.V ∪ m '' K.E
  have hNf : N.Finite := (Φ.finite_V.union hVf).union (hEf.image _)
  have h𝓔f : 𝓔.Finite := (hEf.image _).union (hEf.image _)
  have hdec : ∀ L ∈ 𝓔, ∃ e ∈ K.E, (L = L₁ e ∨ L = L₂ e) := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨e, he, .inl rfl⟩
    · exact ⟨e, he, .inr rfl⟩
  have hgood : ∀ L ∈ 𝓔, ∃ e ∈ K.E, GoodEdgeLine K e L (m e) ∧ L ⊆ closure e := by
    intro L hL
    obtain ⟨e, he, rfl | rfl⟩ := hdec L hL
    · exact ⟨e, he, hg1 e he, (hun e he) ▸ subset_union_left⟩
    · exact ⟨e, he, hg2 e he, (hun e he) ▸ subset_union_right⟩
  have hoffV : ∀ e ∈ K.E, ∀ x ∈ e, x ∉ K.V := fun e he x hx ↦ (he.2.1 hx).2
  have hoffb : ∀ e ∈ K.E, ∀ x ∈ e, x ∉ bd S := fun e he x hx ↦ Set.disjoint_left.mp (hK.no_border_edges e he) hx
  have hoffm : ∀ e ∈ K.E, ∀ x ∈ e, ∀ e' ∈ K.E, e' ≠ e → x ≠ m e' := by
    rintro e he x hx e' he' hne rfl
    rcases hm e' he' with h | h
    · exact hoffV e he _ hx h
    · exact hne (K.edge_eq_of_mem he' he h hx)
  have hmN : ∀ e ∈ K.E, m e ∈ N := fun e he ↦ .inr ⟨e, he, rfl⟩
  have hline : ∀ L ∈ 𝓔, ∃ u v, u ≠ v ∧ IsLineWithEnds L u v ∧ L ∩ N = {u, v} := by
    intro L hL
    obtain ⟨e, he, ⟨u, v, huv, hl, hu, hv, hop, hmm⟩, -⟩ := hgood L hL
    have huN : u ∈ N := by
      rcases hu with h | h
      · exact .inl (.inr h)
      · exact h ▸ hmN e he
    have hvN : v ∈ N := by
      rcases hv with h | h
      · exact .inl (.inr h)
      · exact h ▸ hmN e he
    refine ⟨u, v, huv, hl, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxL, hxN⟩
      by_contra hxn
      have hxe := hop ⟨hxL, hxn⟩
      rcases hxN with (h | h) | ⟨e', he', rfl⟩
      · exact hoffb e he x hxe (Φ.V_subset h)
      · exact hoffV e he x hxe h
      · by_cases hee : e' = e
        · subst hee
          exact hxn (hmm hxL)
        · exact hoffm e he _ hxe e' he' hee rfl
    · rintro x (rfl | rfl)
      · exact ⟨hl.left_mem, huN⟩
      · exact ⟨hl.right_mem, hvN⟩
  have hdisj : ∀ L ∈ 𝓔, ∀ L' ∈ 𝓔, L ≠ L' → L ∩ L' ⊆ N := by
    intro L hL L' hL' hne x hx
    obtain ⟨e, he, h1⟩ := hdec L hL
    obtain ⟨e', he', h2⟩ := hdec L' hL'
    have hLc : ∀ {A e}, e ∈ K.E → (A = L₁ e ∨ A = L₂ e) → A ⊆ closure e := by
      rintro A e he (rfl | rfl)
      · exact (hun e he) ▸ subset_union_left
      · exact (hun e he) ▸ subset_union_right
    by_cases hxV : x ∈ K.V
    · exact .inl (.inr hxV)
    have hxe : x ∈ e := by
      rw [← K.closure_diff_V he]
      exact ⟨hLc he h1 hx.1, hxV⟩
    have hxe' : x ∈ e' := by
      rw [← K.closure_diff_V he']
      exact ⟨hLc he' h2 hx.2, hxV⟩
    obtain rfl := K.edge_eq_of_mem he he' hxe hxe'
    have hin : x ∈ K.V ∪ {m e} → x ∈ N := by
      rintro (h5 | h5)
      · exact .inl (.inr h5)
      · exact h5 ▸ hmN e he
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact hin (hne12 e he hne hx)
    · exact hin (hne12 e he hne.symm ⟨hx.2, hx.1⟩)
    · exact absurd rfl hne
  have hbdN : ∀ L ∈ 𝓔, L ∩ bd S ⊆ N := by
    rintro L hL x ⟨hxL, hxb⟩
    obtain ⟨u, v, -, -, hi⟩ := hline L hL
    obtain ⟨e, he, ⟨u', v', -, hl, hu, hv, hop, -⟩, -⟩ := hgood L hL
    by_cases hx : x ∈ ({u', v'} : Set S)
    · rcases hx with rfl | rfl
      · rcases hu with h | h
        · exact .inl (.inr h)
        · exact h ▸ hmN e he
      · rcases hv with h | h
        · exact .inl (.inr h)
        · exact h ▸ hmN e he
    · exact absurd hxb (hoffb e he x (hop ⟨hxL, hx⟩))
  have hcl : ∀ e ∈ K.E, closure e ⊆ ⋃₀ 𝓔 := fun e he x hx ↦ by
    rw [← hun e he] at hx
    rcases hx with hx | hx
    · exact ⟨_, .inl ⟨e, he, rfl⟩, hx⟩
    · exact ⟨_, .inr ⟨e, he, rfl⟩, hx⟩
  have hKV : ∀ v ∈ K.V, ∃ e ∈ K.E, v ∈ closure e := fun v hv ↦ by
    obtain ⟨e, he, h⟩ := hK.no_isolated_vertices v hv
    exact ⟨e, he, h.1⟩
  have hNs : N ⊆ bd S ∪ ⋃₀ 𝓔 := by
    rintro x ((h | h) | ⟨e, he, rfl⟩)
    · exact .inl (Φ.V_subset h)
    · obtain ⟨e, he, hc⟩ := hKV x h
      exact .inr (hcl e he hc)
    · rcases hm e he with h | h
      · obtain ⟨e', he', hc⟩ := hKV _ h
        exact .inr (hcl e' he' hc)
      · exact .inr (hcl e he (subset_closure h))
  obtain ⟨V, E, hNV, hg, hV, hUU, h𝓔E, hcard, hnon, hcov⟩ := counted_graph hS hNf h𝓔f hline hdisj hbdN hNs
  have hbE : bd S ⊆ ⋃₀ E := hUU ▸ subset_union_left
  obtain ⟨V', E', 𝓕, hd, hVV, hEE⟩ := exists_dissection_graph hS hg hV hbE
  have hedge : ∀ e : E, ∃ a : 𝕀 → S, IsArcMap a ∧ range a = e.1 ∧ e.1 ∩ V = {a 0, a 1} := by
    rintro ⟨e, he⟩
    obtain ⟨u, v, -, hl, hi⟩ := hg.edge e he
    obtain ⟨a, ha, h1, h2, h3⟩ := hl.exists_arc
    exact ⟨a, ha, h1, by simp only [hi, h2, h3]⟩
  choose a ha har hai using hedge
  have : Finite E := hg.fine.to_subtype
  let eqv : Fin (Nat.card E) ≃ E := (Finite.equivFin E).symm
  let b : Fin (Nat.card E) → 𝕀 → S := fun i ↦ a (eqv i)
  let inner : Fin (Nat.card E) → Prop := fun i ↦ (eqv i).1 ∈ 𝓔
  have hb : ∀ i, IsArcMap (b i) := fun i ↦ ha _
  have hr : ∀ i, range (b i) = (eqv i).1 := fun i ↦ har _
  have hi : ∀ i, (eqv i).1 ∩ V = {b i 0, b i 1} := fun i ↦ hai _
  have hsurj : ∀ e ∈ E, ∃ i, (eqv i).1 = e := fun e he ↦ ⟨eqv.symm ⟨e, he⟩, by rw [Equiv.apply_symm_apply]⟩
  have hendm : ∀ i (t : 𝕀), b i t ∈ V → t = 0 ∨ t = 1 := fun i t ht ↦ by
    have h1 : b i t ∈ (eqv i).1 ∩ V := ⟨hr i ▸ mem_range_self t, ht⟩
    rw [hi] at h1
    rcases h1 with h1 | h1
    · exact .inl ((hb i).2 h1)
    · exact .inr ((hb i).2 h1)
  have hmemV : ∀ (e : Set S) i, (eqv i).1 = e → ∀ x ∈ e, x ∈ V → b i 0 = x ∨ b i 1 = x := by
    rintro e i rfl x hx hxV
    have h1 : x ∈ (eqv i).1 ∩ V := ⟨hx, hxV⟩
    rw [hi] at h1
    rcases h1 with h1 | h1
    · exact .inl h1.symm
    · exact .inr h1.symm
  have hΦV : Φ.V ⊆ V := fun x hx ↦ hNV (.inl (.inl hx))
  have hfam : IsLineFamily b inner := by
    refine ⟨hb, ?_, ?_, ?_, ?_⟩
    · intro i j u v hu hv he
      rw [extI_of_mem _ hu, extI_of_mem _ hv] at he
      by_cases hij : i = j
      · subst hij
        exact .inl ⟨rfl, congrArg Subtype.val ((hb i).2 he)⟩
      · right
        have hne : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
        have hx : b i ⟨u, hu⟩ ∈ V := hg.disj _ (eqv i).2 _ (eqv j).2 hne
          ⟨hr i ▸ mem_range_self _, by rw [he]; exact hr j ▸ mem_range_self _⟩
        have hx' : b j ⟨v, hv⟩ ∈ V := he ▸ hx
        refine ⟨?_, ?_⟩
        · rcases hendm i _ hx with h | h
          · exact .inl (congrArg Subtype.val h)
          · exact .inr (congrArg Subtype.val h)
        · rcases hendm j _ hx' with h | h
          · exact .inl (congrArg Subtype.val h)
          · exact .inr (congrArg Subtype.val h)
    · intro i hin u hu hbd
      have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
      rw [extI_of_mem _ hu'] at hbd
      have hx : b i ⟨u, hu'⟩ ∈ V := hNV (hbdN _ hin ⟨hr i ▸ mem_range_self _, hbd⟩)
      rcases hendm i _ hx with h | h
      · exact hu.1.ne' (congrArg Subtype.val h)
      · exact hu.2.ne (congrArg Subtype.val h)
    · intro i hin u hu
      rw [extI_of_mem _ hu]
      exact hnon _ (eqv i).2 hin (hr i ▸ mem_range_self _)
    · intro x hx
      obtain ⟨e, he, hxe⟩ := hbE hx
      obtain ⟨i, rfl⟩ := hsurj e he
      exact ⟨i, hr i ▸ hxe⟩
  have hbound : Nat.card E ≤ B + Φ.V.ncard + K.V.ncard + 3 * K.E.ncard := by
    rw [Nat.card_coe_set_eq]
    have h1 : N.ncard ≤ (Φ.V ∪ K.V).ncard + (m '' K.E).ncard := ncard_union_le _ _
    have h2 : (Φ.V ∪ K.V).ncard ≤ Φ.V.ncard + K.V.ncard := ncard_union_le _ _
    have h3 : (m '' K.E).ncard ≤ K.E.ncard := ncard_image_le hEf
    have h4 : 𝓔.ncard ≤ (L₁ '' K.E).ncard + (L₂ '' K.E).ncard := ncard_union_le _ _
    have h5 : (L₁ '' K.E).ncard ≤ K.E.ncard := ncard_image_le hEf
    have h6 : (L₂ '' K.E).ncard ≤ K.E.ncard := ncard_image_le hEf
    omega
  refine ⟨_, b, inner, hbound, hfam, ⟨V', E', 𝓕, hd, fun i ↦ ?_, fun i ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : b i 0 ∈ (eqv i).1 ∩ V := hi i ▸ .inl rfl
    have h1 : b i 1 ∈ (eqv i).1 ∩ V := hi i ▸ .inr rfl
    exact ⟨hVV h0.2, hVV h1.2⟩
  · rw [hr]
    exact (subset_sUnion_of_mem (eqv i).2).trans hEE
  · apply Subset.antisymm
    · intro x hx
      rw [K.U_eq] at hx
      have hin : x ∈ ⋃₀ 𝓔 := by
        rcases hx with hx | hx
        · obtain ⟨e, he, hc⟩ := hKV x hx
          exact hcl e he hc
        · obtain ⟨e, he, hc⟩ := mem_iUnion₂.mp hx
          exact hcl e he hc
      obtain ⟨L, hL, hxL⟩ := hin
      obtain ⟨i, hie⟩ := hsurj L (h𝓔E hL)
      refine mem_biUnion (show i ∈ {i | inner i} from ?_) (by rw [hr, hie]; exact hxL)
      show (eqv i).1 ∈ 𝓔
      rw [hie]
      exact hL
    · refine iUnion₂_subset fun i hin ↦ ?_
      rw [hr]
      obtain ⟨e, he, -, hLc⟩ := hgood _ hin
      exact hLc.trans (K.closure_subset_U he)
  · intro v hv
    obtain ⟨e, he, hc⟩ := hKV v hv
    have hvin := hcl e he hc
    obtain ⟨L, hL, hxL⟩ := hvin
    obtain ⟨i, hie⟩ := hsurj L (h𝓔E hL)
    refine ⟨i, ?_, hmemV L i hie v hxL (hNV (.inl (.inr hv)))⟩
    show (eqv i).1 ∈ 𝓔
    rw [hie]
    exact hL
  · intro v hv
    obtain ⟨e, he, hxe⟩ := hbE (Φ.V_subset hv)
    obtain ⟨i, hie⟩ := hsurj e he
    exact ⟨i, hmemV e i hie v hxe (hΦV hv)⟩
  · intro x hx
    obtain ⟨e, he, hne, hxe⟩ := hcov x hx
    obtain ⟨i, rfl⟩ := hsurj e he
    exact ⟨i, hne, hr i ▸ hxe⟩
  · intro i hin
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hcon : Continuous (extI (b i)) := continuous_extI (hb i).1
    have hoffE : ∀ u ∈ Ioo (0 : ℝ) 1, extI (b i) u ∉ Φ.V := fun u hu hx ↦ by
      have hu' := Ioo_subset_Icc_self hu
      rw [extI_of_mem _ hu'] at hx
      rcases hendm i _ (hΦV hx) with h | h
      · exact hu.1.ne' (congrArg Subtype.val h)
      · exact hu.2.ne (congrArg Subtype.val h)
    let J : Set ℝ := {u | u ∈ Icc (0 : ℝ) 1 ∧ extI (b i) u ∉ Φ.V}
    have hJ : J.OrdConnected := by
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      have h0 : 0 < z := lt_of_le_of_lt hx.1.1 (lt_of_le_of_ne hz.1 (Ne.symm hzx))
      have h1 : z < 1 := lt_of_lt_of_le (lt_of_le_of_ne hz.2 hzy) hy.1.2
      exact ⟨⟨h0.le, h1.le⟩, hoffE z ⟨h0, h1⟩⟩
    have hJne : J.Nonempty := ⟨1 / 2, h12, hoffE _ (by norm_num)⟩
    have hpc : IsPathConnected (extI (b i) '' J) := (hJ.convex.isPathConnected hJne).image hcon
    have hsub : extI (b i) '' J ⊆ bd S \ Φ.V := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, hu.2⟩
      rw [extI_of_mem _ hu.1]
      exact hnon _ (eqv i).2 hin (hr i ▸ mem_range_self _)
    have hx₀ : extI (b i) (1 / 2) ∈ extI (b i) '' J := ⟨1 / 2, ⟨h12, hoffE _ (by norm_num)⟩, rfl⟩
    refine ⟨_, GM07.pathComponentIn_mem_arcComponentsIn (hsub hx₀), ?_⟩
    rintro _ ⟨⟨t, rfl⟩, hx⟩
    exact hpc.subset_pathComponentIn hx₀ hsub ⟨t, ⟨t.2, by rwa [extI_coe]⟩, extI_coe _ _⟩

#print axioms counted_feature
end Rates.Features
end
end SCG.Hardy
