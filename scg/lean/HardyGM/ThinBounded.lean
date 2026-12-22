import HardyGM.ThinVolume

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM19 GraphMinor.Surface
open SCG.GMT SCG.GMT.Paint SCG.GMT.Paint.Bare Topology Set
namespace ThinVolume
variable {S : Type} [TopologicalSpace S] [T2Space S]
  {Γ : GM19.Painting S}
-- Adapted from GraphMinor/GM19/Thinning.lean (theorem21Topology).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Strengthens GM/BareTopology.lean for the number of frame vertices and thin edges.
theorem thin_bounded :
    ∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
    ∃ Φ : GM19.Frame S, Φ.V.ncard ≤ 2*numCuffs S ∧ ∀ Γ : GM19.Painting S, Γ.IsInternallyThreeConnected →
    ∃ (h : S ≃ₜ S) (Γ' : GM19.Painting S) (s : Set S → Set S),
      IsThinning Φ Γ h Γ' s ∧ Companions Γ' ∧ Γ'.E.ncard ≤ 4*Γ.E.ncard := by
  classical
  intro S _ hS _
  have : T2Space S := hS.2.1
  have hpar : ∀ C : cuffs S, Nonempty (Circle ≃ₜ C.1) := fun C ↦ (cuff_statement S hS).2.2 C.1 C.2
  let par : ∀ C : cuffs S, Circle ≃ₜ C.1 := fun C ↦ (hpar C).some
  let Φ := stdFrame par hS
  refine ⟨Φ, rim hS par, fun Γ hΓ ↦ ?_⟩
  obtain ⟨h, hm, hedge⟩ := exists_move par hS Γ
  let Γ₁ := Γ.push h
  obtain ⟨Δ, L, R, hl⟩ := exists_isLensed Γ₁
  have hΔ := hl.isCore
  let g : Set S → List S := fun e ↦
    if Painting.IsBorder e ∧ ¬ ∀ s ∈ Φ.sides, e ⊆ s → DirAgrees s (Φ.γ s) e (Γ₁.γ e)
    then (Γ₁.γ e).reverse else Γ₁.γ e
  have hg : ∀ e ∈ Γ₁.E, (tilde e).ncard = 2 → g e = Γ₁.γ e ∨ g e = (Γ₁.γ e).reverse := by
    intro e _ _
    by_cases hc : Painting.IsBorder e ∧ ¬ ∀ s ∈ Φ.sides, e ⊆ s → DirAgrees s (Φ.γ s) e (Γ₁.γ e)
    · exact Or.inr (ite_eq_left hc)
    · exact Or.inl (ite_eq_right hc)
  let Γ' := thinP hΔ g hg
  have hE' : Γ'.E = pieces Γ₁ Δ := pieces_eq hΔ
  have hint₁ := push_internally h Γ hΓ
  have hbcase : ∀ e' ∈ Γ'.E, Painting.IsBorder e' → e' ∈ Γ₁.E ∧ (tilde e').ncard = 2 := by
    intro e' he' hb
    rw [hE'] at he'
    obtain ⟨x, hxe, hxb⟩ := id hb
    rcases he' with he' | ⟨c, hc, rfl⟩
    · rcases Γ₁.sk_cases he' with h' | ⟨c, hc, h3, hsub, -⟩
      · exact h'
      · have := size_two_of_border Γ₁ hc ⟨x, hsub hxe, hxb⟩
        omega
    · have := size_two_of_border Γ₁ hc.1 ⟨x, hΔ.core_subset hc.1 hc.2 hxe, hxb⟩
      have := hc.2
      omega
  have hthree : ∀ e ∈ Γ.E, (tilde e).ncard = 3 → h '' e ∈ Γ₁.E ∧ (tilde (h '' e)).ncard = 3 := by
    intro e he h3
    exact ⟨push_mem h Γ he, by rw [ncard_tilde_image, h3]⟩
  have htwo : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → h '' e ∈ Γ₁.E ∧ (tilde (h '' e)).ncard = 2 := by
    intro e he h2
    exact ⟨push_mem h Γ he, by rw [ncard_tilde_image, h2]⟩
  have lim : Γ'.E.ncard ≤ 4*Γ.E.ncard := by
    rw [hE']
    refine (pieces_count Γ₁ Δ).trans (Nat.mul_le_mul_left 4 ?_)
    unfold Γ₁
    rw [push_E]
    exact ncard_image_le Γ.finite_edges
  refine ⟨h, Γ', fun e ↦ core Δ (h '' e), ?_, ?_, lim⟩
  case refine_2 =>
    intro e he he3 _
    rw [hE'] at he
    rcases he with he | ⟨c,hc,rfl⟩
    · have := (Γ₁.sk_size he).1
      omega
    obtain ⟨f,hf⟩ := Γ₁.exists_sk_in hc.1
    refine ⟨f,by rw [hE']; exact Or.inl hf.mem,
      (internal_of_three Γ₁ hc.1 hc.2).mono_left hf.subset,
      (Γ₁.sk_size hf.mem).1,?_⟩
    obtain ⟨u,v,_,_,hV,_⟩ := Γ₁.sk_line hf.mem
    rw [hΔ.tilde_core hc.1 hc.2, ← Γ₁.closure_inter_V hc.1]
    exact fun x hx => ⟨closure_mono hf.subset hx.1,hV hx⟩
  refine
    { null := hasNullSignature_of_moves hm
      null_symm := hasNullSignature_of_moves fun C ↦ (hm C).symm
      V_eq := rfl
      fits := ?_
      three := ?_
      three_inj := ?_
      three_surj := ?_
      two := ?_
      internal_γ := ?_
      border_γ := ?_
      rest := ?_
      short := ?_ }
  · refine
      { V_subset := ?_
        short_sides := ?_
        border_dir := ?_
        internally_three_connected := thin_internally hS hint₁ hl g hg
        size_three_region := thin_region hS hl g hg }
    · refine iUnion_subset fun C x hx ↦ ?_
      obtain ⟨e, he, -, -, heq⟩ := hedge C
      have hxt : x ∈ tilde (upSide par C) := by
        rw [tilde_up]
        exact hx
      rw [← heq, tilde_image_homeo] at hxt
      exact image_mono (Γ.tilde_subset_V he) hxt
    · intro t ht
      obtain ⟨C, rfl⟩ := stdFrame_short par hS ht
      obtain ⟨e, he, -, h2, heq⟩ := hedge C
      rw [hE', ← heq]
      exact Or.inl (Γ₁.two_mem_sk (htwo e he h2).1 (htwo e he h2).2)
    · intro e' he' hb s hs hes
      obtain ⟨h₁, h₂⟩ := hbcase e' he' hb
      change DirAgrees s (Φ.γ s) e' (thinγ Γ₁ Δ g e')
      rw [thinγ_two hΔ g h₁ h₂]
      by_cases hall : ∀ s ∈ Φ.sides, e' ⊆ s → DirAgrees s (Φ.γ s) e' (Γ₁.γ e')
      · have hgq : g e' = Γ₁.γ e' := ite_eq_right fun hc ↦ hc.2 hall
        rw [hgq]
        exact hall s hs hes
      · have hgq : g e' = (Γ₁.γ e').reverse := ite_eq_left ⟨hb, hall⟩
        rw [hgq]
        push Not at hall
        obtain ⟨s', hs', hes', hn⟩ := hall
        obtain ⟨z, hz⟩ := h₁.1
        have hss : s' = s := arcComp_eq_of_mem hs' hs (hes' hz) (hes hz)
        subst hss
        obtain ⟨x, y, hγ, hxy⟩ := list_two Γ₁ h₁ h₂
        have hset := Γ₁.γ_set e' h₁
        rw [hγ] at hset
        have hxt : x ∈ tilde e' := hset ▸ (by simp)
        have hyt : y ∈ tilde e' := hset ▸ (by simp)
        have hcl : closure e' ⊆ closure s' := closure_mono hes
        rw [hγ] at hn ⊢
        rcases dirAgrees_or par hS hs hxy hes (hcl hxt.1) (hcl hyt.1) with h' | h'
        · exact absurd h' hn
        · simpa using h'
  · intro e he h3
    obtain ⟨h₁, h₂⟩ := hthree e he h3
    refine ⟨?_, ?_, ?_⟩
    · rw [hE']
      exact Or.inr ⟨_, ⟨h₁, h₂⟩, rfl⟩
    · rw [hΔ.tilde_core h₁ h₂, tilde_image_homeo]
    · change thinγ Γ₁ Δ g _ = _
      rw [thinγ_core hΔ g h₁ h₂, push_γ]
  · intro e he e' he' heq
    have := core_injOn hΔ ⟨(hthree e he.1 he.2).1, (hthree e he.1 he.2).2⟩
      ⟨(hthree e' he'.1 he'.2).1, (hthree e' he'.1 he'.2).2⟩ heq
    exact h.injective.image_injective this
  · intro e' he' h3
    rw [hE'] at he'
    rcases he' with he' | ⟨c, hc, rfl⟩
    · have := (Γ₁.sk_size he').1
      omega
    · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ hc.1
      have h3' := hc.2
      simp only [] at h3'
      rw [ncard_tilde_image] at h3'
      exact ⟨e, he, h3', rfl⟩
  · intro e he h2
    rw [hE']
    exact Or.inl (Γ₁.two_mem_sk (htwo e he h2).1 (htwo e he h2).2)
  · intro e he h2 hi
    change thinγ Γ₁ Δ g _ = _
    rw [thinγ_two hΔ g (htwo e he h2).1 (htwo e he h2).2]
    have hnb : ¬ Painting.IsBorder (h '' e) := fun hb ↦
      (isInternal_iff_not_border.mp hi) ((isBorder_image h).mp hb)
    change (if _ then _ else _) = _
    rw [ite_eq_right (fun hc ↦ hnb hc.1), push_γ]
  · intro e he hb
    have h2 := size_two_of_border Γ he hb
    change thinγ Γ₁ Δ g _ = _ ∨ thinγ Γ₁ Δ g _ = _
    rw [thinγ_two hΔ g (htwo e he h2).1 (htwo e he h2).2, ← push_γ h Γ e]
    exact hg _ (htwo e he h2).1 (htwo e he h2).2
  · intro e' he' h2
    rw [hE'] at he'
    rcases he' with he' | ⟨c, hc, rfl⟩
    · rcases Γ₁.sk_cases he' with ⟨h₁, -⟩ | ⟨c, hc, h3, hsub, -⟩
      · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ h₁
        refine Or.inl ⟨e, he, ?_, rfl⟩
        rw [← ncard_tilde_image h]
        exact h2
      · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ hc
        have h3' : (tilde e).ncard = 3 := by
          rw [← ncard_tilde_image h]
          exact h3
        right
        refine ⟨?_, e, he, h3', ?_⟩
        · exact (internal_of_three Γ₁ hc h3).mono_left hsub
        · obtain ⟨u, v, -, -, hV, -⟩ := Γ₁.sk_line he'
          rw [← tilde_image_homeo, ← Γ₁.closure_inter_V hc]
          exact fun x hx ↦ ⟨closure_mono hsub hx.1, hV hx⟩
    · have := hc.2
      rw [hΔ.tilde_core hc.1 hc.2] at h2
      omega
  · intro t ht
    obtain ⟨C, rfl⟩ := stdFrame_short par hS ht
    obtain ⟨e, he, -, -, heq⟩ := hedge C
    exact ⟨e, he, heq⟩
end ThinVolume
#print axioms ThinVolume.thin_bounded

end
end SCG.Hardy
