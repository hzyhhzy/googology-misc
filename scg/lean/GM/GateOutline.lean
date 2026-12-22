import GM.PivotPlaces
import GraphMinor.GM19.Section14u

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.GM19 GraphMinor.GM19.TangleDatum
namespace Paint.Pivot.Gate
variable {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α : Type} {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}

variable {Da Db : TangleDatum cap χ} {𝒲a 𝒲b : Set (Set Shat)}
  {rot : Pivot χ.Ω3} {t : Set S → Spin}

variable {fa : ∀ W : ↥𝒲a, WheelFrame Da W.1} {fb : ∀ W : ↥𝒲b, WheelFrame Db W.1} {p : ↥𝒲a → ↥𝒲b} {θ : ↥𝒲a → ℕ → ℕ} {Rt : ↥𝒲a → Shat → Shat → Prop}
  {Out : Shat → Shat → Prop}

-- Adapted from GraphMinor/GM19/Section14p.lean (StairSystem.isOutline).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem matched (h : StairSystem fa fb p θ Rt Out) (hd : χ.IsDisjoint) (hfa : 𝒲a.Finite) (hda : 𝒲a.PairwiseDisjoint id) (hfb : 𝒲b.Finite) (hdb : 𝒲b.PairwiseDisjoint id)
    (τ : Arm Da.P.Γ → Arm Db.P.Γ) (σe : Set S → Set S)
    (hτS : ∀ W, ∀ i < (fa W).R.k, ∃ q < (fb (p W)).R.k, θ W q = i ∧ (q + 1 < (fb (p W)).R.k → θ W (q + 1) = θ W q + 1) ∧ τ ((fa W).secArm i) = (fb (p W)).secArm q)
    (hτH : ∀ W (hc : (fa W).H.V.ncard ≠ 1), ∃ hc' : (fb (p W)).H.V.ncard ≠ 1, τ ((fa W).hubArm hc) = (fb (p W)).hubArm hc')
    (hπ : ∀ W, ∀ A ∈ (fa W).arms, (τ A).π.length = A.π.length ∧ ∀ (i : ℕ) (hi : i < A.π.length) (hi' : i < (τ A).π.length),
      Stair.Back (fa W) (fb (p W)) (θ W) (Rt W) (cap.emb (τ A).π[i]) (cap.emb A.π[i]))
    (hem : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, σe e ∈ (coverLoc 𝒲b hfb hdb fb).M.edgeSet)
    (hsize : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, (tilde (σe e)).ncard = (tilde e).ncard)
    (hinj : InjOn σe (coverLoc 𝒲a hfa hda fa).M.edgeSet)
    (hends : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, ∀ (i : ℕ) (hi : i < ((rot.rep t Da.P).Γ.γ e).length) (hi' : i < (Db.P.Γ.γ (σe e)).length),
      Out (cap.emb (Db.P.Γ.γ (σe e))[i]) (cap.emb ((rot.rep t Da.P).Γ.γ e)[i]))
    (hle : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, χ.unionLE ((rot.rep t Da.P).φ e) (Db.P.φ (σe e))) :
    Pivot.Outline rot t (⟨hd, Da.P, coverLoc 𝒲a hfa hda fa⟩ : Place χ) ⟨hd, Db.P, coverLoc 𝒲b hfb hdb fb⟩ τ := by
  classical
  have hinjE := cap.isEmbedding.injective
  let σv : S → Set S := fun v ↦ {u | u ∈ Db.P.Γ.V ∧ StairSystem.GBack fa fb p θ Rt Out (cap.emb u) (cap.emb v)}
  have hpick : ∀ {y x}, y ∈ Db.P.Γ.hatV cap → ∀ {v}, x = cap.emb v → StairSystem.GBack fa fb p θ Rt Out y x → (σv v).Nonempty := by
    rintro y x ⟨u, hu, rfl⟩ v rfl hb
    exact ⟨u, hu, hb⟩
  have hclass : ∀ A ∈ (coverLoc 𝒲a hfa hda fa).arms, ∃ W, A ∈ (fa W).arms := fun A hA ↦ mem_iUnion.mp hA
  refine ⟨?_, ?_, σv, σe, ⟨RootedLocation.M_le _, fun e he ↦ (hem e he).1, hsize, hinj, ?_, fun _ _ _ hu ↦ hu.1, ?_, ?_, ?_⟩, hem, ?_, ?_, hle⟩
  · intro A hA
    obtain ⟨W, hW⟩ := hclass A hA
    refine mem_iUnion.mpr ⟨p W, ?_⟩
    rcases hW with ⟨i, hi, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨q, hq, -, -, e⟩ := hτS W i hi
      rw [e]
      exact .inl ⟨q, hq, rfl⟩
    · obtain ⟨hc', e⟩ := hτH W hc
      rw [e]
      exact .inr ⟨hc', rfl⟩
  · -- `τ` is one to one.
    intro A hA A' hA' he
    obtain ⟨W, hW⟩ := hclass A hA
    obtain ⟨W', hW'⟩ := hclass A' hA'
    have hmem : ∀ {W A}, A ∈ (fa W).arms → τ A ∈ (fb (p W)).arms := by
      rintro W _ (⟨i, hi, rfl⟩ | ⟨hc, rfl⟩)
      · obtain ⟨q, hq, -, -, e⟩ := hτS W i hi
        rw [e]
        exact .inl ⟨q, hq, rfl⟩
      · obtain ⟨hc', e⟩ := hτH W hc
        rw [e]
        exact .inr ⟨hc', rfl⟩
    obtain rfl : W = W' := h.p_bij.1 (arm_wheel hdb (hmem hW) (he ▸ hmem hW'))
    rcases hW with ⟨i, hi, rfl⟩ | ⟨hc, rfl⟩ <;> rcases hW' with ⟨i', hi', rfl⟩ | ⟨hc', rfl⟩
    · obtain ⟨q, hq, e₁, -, e⟩ := hτS W i hi
      obtain ⟨q', hq', e₁', -, e'⟩ := hτS W i' hi'
      rw [e, e'] at he
      obtain rfl := (fb (p W)).secArm_inj hq hq' he
      rw [← e₁, ← e₁']
    · obtain ⟨q, hq, -, -, e⟩ := hτS W i hi
      obtain ⟨hc₂, e'⟩ := hτH W hc'
      rw [e, e'] at he
      exact absurd he (sec_ne_hub _ hc₂ q)
    · obtain ⟨q, hq, -, -, e⟩ := hτS W i' hi'
      obtain ⟨hc₂, e'⟩ := hτH W hc
      rw [e, e'] at he
      exact absurd he.symm (sec_ne_hub _ hc₂ q)
    · rfl
  · -- `σ(v)` is not empty.
    rintro v ⟨hvV, hvA⟩
    have hV : cap.emb v ∈ Da.P.Γ.hatV cap := ⟨v, hvV, rfl⟩
    by_cases hin : ∃ W : ↥𝒲a, cap.emb v ∈ discInt W.1
    · obtain ⟨W, hW⟩ := hin
      have hst := h.stair W
      have hoff : ∀ A ∈ (fa W).arms, ∀ Δ X, IsDiscArm (fa W) A Δ X → cap.emb v ∉ discInt Δ := fun A hA Δ X hc ↦
        (fa W).emb_notMem_discInt hc (hvA A (mem_iUnion.mpr ⟨W, hA⟩))
      rcases (fa W).mem_cases hV hW.1 hoff with ⟨i, hi, t, ht, e⟩ | hH
      · obtain ⟨q, hq, rfl⟩ := hst.surj hi
        have ht' : t ≤ (fb (p W)).top q := by
          rw [hst.top_eq q hq]
          exact ht
        exact hpick ((fb (p W)).levV_hatV ht') rfl (.inr ⟨W, .inl ⟨q, hq, t, ht', rfl, e⟩⟩)
      · obtain ⟨y, hy⟩ := hst.rt_a hH hV
        exact hpick (hst.rt_hub hy).1.2 rfl (.inr ⟨W, .inr (.inl hy)⟩)
    · push_neg at hin
      obtain ⟨y, hy⟩ := h.out_ne _ hV hin
      exact hpick (h.out_hat hy).1 rfl (.inl hy)
  · -- `σ(v)` is connected.
    intro v _ a a'
    obtain ⟨u, hu⟩ := a
    obtain ⟨u', hu'⟩ := a'
    exact reachable_of_skJoined (D := Db) (X := {y | StairSystem.GBack fa fb p θ Rt Out y (cap.emb v)}) (T := σv v) (fun a ha hx ↦ ⟨ha, hx⟩) (h.gjoin hda hu.2 hu'.2) hu hu' rfl rfl
  · -- The sets `σ(v)` are disjoint.
    intro v₁ _ v₂ _ hne
    refine disjoint_left.mpr fun u (h₁ : u ∈ σv v₁) (h₂ : u ∈ σv v₂) ↦ hne (hinjE (h.gback_fun hdb h₁.2 h₂.2))
  · -- The ends.
    intro e he i hi hi'
    have ho := hends e he i hi hi'
    obtain ⟨u, hu, hue⟩ := (h.out_hat ho).1
    have : u = (Db.P.Γ.γ (σe e))[i] := hinjE hue
    exact ⟨this ▸ hu, .inl ho⟩
  · -- The marches.
    intro A hA
    obtain ⟨W, hW⟩ := hclass A hA
    obtain ⟨h₁, h₂⟩ := hπ W A hW
    refine ⟨h₁, fun i hi hi' ↦ ⟨?_, .inr ⟨W, h₂ i hi hi'⟩⟩⟩
    have hmem : (τ A).π[i] ∈ {v | v ∈ (τ A).π} := List.getElem_mem hi'
    rw [(τ A).π_set] at hmem
    exact (τ A).isSeparation.left_le.vertexSet_subset hmem.1
  · -- At most one vertex of `σ(v)` is in `τ(A)`.
    intro A hA v _
    obtain ⟨W, hW⟩ := hclass A hA
    have hfin : (σv v ∩ (τ A).V).Finite := Db.P.Γ.finite_V.subset fun _ hu ↦ hu.1.1
    refine (ncard_le_one hfin).mpr fun u hu u' hu' ↦ hinjE ?_
    have hhat : ∀ {a}, a ∈ σv v → cap.emb a ∈ Db.P.Γ.hatV cap := fun {a} ha ↦ ⟨a, ha.1, rfl⟩
    rcases hW with ⟨i, hi, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨q, hq, -, hmove, e⟩ := hτS W i hi
      have hV : ∀ {a}, a ∈ (τ ((fa W).secArm i)).V → cap.emb a ∈ ((fb (p W)).sec q).Δ ∪ (fb (p W)).secX q := fun {a} ha ↦ by
        rw [e] at ha
        have h₂ : a ∈ ((fb (p W)).secArm q).minus.vertexSet := ha
        rw [((fb (p W)).secArm_disc q).minus] at h₂
        exact h₂.2
      obtain ⟨b₁, s₁⟩ := h.onSec hq hmove (hhat hu.1) (hV hu.2) hdb hu.1.2
      obtain ⟨b₂, s₂⟩ := h.onSec hq hmove (hhat hu'.1) (hV hu'.2) hdb hu'.1.2
      exact (h.stair W).sector_unique hq hmove b₁ b₂ (hhat hu.1) (hhat hu'.1) s₁ s₂
    · obtain ⟨hc', e⟩ := hτH W hc
      have hV : ∀ {a}, a ∈ (τ ((fa W).hubArm hc)).V → cap.emb a ∈ Db.ins (fb (p W)).H := fun {a} ha ↦ by
        rw [e] at ha
        have h₂ : a ∈ ((fb (p W)).hubArm hc').minus.vertexSet := ha
        rw [((fb (p W)).hubArm_disc hc').minus] at h₂
        have h₃ : cap.emb a ∈ Db.ins (fb (p W)).H ∪ ∅ := h₂.2
        rwa [union_empty] at h₃
      exact (h.stair W).rt_inj (h.onHub hc' (hhat hu.1) (hV hu.2) hdb hu.1.2) (h.onHub hc' (hhat hu'.1) (hV hu'.2) hdb hu'.1.2)

-- Adapted from GraphMinor/GM19/Section14u.lean (OutlineData.exists_outline).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem create {fa : ∀ W : ↥𝒲a, WheelFrame Da W.1} {fb : ∀ W : ↥𝒲b, WheelFrame Db W.1} {p : ↥𝒲a → ↥𝒲b} {Out : Shat → Shat → Prop} {Sym : ↥𝒲a → ℕ → ℕ → Prop} {β : Type} {Ω : QuasiOrder β}
    {ξa : Arm Da.P.Γ → β} {ξb : Arm Db.P.Γ → β} (h : OutlineData fa fb p Out Sym Ω ξa ξb) (hd : χ.IsDisjoint) (hfa : 𝒲a.Finite) (hda : 𝒲a.PairwiseDisjoint id) (hfb : 𝒲b.Finite) (hdb : 𝒲b.PairwiseDisjoint id)
    (σe : Set S → Set S)
    (hem : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, σe e ∈ (coverLoc 𝒲b hfb hdb fb).M.edgeSet)
    (hsize : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, (tilde (σe e)).ncard = (tilde e).ncard)
    (hinj : InjOn σe (coverLoc 𝒲a hfa hda fa).M.edgeSet)
    (hends : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, ∀ (i : ℕ) (hi : i < ((rot.rep t Da.P).Γ.γ e).length) (hi' : i < (Db.P.Γ.γ (σe e)).length),
      Out (cap.emb (Db.P.Γ.γ (σe e))[i]) (cap.emb ((rot.rep t Da.P).Γ.γ e)[i]))
    (hle : ∀ e ∈ (coverLoc 𝒲a hfa hda fa).M.edgeSet, χ.unionLE ((rot.rep t Da.P).φ e) (Db.P.φ (σe e))) :
    ∃ τ : Arm Da.P.Γ → Arm Db.P.Γ, Pivot.Outline rot t (⟨hd, Da.P, coverLoc 𝒲a hfa hda fa⟩ : Place χ) ⟨hd, Db.P, coverLoc 𝒲b hfb hdb fb⟩ τ ∧
      ∀ A ∈ (coverLoc 𝒲a hfa hda fa).arms, Ω.le (ξa A) (ξb (τ A)) := by
  classical
  have hst : ∀ W, ∃ θ, Stair (fa W) (fb (p W)) θ (rtOf (fa W) (fb (p W))) ∧ (∀ q < (fb (p W)).R.k, Out ((fb (p W)).R.vert q) ((fa W).R.vert (θ q))) ∧
      (∀ q, q + 1 < (fb (p W)).R.k → θ (q + 1) = θ q + 1 → Sym W q (θ q)) := fun W ↦ (h.walk W).exists_stair
  choose θ hθ hrim hsym using hst
  have hsys : StairSystem fa fb p θ (fun W ↦ rtOf (fa W) (fb (p W))) Out :=
    ⟨h.p_bij, hθ, h.out_fun, h.out_hat, h.out_off_b, h.out_off_a, hrim, h.out_ne, h.out_conn⟩
  have hS : ∀ W q, q < (fb (p W)).R.k → (q + 1 < (fb (p W)).R.k → θ W (q + 1) = θ W q + 1) → Sym W q (θ W q) := fun W q hq hm ↦ by
    by_cases hq₁ : q + 1 < (fb (p W)).R.k
    · exact hsym W q hq₁ (hm hq₁)
    · have e : q = (fb (p W)).R.k - 1 := by omega
      rw [e, (hθ W).last]
      exact (h.walk W).last_sym
  let rel : Arm Da.P.Γ → Arm Db.P.Γ → Prop := fun A A' ↦
    (∃ W, ∃ q, q < (fb (p W)).R.k ∧ A = (fa W).secArm (θ W q) ∧ A' = (fb (p W)).secArm q ∧ (q + 1 < (fb (p W)).R.k → θ W (q + 1) = θ W q + 1) ∧ ((fb (p W)).R.k ≤ q + 1 → θ W q + 1 = (fa W).R.k)) ∨
      ∃ W, ∃ (hc : (fa W).H.V.ncard ≠ 1) (hc' : (fb (p W)).H.V.ncard ≠ 1), A = (fa W).hubArm hc ∧ A' = (fb (p W)).hubArm hc' ∧ Ω.le (ξa ((fa W).hubArm hc)) (ξb ((fb (p W)).hubArm hc'))
  have hrel : ∀ A ∈ (coverLoc 𝒲a hfa hda fa).arms, ∃ A', rel A A' := by
    intro A hA
    obtain ⟨W, hW⟩ := mem_iUnion.mp hA
    rcases hW with ⟨i, hi, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨q, hq, rfl, h₁, h₂⟩ := (hθ W).exists_top hi
      exact ⟨_, .inl ⟨W, q, hq, rfl, rfl, h₁, h₂⟩⟩
    · obtain ⟨hc', hl⟩ := h.hub W hc
      exact ⟨_, .inr ⟨W, hc, hc', rfl, rfl, hl⟩⟩
  let τ : Arm Da.P.Γ → Arm Db.P.Γ := fun A ↦ if hA : ∃ A', rel A A' then hA.choose else trivialArm _
  have hτ : ∀ A ∈ (coverLoc 𝒲a hfa hda fa).arms, rel A (τ A) := fun A hA ↦ by
    simp only [τ, dite_eq_left (hrel A hA)]
    exact (hrel A hA).choose_spec
  have hmemS : ∀ W i, i < (fa W).R.k → (fa W).secArm i ∈ (coverLoc 𝒲a hfa hda fa).arms := fun W i hi ↦ mem_iUnion.mpr ⟨W, .inl ⟨i, hi, rfl⟩⟩
  have hmemH : ∀ W hc, (fa W).hubArm hc ∈ (coverLoc 𝒲a hfa hda fa).arms := fun W hc ↦ mem_iUnion.mpr ⟨W, .inr ⟨hc, rfl⟩⟩
  have hτS : ∀ W, ∀ i < (fa W).R.k, ∃ q < (fb (p W)).R.k, θ W q = i ∧ (q + 1 < (fb (p W)).R.k → θ W (q + 1) = θ W q + 1) ∧ ((fb (p W)).R.k ≤ q + 1 → θ W q + 1 = (fa W).R.k) ∧ τ ((fa W).secArm i) = (fb (p W)).secArm q := by
    intro W i hi
    rcases hτ _ (hmemS W i hi) with ⟨W', q, hq, e, e', h₁, h₂⟩ | ⟨W', hc, hc', e, -, -⟩
    · have hin := (hθ W').lt hq
      obtain rfl : W = W' := arm_wheel (Db := Da) hda (fb := fa) (.inl ⟨i, hi, rfl⟩) (e ▸ .inl ⟨_, hin, rfl⟩)
      obtain rfl := (fa W).secArm_inj hi hin e
      exact ⟨q, hq, rfl, h₁, h₂, e'⟩
    · obtain rfl : W = W' := arm_wheel (Db := Da) hda (fb := fa) (.inl ⟨i, hi, rfl⟩) (e ▸ .inr ⟨hc, rfl⟩)
      exact absurd e (sec_ne_hub _ hc i)
  have hτH : ∀ W (hc : (fa W).H.V.ncard ≠ 1), ∃ hc' : (fb (p W)).H.V.ncard ≠ 1, τ ((fa W).hubArm hc) = (fb (p W)).hubArm hc' ∧ Ω.le (ξa ((fa W).hubArm hc)) (ξb ((fb (p W)).hubArm hc')) := by
    intro W hc
    rcases hτ _ (hmemH W hc) with ⟨W', q, hq, e, -, -, -⟩ | ⟨W', hc₁, hc', e, e', hl⟩
    · have hin := (hθ W').lt hq
      obtain rfl : W = W' := arm_wheel (Db := Da) hda (fb := fa) (.inr ⟨hc, rfl⟩) (e ▸ .inl ⟨_, hin, rfl⟩)
      exact absurd e.symm (sec_ne_hub _ hc _)
    · obtain rfl : W = W' := arm_wheel (Db := Da) hda (fb := fa) (.inr ⟨hc, rfl⟩) (e ▸ .inr ⟨hc₁, rfl⟩)
      exact ⟨hc', e', hl⟩
  have hπ : ∀ W, ∀ A ∈ (fa W).arms, (τ A).π.length = A.π.length ∧ ∀ (i : ℕ) (hi : i < A.π.length) (hi' : i < (τ A).π.length),
      Stair.Back (fa W) (fb (p W)) (θ W) (rtOf (fa W) (fb (p W))) (cap.emb (τ A).π[i]) (cap.emb A.π[i]) := by
    rintro W _ (⟨i, hi, rfl⟩ | ⟨hc, rfl⟩)
    · obtain ⟨q, hq, rfl, h₁, h₂, e⟩ := hτS W i hi
      rw [e]
      exact (hθ W).back_π hq h₁ h₂ ((h.walk W).sym_code _ _ (hS W q hq h₁))
    · obtain ⟨hc', e, -⟩ := hτH W hc
      rw [e]
      have hl := (h.walk W).hub_len
      rw [(fb (p W)).hubList_of hc', (fa W).hubList_of hc, List.length_map, List.length_map] at hl
      refine ⟨hl, fun n hn hn' ↦ .inr (.inl ⟨n, ?_, ?_⟩)⟩
      · rw [(fb (p W)).hubList_of hc', List.getElem?_map, List.getElem?_eq_getElem hn']
        rfl
      · rw [(fa W).hubList_of hc, List.getElem?_map, List.getElem?_eq_getElem hn]
        rfl
  refine ⟨τ, matched (rot := rot) (t := t) hsys hd hfa hda hfb hdb τ σe (fun W i hi ↦ ?_) (fun W hc ↦ ?_) hπ hem hsize hinj hends hle, fun A hA ↦ ?_⟩
  · obtain ⟨q, hq, h₁, h₂, -, e⟩ := hτS W i hi
    exact ⟨q, hq, h₁, h₂, e⟩
  · obtain ⟨hc', e, -⟩ := hτH W hc
    exact ⟨hc', e⟩
  · obtain ⟨W, hW⟩ := mem_iUnion.mp hA
    rcases hW with ⟨i, hi, rfl⟩ | ⟨hc, rfl⟩
    · obtain ⟨q, hq, rfl, h₁, -, e⟩ := hτS W i hi
      rw [e]
      exact h.sym_le W q _ (hS W q hq h₁)
    · obtain ⟨hc', e, hl⟩ := hτH W hc
      rw [e]
      exact hl

#print axioms create

end Paint.Pivot.Gate

end
end SCG.GMT
