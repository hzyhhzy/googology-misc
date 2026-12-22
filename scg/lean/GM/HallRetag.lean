import GM.HallReplace
import GraphMinor.GM20.Section4i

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
namespace Steady

-- Adapted from GraphMinor/GM20/Retag.lean (WellBehaved.retag_zero, wellBehaved_of_retag).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem retag_zero (h : Steady b0 𝓕) :
    Steady b0 (retagPatchwork (fun _ => 0) '' 𝓕) := by
  refine ⟨h.static.retag_zero,?_⟩
  intro j B Ω I _ _ Y D y G u c
  let p i := ∃ s, D.on s i
  let Q (i : Subtype p) := G i.val
  apply Paid.fromCut p _ (fun s i d => ⟨s,d⟩)
  choose P hP hc using fun i : Subtype p => c i.property.choose i.val i.property.choose_spec
  choose P₀ hP₀ hPeq using hP
  let R : Subtype p → Patchwork Ω α β := fun i => (P₀ i).relabel fun e => (Q i).φ (0,e)
  have hc' : ∀ i, IsCompletionOf (retagPatchwork (fun _ ↦ 0) (P₀ i)) (Q i) := fun i ↦
    (hPeq i).symm ▸ hc i
  have h₁ : ∀ i, Simulated (Q i) (R i) := fun i ↦
    simulated_of_retag' (t := fun _ ↦ 0) (hc' i).G_eq (hc' i).dom_eq
      (fun e he ↦ (hc' i).μ_eq ⟨e, he, rfl⟩) (fun e he ↦ (hc' i).Δ_eq ⟨e, (P₀ i).dom_subset he, rfl⟩)
      (fun _ _ ↦ rfl)
  have h₂ : ∀ i, Simulated (R i) (Q i) := fun i ↦
    simulated_retag' (t := fun _ ↦ 0) (hc' i).G_eq (hc' i).dom_eq
      (fun e he ↦ (hc' i).μ_eq ⟨e, he, rfl⟩) (fun e he ↦ (hc' i).Δ_eq ⟨e, (P₀ i).dom_subset he, rfl⟩)
      (fun _ _ ↦ rfl)
  have r : Paid b0 (D.cut p) (Grove.sim R) := by
    refine h.pay y R ?_ (fun _ i _ => ⟨_,hP₀ i,isCompletionOf_relabel _ _⟩)
    intro s i a e m
    apply u s i.val a (0,e)
    change (0,e) ∈ (Q i).G.edgeSet
    rw [(hc' i).G_eq]
    exact ⟨e,m,rfl⟩
  exact r.rename (f := id) (fun _ _ m => m) (fun _ i l _ _ d => ((h₁ i).trans d).trans (h₂ l))

theorem of_retag {𝓢 : Set (UnlabeledPatchwork α (ℕ × β))} (h : Steady b0 𝓢)
    (hF : ∀ P ∈ 𝓕, ∃ t : β → ℕ, retagPatchwork t P ∈ GM20.completions Unit 𝓢) :
    Steady b0 𝓕 := by
  refine ⟨wellBehaved_of_retag h.static hF,?_⟩
  intro j B Ω I _ _ Y D y G u c
  let p i := ∃ s, D.on s i
  let Q (i : Subtype p) := G i.val
  apply Paid.fromCut p _ (fun s i d => ⟨s,d⟩)
  choose P hP hc using fun i : Subtype p => c i.property.choose i.val i.property.choose_spec
  choose t ht using fun i => hF (P i) (hP i)
  let R (i : Subtype p) := retagPatchwork (t i) (Q i)
  have r : Paid b0 (D.cut p) (Grove.sim R) := by
    apply h.pay y R
    · rintro s i a _ ⟨e,m,rfl⟩
      exact u _ _ a e m
    intro _ i _
    obtain ⟨S,hS,hcS⟩ := ht i
    exact ⟨S,hS,hcS.trans ((hc i).retag (t i))⟩
  exact r.rename (f := id) (fun _ _ m => m) (fun _ i l _ _ d =>
    ((simulated_retag (t i) (Q i)).trans d).trans (simulated_of_retag (t l) (Q l)))

-- Adapted from GraphMinor/GM20/Section4i.lean (theorem_4_13_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem replaceLoc {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) (k w : ℕ)
    (h₂ : ∀ P₂ ∈ 𝓕₂, ∃ F ⊆ P₂.dom, F.ncard ≤ w ∧ ∃ P₁ ∈ 𝓕₁, ∃ A : β → RootedHypergraph α β,
      IsRootedLocation P₁.G (A '' F) ∧ P₂.G.roots = P₁.G.roots ∧
      P₂.G.toHypergraph.deleteEdges F = rootedLocationCore P₁.G (A '' F) ∧
      IsCompletionOf (P₁.restrict (P₂.G.deleteEdges F)) (P₂.deleteEdges F) ∧
      ∀ f ∈ F, (A f).roots = P₂.μ f ∧ (P₂.G.ends f).ncard ≤ k) :
    Steady b0 𝓕₂ := by
  classical
  let z : β → ℕ := fun _ ↦ 0
  refine of_retag (𝓢 := replaceSet (retagPatchwork z '' 𝓕₁) k w)
    (replaceMany h.retag_zero (by rintro _ ⟨P, hP, rfl⟩; exact (ha P hP).retag z) k w)
    fun P₂ hP₂ ↦ ?_
  obtain ⟨F, hF, hw, P₁, hP₁, A, hℒ, hroots, hcore, hres, hA⟩ := h₂ P₂ hP₂
  -- The new edges get the tag `1`, all other edges the tag `0`.
  let t : β → ℕ := fun e ↦ if e ∈ F then 1 else 0
  let ι : β → ℕ × β := fun e ↦ (t e, e)
  refine ⟨t, retagPatchwork t P₂, ?_, IsCompletionOf.refl _⟩
  have himg : (fun p : ℕ × β ↦ retagRooted z (A p.2)) '' (ι '' F) = retagRooted z '' (A '' F) := by
    rw [image_image, image_image]
  have htz : ∀ e ∈ (P₂.G.toHypergraph.deleteEdges F).edgeSet, z e = t e := fun e he ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h he.2).symm
  have hdel : (retagPatchwork t P₂).G.toHypergraph.deleteEdges (ι '' F) =
      retagHyper z (P₂.G.toHypergraph.deleteEdges F) := by
    change (retagHyper t P₂.G.toHypergraph).deleteEdges (ι '' F) = _
    rw [retagHyper_deleteEdges, retagHyper_congr htz]
  have hle : (P₂.G.deleteEdges F).toHypergraph ≤ P₁.G.toHypergraph := by
    change P₂.G.toHypergraph.deleteEdges F ≤ P₁.G.toHypergraph
    rw [hcore]
    exact core_le hℒ
  refine mem_replaceSet_iff.mpr ⟨ι '' F, ?_, retagPatchwork z P₁, ⟨P₁, hP₁, rfl⟩,
    fun p ↦ retagRooted z (A p.2), ⟨?_, ?_, himg ▸ hℒ.retag z, hroots, ?_, ?_, ?_⟩⟩
  · rw [Set.ncard_image_of_injective _ (retag_injective t)]
    exact hw
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hF hf, rfl⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨f, hf, rfl⟩ hp
    have h₁ : t f = 0 := (mem_retagHyper_edgeSet.mp hp).1
    have h₂ : t f = 1 := by simp [t, hf]
    omega
  · rw [himg, show (retagPatchwork z P₁).G = retagRooted z P₁.G from rfl, core_retag hℒ, hdel,
      hcore]
  · have hG' : (retagPatchwork t P₂).G.deleteEdges (ι '' F) =
        retagRooted z (P₂.G.deleteEdges F) :=
      RootedHypergraph.ext_of (congrArg (·.vertexSet) hdel) (congrArg (·.edgeSet) hdel)
        (congrArg (·.Inc) hdel) rfl
    rw [hG']
    exact (((restrict_retag hle).trans (hres.retag z)).trans (retag_congr htz)).trans
      (retag_deleteEdges t P₂ F)
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨(hA f hf).1, ?_⟩
    change ((retagHyper t P₂.G.toHypergraph).ends (t f, f)).ncard ≤ k
    rw [retagHyper_ends]
    exact (hA f hf).2

#print axioms replaceLoc
end Steady

end Halls

end
end SCG.GMT
