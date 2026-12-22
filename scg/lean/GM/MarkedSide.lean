import GM.MarkedReplace
import GraphMinor.GM20.Section5j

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

variable {ℒ : Set (RootedHypergraph α β)} {ℳ : Set (Hypergraph α β × Hypergraph α β)}
    {P₀ : UnlabeledPatchwork α β} {Hot : Set β}

/-- These small pieces consist entirely of three roots and one designated edge.
The edge can be restored directly in the final partial heart. -/
structure Single (G : RootedHypergraph α β) (Hot : Set β) (C : RootedHypergraph α β) : Prop where
  all : C.vertexSet = C.rootSet
  size : C.rootSet.ncard = 3
  one : ∃ f ∈ Hot, C.edgeSet = {f} ∧ C.rootSet = G.ends f

def Stamped (P : UnlabeledPatchwork α β) (Hot : Set β)
    (ℒ : Set (RootedHypergraph α β)) (W : Form α β) :=
  ∃ e, IsPatchworkHeart P ℒ e W.base ∧
    ∀ g ∈ W.marks, ∃ C ∈ ℒ, e C = g ∧ Single P.G Hot C

-- Adapted from GraphMinor/GM20/Section5i.lean (exists_sideSet_heart).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem side_heart [Infinite β] {P Q : UnlabeledPatchwork α β}
    {e : RootedHypergraph α β → β} (hD : SideData P.G ℒ ℳ) (hQ : IsPatchworkHeart P ℒ e Q)
    (hfinM : ℳ.Finite) :
    ∃ Q' e' F, IsPatchworkHeart P (sideSet P.G ℒ ℳ) e' Q' ∧
      (∀ g ∈ Q'.G.edgeSet \ F, ∃ C ∈ ℒ, C ∈ sideSet P.G ℒ ℳ ∧ e C = g ∧ e' C = g) ∧
      F ⊆ Q'.dom ∧ F.ncard ≤ ℳ.ncard ∧
      (Q'.G.deleteEdges F).toHypergraph ≤ Q.G.toHypergraph ∧
      IsCompletionOf (Q.restrict (Q'.G.deleteEdges F)) (Q'.deleteEdges F) ∧
      (∀ g ∈ Q.G.edgeSet, g ∉ Q'.G.edgeSet \ F → ∀ v ∈ Q'.G.vertexSet,
        Q.G.Inc g v → ∃ p ∈ ℳ, v ∈ (p.1 ∩ p.2).vertexSet) ∧
      ∀ g ∈ F, ∀ v, Q'.G.Inc g v → ∃ p ∈ ℳ, v ∈ (p.1 ∩ p.2).vertexSet := by
  classical
  have hfine := hD.fine
  have hfin : ℒ.Finite := hQ.finite hfine
  have hfine' := hD.isFine
  have hloc' := hD.isRootedLocation
  have hne : Nonempty (RootedHypergraph α β) := ⟨P.G⟩
  let f : Hypergraph α β × Hypergraph α β → RootedHypergraph α β := fun p ↦ sepRooted p.1 p.2
  have hfinj : InjOn f ℳ := fun p hp q hq h ↦ hD.inj p hp q hq (congrArg (·.toHypergraph) h)
  have hmainfin : (mainSet P.G ℒ ℳ).Finite := hfin.subset fun _ h ↦ h.1
  obtain ⟨fresh, hfresh, havoid⟩ := exists_injOn_avoid (δ := β) (hfinM.image f)
    (hmainfin.image e)
  let e' : RootedHypergraph α β → β := fun L ↦ if L ∈ mainSet P.G ℒ ℳ then e L else fresh L
  have he₁ : ∀ {C}, C ∈ mainSet P.G ℒ ℳ → e' C = e C := fun hC ↦ ite_eq_left hC
  have he₂ : ∀ {p}, p ∈ ℳ → e' (f p) = fresh (f p) := fun hp ↦ ite_eq_right (hD.sep_notMem_main hp)
  have hinj' : InjOn e' (sideSet P.G ℒ ℳ) := by
    rintro L₁ (h₁ | ⟨p, hp, rfl⟩) L₂ (h₂ | ⟨q, hq, rfl⟩) heq
    · rw [he₁ h₁, he₁ h₂] at heq
      exact hQ.injOn_newEdge h₁.1 h₂.1 heq
    · rw [he₁ h₁, he₂ hq] at heq
      exact absurd (heq ▸ ⟨L₁, h₁, rfl⟩) (havoid (f q))
    · rw [he₂ hp, he₁ h₂] at heq
      exact absurd (heq ▸ ⟨L₂, h₂, rfl⟩) (havoid (f p))
    · rw [he₂ hp, he₂ hq] at heq
      exact hfresh ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ heq
  have hfinS : (sideSet P.G ℒ ℳ).Finite := hmainfin.union (hfinM.image f)
  obtain ⟨Q', hQ'⟩ := exists_heart hloc' hfine' hfinS hinj'
  -- Each member of `ℒ` outside `ℒ₁` has one owner.
  have hown : ∀ C, ∃ p : Hypergraph α β × Hypergraph α β, C ∈ ℒ → C ∉ mainSet P.G ℒ ℳ →
      p ∈ ℳ ∧ C.toHypergraph ≤ p.1 ∧ p.2 ≤ complementHypergraph P.G C := by
    intro C
    by_cases h : C ∈ ℒ ∧ C ∉ mainSet P.G ℒ ℳ
    · have : ∃ p ∈ ℳ, C.toHypergraph ≤ p.1 ∧ p.2 ≤ complementHypergraph P.G C := by
        by_contra hn
        exact h.2 ⟨h.1, hn⟩
      obtain ⟨p, hp⟩ := this
      exact ⟨p, fun _ _ ↦ hp⟩
    · exact ⟨(P.G.toHypergraph, P.G.toHypergraph), fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose own hown using hown
  let part : Hypergraph α β × Hypergraph α β → Set (RootedHypergraph α β) :=
    fun p ↦ {C ∈ ℒ | C ∉ mainSet P.G ℒ ℳ ∧ own C = p}
  let Ap : Hypergraph α β × Hypergraph α β → RootedHypergraph α β :=
    fun p ↦ heartPart Q (e '' part p) (f p)
  have hsubE : ∀ p, e '' part p ⊆ Q.G.edgeSet := by
    rintro p _ ⟨C, hC, rfl⟩
    rw [hQ.edgeSet_eq_image hfine]
    exact ⟨C, hC.1, rfl⟩
  have hApE : ∀ p, (Ap p).edgeSet = e '' part p := fun p ↦ inter_eq_left.mpr (hsubE p)
  have hApV : ∀ {p}, p ∈ ℳ → (Ap p).vertexSet ⊆ p.1.vertexSet := by
    rintro p hp v (h | ⟨_, ⟨C, hC, rfl⟩, hinc⟩)
    · exact (mem_sepRooted_rootSet.mp h).1
    · obtain ⟨C', hC', h₁, h₂⟩ := (hQ.inc_iff hfine).mp hinc
      have heq := hQ.injOn_newEdge hC' hC.1 h₁
      subst heq
      have hC₂ := hown C' hC.1 hC.2.1
      rw [hC.2.2] at hC₂
      exact hC₂.2.1.vertexSet_subset (C'.roots_subset v h₂)
  have hother : ∀ {p}, p ∈ ℳ → ∀ {C}, C ∈ ℒ → C ∉ part p → C.toHypergraph ≤ p.2 := by
    intro p hp C hC hn
    by_cases hm : C ∈ mainSet P.G ℒ ℳ
    · exact (hD.main_side hm hp).1
    · obtain ⟨h₁, h₂, -⟩ := hown C hC hm
      have hne : own C ≠ p := fun h ↦ hn ⟨hC, hm, h⟩
      exact h₂.trans (hD.cross _ h₁ p hp hne)
  let g₀ : Hypergraph α β × Hypergraph α β → β := fun p ↦ fresh (f p)
  let F : Set β := g₀ '' ℳ
  have hedge' : ∀ {g}, g ∈ Q'.G.edgeSet \ F ↔ ∃ C ∈ mainSet P.G ℒ ℳ, e C = g := by
    intro g
    rw [hQ'.edgeSet_eq_image hfine']
    constructor
    · rintro ⟨⟨L, hL | ⟨p, hp, rfl⟩, rfl⟩, h₂⟩
      · exact ⟨L, hL, (he₁ hL).symm⟩
      · exact absurd ⟨p, hp, (he₂ hp).symm⟩ h₂
    · rintro ⟨C, hC, rfl⟩
      refine ⟨⟨C, Or.inl hC, he₁ hC⟩, ?_⟩
      rintro ⟨p, -, h⟩
      exact havoid (f p) ⟨C, hC, h.symm⟩
  have hdelLe : (Q'.G.deleteEdges F).toHypergraph ≤ Q.G.toHypergraph := by
    refine ⟨?_, ?_, fun g hg ↦ ?_⟩
    · intro v hv
      have hv' : v ∈ Q'.G.vertexSet := hv
      rw [hQ'.vertexSet_eq] at hv'
      rw [hQ.vertexSet_eq]
      exact SideData.core_subset hv'
    · intro g hg
      obtain ⟨C, hC, rfl⟩ := hedge'.mp hg
      rw [hQ.edgeSet_eq_image hfine]
      exact ⟨C, hC.1, rfl⟩
    · obtain ⟨C, hC, rfl⟩ := hedge'.mp hg
      have h₁ : (Q'.G.deleteEdges F).ends (e C) = Q'.G.ends (e C) := by
        ext v
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hg.2⟩⟩
      have hC' : C ∈ sideSet P.G ℒ ℳ := Or.inl hC
      rw [h₁, hQ.ends_newEdge hC.1, ← he₁ hC, hQ'.ends_newEdge hC']
  have hcoreV : (Q'.G.deleteEdges F).vertexSet =
      (rootedLocationCore Q.G (Ap '' ℳ)).vertexSet := by
    change Q'.G.vertexSet = _
    rw [hQ'.vertexSet_eq]
    ext v
    rw [mem_core_iff, mem_core_iff]
    constructor
    · rintro ⟨hvG, hall⟩
      have hvc : v ∈ (rootedLocationCore P.G ℒ).vertexSet :=
        SideData.core_subset (mem_core_iff.mpr ⟨hvG, hall⟩)
      refine ⟨by rw [hQ.vertexSet_eq]; exact hvc, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ hv
      exact hall (f p) (Or.inr ⟨p, hp, rfl⟩) (hApV hp hv)
    · rintro ⟨hvQ, hall⟩
      rw [hQ.vertexSet_eq] at hvQ
      obtain ⟨hvG, hrt⟩ := mem_core_iff.mp hvQ
      refine ⟨hvG, ?_⟩
      rintro L (hL | ⟨p, hp, rfl⟩) hvL
      · exact hrt L hL.1 hvL
      · obtain ⟨C, hC, hvC⟩ := hfine.1 v hvG
        have hvr := hrt C hC hvC
        by_cases hCp : C ∈ part p
        · refine hall (Ap p) ⟨p, hp, rfl⟩ (Or.inr ⟨e C, ⟨C, hCp, rfl⟩, ?_⟩)
          exact (hQ.inc_iff hfine).mpr ⟨C, hC, rfl, hvr⟩
        · exact mem_sepRooted_rootSet.mpr ⟨hvL,
            (hother hp hC hCp).vertexSet_subset hvC⟩
  have hcoreE : (Q'.G.deleteEdges F).edgeSet =
      (rootedLocationCore Q.G (Ap '' ℳ)).edgeSet := by
    ext g
    rw [mem_core_edgeSet]
    change g ∈ Q'.G.edgeSet \ F ↔ _
    rw [hedge', hQ.edgeSet_eq_image hfine]
    constructor
    · rintro ⟨C, hC, rfl⟩
      refine ⟨⟨C, hC.1, rfl⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩ hg
      rw [hApE] at hg
      obtain ⟨C', hC', heq⟩ := hg
      have := hQ.injOn_newEdge hC'.1 hC.1 heq
      subst this
      exact hC'.2.1 hC
    · rintro ⟨⟨C, hC, rfl⟩, hall⟩
      refine ⟨C, ⟨hC, ?_⟩, rfl⟩
      intro hex
      have hm : C ∉ mainSet P.G ℒ ℳ := fun h ↦ h.2 hex
      have hp := (hown C hC hm).1
      refine hall _ ⟨own C, hp, rfl⟩ ?_
      rw [hApE]
      exact ⟨C, ⟨hC, hm, rfl⟩, rfl⟩
  refine ⟨Q',e',F,hQ',?_,?_,Set.ncard_image_le hfinM,hdelLe,?_,?_,?_⟩
  · intro g hg
    obtain ⟨C,hC,rfl⟩ := hedge'.mp hg
    exact ⟨C,hC.1,Or.inl hC,rfl,he₁ hC⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hQ'.dom_eq_image hfine']
    exact ⟨f p, Or.inr ⟨p, hp, rfl⟩, he₂ hp⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [Patchwork.restrict_dom hdelLe]
      ext g
      change g ∈ Q'.dom \ F ↔ _
      rw [hQ'.dom_eq_image hfine', hQ.dom_eq_image hfine, ← hQ'.edgeSet_eq_image hfine',
        hedge']
      constructor
      · rintro ⟨C, hC, rfl⟩
        exact ⟨⟨C, hC.1, rfl⟩, hedge'.mpr ⟨C, hC, rfl⟩⟩
      · exact fun h ↦ hedge'.mp h.2
    · intro g hg
      have hg' : g ∈ Q'.G.edgeSet \ F := by
        rw [Patchwork.restrict_dom hdelLe] at hg
        exact hg.2
      obtain ⟨C, hC, rfl⟩ := hedge'.mp hg'
      have hC' : C ∈ sideSet P.G ℒ ℳ := Or.inl hC
      change Q'.μ (e C) = Q.μ (e C)
      rw [hQ.μ_newEdge hC.1, ← he₁ hC, hQ'.μ_newEdge hC']
    · intro g hg
      obtain ⟨C, hC, rfl⟩ := hedge'.mp hg
      have hC' : C ∈ sideSet P.G ℒ ℳ := Or.inl hC
      rw [Patchwork.restrict_Δ hdelLe hg]
      change Q'.Δ (e C) = Q.Δ (e C)
      rw [hQ.Δ_newEdge hC.1, ← he₁ hC, hQ'.Δ_newEdge hC']
  · intro g hg hn v hv hi
    have hr : g ∉ (rootedLocationCore Q.G (Ap '' ℳ)).edgeSet := by
      rw [← hcoreE]
      exact hn
    rw [mem_core_edgeSet] at hr
    have hv' : v ∈ (rootedLocationCore Q.G (Ap '' ℳ)).vertexSet := by
      rw [← hcoreV]
      exact hv
    by_contra hf
    apply hr
    refine ⟨hg,?_⟩
    rintro _ ⟨p,hp,rfl⟩ hg'
    apply hf
    refine ⟨p,hp,mem_sepRooted_rootSet.mp ?_⟩
    apply (mem_core_iff.mp hv').2 (Ap p) ⟨p,hp,rfl⟩
    exact Or.inr ⟨g,by rw [← hApE]; exact hg',hi⟩
  · rintro _ ⟨p, hp, rfl⟩ v hv
    have hL : f p ∈ sideSet P.G ℒ ℳ := Or.inr ⟨p, hp, rfl⟩
    change v ∈ Q'.G.ends (g₀ p) at hv
    rw [show g₀ p = e' (f p) from (he₂ hp).symm, hQ'.ends_newEdge hL] at hv
    exact ⟨p,hp,mem_sepRooted_rootSet.mp hv⟩

#print axioms side_heart

end Marked

end Halls

end
end SCG.GMT
