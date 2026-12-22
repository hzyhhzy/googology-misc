import GM.MarkedRate
import GM.HallSplit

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

-- Adapted from GraphMinor/GM20/Section4f.lean (simulated_of_starStep).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem dropStar {Ω Ω₁ : Type*} [Preorder Ω] [Preorder Ω₁] {Q Q' : Patchwork Ω α β}
    {S S' : Patchwork Ω₁ α β} (hS : StarStep Q S) (hS' : StarStep Q' S') {ηv : α → Set α}
    {ηe : β → β} (hη : IsRealizableExpansion S S' ηv ηe)
    (rem : Q'.IsRemovable)
    (hE : ∀ e ∈ Q.G.edgeSet, ηe e ∈ Q'.G.edgeSet)
    (hφ : ∀ e ∈ Q.G.edgeSet, Q.φ e ≤ Q'.φ (ηe e)) : Simulated Q Q' := by
  classical
  obtain ⟨hex, H, hH, hcomp⟩ := hη
  have hle := hS.compl.le
  have hle' := hS'.compl.le
  have hdom : Q.dom = S.dom ∩ Q.G.edgeSet := hS.restr.dom_eq.trans (Patchwork.restrict_dom hle)
  have hdom' : Q'.dom = S'.dom ∩ Q'.G.edgeSet := hS'.restr.dom_eq.trans (Patchwork.restrict_dom hle')
  have hμ : ∀ e ∈ Q.dom, Q.μ e = S.μ e := fun e he ↦ hS.restr.μ_eq (hS.restr.dom_eq ▸ he)
  have hμ' : ∀ e ∈ Q'.dom, Q'.μ e = S'.μ e := fun e he ↦ hS'.restr.μ_eq (hS'.restr.dom_eq ▸ he)
  have hΔ : ∀ e ∈ Q.G.edgeSet, Q.Δ e = S.Δ e := fun e he ↦
    (hS.restr.Δ_eq he).trans (Patchwork.restrict_Δ hle he)
  have hΔ' : ∀ e ∈ Q'.G.edgeSet, Q'.Δ e = S'.Δ e := fun e he ↦
    (hS'.restr.Δ_eq he).trans (Patchwork.restrict_Δ hle' he)
  have hsub : Q.G.edgeSet ⊆ S.G.edgeSet := hle.edgeSet_subset
  have hsub' : Q'.G.edgeSet ⊆ S'.G.edgeSet := hle'.edgeSet_subset
  have hinc : ∀ {e x}, e ∈ Q.G.edgeSet → (Q.G.Inc e x ↔ S.G.Inc e x) := fun he ↦
    inc_iff_of_le hle he
  have hinc' : ∀ {e x}, e ∈ Q'.G.edgeSet → (Q'.G.Inc e x ↔ S'.G.Inc e x) := fun he ↦
    inc_iff_of_le hle' he
  have hrl : Q.G.roots = S.G.roots := hS.roots_eq
  have hrl' : Q'.G.roots = S'.G.roots := hS'.roots_eq
  -- The new vertices of a term of a march of an edge of `Q` lie in `V(Q')`.
  have hμV : ∀ e ∈ Q.dom, ∀ y ∈ S'.μ (ηe e), y ∈ Q'.G.vertexSet := by
    intro e he y hy
    have heE : e ∈ Q.G.edgeSet := Q.dom_subset he
    have hd : ηe e ∈ S'.dom := (hex.mem_dom_iff e (hsub heE)).mp (hdom ▸ he).1
    have h₁ : y ∈ {x | x ∈ S'.μ (ηe e)} := hy
    rw [S'.μ_set _ hd] at h₁
    exact Q'.G.vertex_mem_of_inc ((hinc' (hE e heE)).mpr h₁)
  have hrootV : ∀ (i : ℕ) (hi' : i < S'.G.roots.length), S'.G.roots[i] ∈ Q'.G.vertexSet := by
    intro i hi'
    have hm : ∀ r : List α, r = S'.G.roots → S'.G.roots[i] ∈ r := fun r hr ↦ by
      rw [hr]
      exact List.getElem_mem hi'
    exact Q'.G.roots_subset _ (hm _ hrl')
  -- This is (2) of the paper.
  have hne : ∀ v ∈ Q.G.vertexSet, (ηv v ∩ Q'.G.vertexSet).Nonempty := by
    intro v hv
    have hvS : v ∈ S.G.vertexSet := hle.vertexSet_subset hv
    by_cases hr : v ∈ Q.G.roots
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi₁ : i < S.G.roots.length := hrl ▸ hi
      have hi₂ : i < S'.G.roots.length := hex.roots_length ▸ hi₁
      have h₁ := hex.roots_mem i hi₁ hi₂
      simp only [hrl] at h₁ ⊢
      exact ⟨_, h₁, hrootV i hi₂⟩
    · obtain ⟨e, he, hinc₁⟩ := hS.active v hvS
      have heQ : e ∈ Q.G.edgeSet := by
        by_contra hn
        exact hr (hS.compl.inc_diff_mem hv ⟨S.dom_subset he, hn⟩ hinc₁)
      have hdQ : e ∈ Q.dom := hdom ▸ ⟨he, heQ⟩
      have hm : v ∈ S.μ e := by
        have : v ∈ S.G.ends e := hinc₁
        rw [← S.μ_set e he] at this
        exact this
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have hi₂ : i < (S'.μ (ηe e)).length := hex.μ_length e he ▸ hi
      exact ⟨_, hex.μ_mem e he i hi hi₂, hμV e hdQ _ (List.getElem_mem hi₂)⟩
  have hdomiff : ∀ e ∈ Q.G.edgeSet, e ∈ Q.dom ↔ e ∈ S.dom := fun e he ↦ by
    rw [hdom]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, he⟩⟩
  have hdomiff' : ∀ e ∈ Q'.G.edgeSet, e ∈ Q'.dom ↔ e ∈ S'.dom := fun e he ↦ by
    rw [hdom']
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, he⟩⟩
  have hexp : IsExpansion Q Q' (fun v ↦ ηv v ∩ Q'.G.vertexSet) ηe := by
    refine
    { vertex_nonempty := hne
      vertex_subset := fun v _ ↦ inter_subset_right
      edge_mem := fun e he ↦ hE e he
      vertex_disjoint := fun v₁ h₁ v₂ h₂ hne' ↦
        (hex.vertex_disjoint v₁ (hle.vertexSet_subset h₁) v₂ (hle.vertexSet_subset h₂) hne').mono
          inter_subset_left inter_subset_left
      edge_injOn := hex.edge_injOn.mono hsub
      mem_dom_iff := fun e he ↦ ?_
      ends_nonempty := fun e he hd x hx ↦ ?_
      μ_length := fun e he ↦ ?_
      μ_mem := fun e he i hi hi' ↦ ?_
      roots_length := ?_
      roots_mem := fun i hi hi' ↦ ?_
      maps_Δ := fun e he ↦ ?_
      φ_le := hφ }
    · rw [hdomiff e he, hdomiff' _ (hE e he)]
      exact hex.mem_dom_iff e (hsub he)
    · have hη' := hE e he
      obtain ⟨y, hy, hyinc⟩ := hex.ends_nonempty e (hsub he) (fun h ↦ hd ((hdomiff e he).mpr h)) x
        ((hinc he).mp hx)
      have h₁ := (hinc' hη').mpr hyinc
      exact ⟨y, ⟨hy, Q'.G.vertex_mem_of_inc h₁⟩, h₁⟩
    · have heE := Q.dom_subset he
      have hdS := (hdomiff e heE).mp he
      have hd' : ηe e ∈ Q'.dom :=
        (hdomiff' _ (hE e heE)).mpr ((hex.mem_dom_iff e (hsub heE)).mp hdS)
      rw [hμ e he, hμ' _ hd']
      exact hex.μ_length e hdS
    · have heE := Q.dom_subset he
      have hdS := (hdomiff e heE).mp he
      have hd' : ηe e ∈ Q'.dom :=
        (hdomiff' _ (hE e heE)).mpr ((hex.mem_dom_iff e (hsub heE)).mp hdS)
      simp only [hμ e he, hμ' _ hd'] at hi hi' ⊢
      exact ⟨hex.μ_mem e hdS i hi hi', hμV e he _ (List.getElem_mem hi')⟩
    · rw [hrl, hrl']
      exact hex.roots_length
    · simp only [hrl, hrl'] at hi hi' ⊢
      exact ⟨hex.roots_mem i hi hi', hrootV i hi'⟩
    · have heE := Q.dom_subset he
      have hdS := (hdomiff e heE).mp he
      have hηE := hE e heE
      have hd' : ηe e ∈ Q'.dom :=
        (hdomiff' _ hηE).mpr ((hex.mem_dom_iff e (hsub heE)).mp hdS)
      rw [hμ e he, hμ' _ hd', hΔ e heE, hΔ' _ hηE]
      exact hex.maps_Δ e hdS
  obtain ⟨δ, hδ, hHeq⟩ := id hH
  -- A kept target edge may come from a discarded source edge.
  -- In that case put the edgeless grouping at it.
  let D := fun e => if e ∈ ηe '' S.G.edgeSet then emptySubgraph (Q'.G.ends e) else δ e
  let H₂ := realizationOf (Q'.deleteEdges (ηe '' Q.G.edgeSet)).G.toHypergraph D
  have hH₂ : (Q'.deleteEdges (ηe '' Q.G.edgeSet)).IsRealization H₂ := by
    refine ⟨D, fun e' he' ↦ ?_, rfl⟩
    change D e' ∈ Q'.Δ e'
    by_cases i : e' ∈ ηe '' S.G.edgeSet
    · rw [show D e' = _ from ite_eq_left i]
      exact rem e' he'.1
    rw [show D e' = δ e' from ite_eq_right i,hΔ' e' he'.1]
    exact hδ e' ⟨hsub' he'.1,i⟩
  have hvH₂ : H₂.verts = Q'.G.vertexSet := hH₂.verts_eq
  have hδverts : ∀ e' ∈ S'.G.edgeSet \ ηe '' S.G.edgeSet, (δ e').verts = S'.G.ends e' := fun e' he' ↦
    ((S'.Δ e').verts_eq _ (hδ e' he')).trans (S'.Δ_verts e' he'.1)
  have hH₂le : ∀ a b, H₂.Adj a b → H.Adj a b := by
    intro a b hab
    obtain ⟨e', he', hadj⟩ := realizationOf_adj.mp hab
    rw [hHeq]
    change (D e').Adj a b at hadj
    unfold D at hadj
    split at hadj
    · exact (not_emptySubgraph_adj hadj).elim
    rename_i g
    exact realizationOf_adj.mpr ⟨e', ⟨hsub' he'.1,g⟩, hadj⟩
  refine ⟨fun v ↦ ηv v ∩ Q'.G.vertexSet, ηe, hexp, H₂, hH₂, fun v hv ↦ ?_⟩
  have hvS := hle.vertexSet_subset hv
  obtain ⟨D₀, hD₀, hDv⟩ := hcomp v hvS
  have hclosed : ∀ x y, x ∈ ηv v → H.Adj x y → y ∈ ηv v := by
    intro x y hx hxy
    obtain ⟨D₁, hD₁, hx₁, hy₁⟩ := sameComponent_iff_connectedIn.mp (sameComponent_of_adj hxy)
    have heq := hD₁.eq_of_mem hD₀ hx₁ (hDv ▸ hx)
    rw [← hDv, ← heq]
    exact hy₁
  rw [exists_isComponent_verts_eq_iff (hne v hv) (by rw [hvH₂]; exact inter_subset_right)]
  refine ⟨fun a ha b hab ↦ ⟨hclosed a b ha.1 (hH₂le a b hab), ?_⟩, fun a ha b hb ↦ ?_⟩
  · have := H₂.edge_vert hab.symm
    rwa [hvH₂] at this
  · refine sameComponent_of_sides (H₁ := H) (W := Q'.G.vertexSet) (C := ηv v)
      (V₃ := {x | ∃ e ∈ S'.G.edgeSet \ Q'.G.edgeSet, S'.G.Inc e x}) hvH₂.ge ?_ hclosed ?_ ha.2 ha.1
      hb.2 (sameComponent_iff_connectedIn.mpr ⟨D₀, hD₀, hDv ▸ ha.1, hDv ▸ hb.1⟩)
    · intro x y hxy
      rw [hHeq] at hxy
      obtain ⟨e', he', hadj⟩ := realizationOf_adj.mp hxy
      have hx : x ∈ S'.G.ends e' := hδverts e' he' ▸ (δ e').edge_vert hadj
      have hy : y ∈ S'.G.ends e' := hδverts e' he' ▸ (δ e').edge_vert hadj.symm
      by_cases heQ : e' ∈ Q'.G.edgeSet
      · refine Or.inl ⟨Q'.G.vertex_mem_of_inc ((hinc' heQ).mpr hx),
          Q'.G.vertex_mem_of_inc ((hinc' heQ).mpr hy), realizationOf_adj.mpr ⟨e', ⟨heQ, ?_⟩, ?_⟩⟩
        case refine_2 =>
          rwa [show D e' = δ e' from ite_eq_right he'.2]
        rintro ⟨e, he, rfl⟩
        exact he'.2 ⟨e, hsub he, rfl⟩
      · exact Or.inr ⟨⟨e', ⟨he'.1, heQ⟩, hx⟩, ⟨e', ⟨he'.1, heQ⟩, hy⟩⟩
    · -- Both vertices are roots of `Q'` in `η(v)`, and an expansion gives `η(v)` one root.
      have hroot : ∀ x ∈ ηv v, x ∈ Q'.G.vertexSet →
          (∃ e ∈ S'.G.edgeSet \ Q'.G.edgeSet, S'.G.Inc e x) →
          ∃ (i : ℕ) (hi : i < S'.G.roots.length) (hi₀ : i < S.G.roots.length),
            S'.G.roots[i] = x ∧ S.G.roots[i] = v := by
        rintro x hx hxV ⟨e, he, hinc₁⟩
        have hm : x ∈ Q'.G.roots := hS'.compl.inc_diff_mem hxV he hinc₁
        rw [hrl'] at hm
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi₀ : i < S.G.roots.length := hex.roots_length ▸ hi
        refine ⟨i, hi, hi₀, rfl, ?_⟩
        by_contra hnv
        have hrV : S.G.roots[i] ∈ S.G.vertexSet := S.G.roots_subset _ (List.getElem_mem hi₀)
        exact Set.disjoint_left.mp (hex.vertex_disjoint _ hrV v hvS hnv)
          (hex.roots_mem i hi₀ hi) hx
      intro x hx y hy hxW hyW hx₃ hy₃
      obtain ⟨i, hi, hi₀, rfl, h₁⟩ := hroot x hx hxW hx₃
      obtain ⟨j, hj, hj₀, rfl, h₂⟩ := hroot y hy hyW hy₃
      have hij : i = j := (S.G.roots_nodup.getElem_inj_iff).mp (h₁.trans h₂.symm)
      subst hij
      rfl

#print axioms dropStar

end Marked

end Halls

end
end SCG.GMT
