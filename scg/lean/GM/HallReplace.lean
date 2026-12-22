import GM.HallSplit
import GraphMinor.GM20.Section4h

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

-- Adapted from GraphMinor/GM20/Section4b.lean (theorem_4_6_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem extraEdge {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (h₂ : ∀ P₂ ∈ 𝓕₂, ∃ f ∈ P₂.G.edgeSet, P₂.deleteEdges {f} ∈ GM20.completions Unit 𝓕₁ ∧
      ∀ v, P₂.G.Inc f v → v ∈ P₂.G.roots) : Steady b0 𝓕₂ := by
  refine ⟨theorem_4_6_proof h.static h₂,?_⟩
  intro j B Ω I _ _ Y D y G u c
  obtain ⟨k,hk⟩ := h.static.exists_roots_le
  let p i := ∃ s, D.on s i
  let Q (i : Subtype p) := G i.val
  apply Paid.fromCut p _ (fun s i d => ⟨s,d⟩)
  choose P hP hPQ using fun i : Subtype p => c i.property.choose i.val i.property.choose_spec
  choose f hf hdel hends using fun n ↦ h₂ (P n) (hP n)
  -- Each `Q n \ f n` is a completion of a member of `𝓕₁`.
  have hcompl : ∀ n, ∃ P₁ ∈ 𝓕₁, IsCompletionOf P₁ ((Q n).deleteEdges {f n}) := by
    intro n
    obtain ⟨P₁, hP₁, hc⟩ := hdel n
    exact ⟨P₁, hP₁, hc.trans ((hPQ n).deleteEdges _)⟩
  have hbase : ∀ n, SameBase (P n) (Q n) := fun n ↦ (hPQ n).sameBase
  have hrb : ∀ n, (Q n).G.roots.length ≤ k := by
    intro n
    obtain ⟨P₁, hP₁, hc⟩ := hcompl n
    have := hk P₁ hP₁
    have hr : ((Q n).deleteEdges {f n}).G.roots = P₁.G.roots := congrArg (·.roots) hc.G_eq
    change (Q n).G.roots.length ≤ k
    have hr' : (Q n).G.roots = P₁.G.roots := hr
    rwa [hr']
  have hG : ∀ n, (Q n).G = (P n).G := fun n ↦ (hPQ n).G_eq
  let L (i : Subtype p) := (Q i).deleteEdges {f i}
  have d : Paid b0 (D.cut p) (Grove.sim L) := by
    refine h.pay y L ?_ (fun _ i _ => hcompl i)
    intro s i a e b
    exact u s i.val a e b.1
  have v := (Paid.finite y.vis (allOf B (EdgeCode k)) Eq (fun _ => rfl)).product y
  refine (d.product v).rename (f := fun i => (i,edgeCode k (Q i).G.roots (Q i) (f i),
    (Q i).φ (f i))) ?_ ?_
  · intro s i a
    have m : f i ∈ (Q i).G.edgeSet := hG i ▸ hf i
    exact ⟨a,trivial,u s i.val a _ m⟩
  rintro s i j _ _ ⟨g,e,l⟩
  exact simulated_add_edge (Q := Q i) (Q' := Q j) (k := k) (f := f i) (f' := f j)
    (hG i ▸ hf i) (hG j ▸ hf j) (hrb _) (hrb _) (hG i ▸ hends i) (hG j ▸ hends j) e l g

-- Adapted from GraphMinor/GM20/Section4g.lean (theorem_4_12_proof).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem replace {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) (k : ℕ)
    (h₂ : ∀ P₂ ∈ 𝓕₂, ∃ f ∈ P₂.dom, (P₂.G.ends f).ncard ≤ k ∧ ∃ P₁ ∈ 𝓕₁,
      ∃ (A : RootedHypergraph α β) (hA : IsComplemented P₁.G A),
        P₂.G.deleteEdges {f} = complement P₁.G A hA ∧ A.roots = P₂.μ f ∧
        IsCompletionOf (P₁.restrict (P₂.G.deleteEdges {f})) (P₂.deleteEdges {f})) :
    Steady b0 𝓕₂ := by
  classical
  obtain ⟨K, hK⟩ := h.static.exists_roots_le
  -- `𝓕₃`: members of `𝓕₁` with other roots, at most `K + k` of them. Well-behaved by (4.5).
  have h₃ := roots h ha (K + k)
  set 𝓕₃ : Set (UnlabeledPatchwork α β) :=
    {P₂ | P₂.G.roots.length ≤ K + k ∧ ∃ P₁ ∈ 𝓕₁, SameBase P₁ P₂} with h𝓕₃
  have ha₃ : ∀ P ∈ 𝓕₃, IsActive P := by
    rintro P ⟨-, P₁, hP₁, hb⟩ v hv
    obtain ⟨e, he, hinc⟩ := ha P₁ hP₁ v (hb.vertexSet_eq ▸ hv)
    refine ⟨e, hb.dom_eq ▸ he, ?_⟩
    rw [hb.inc_eq]
    exact hinc
  -- `𝓕₄`: the complemented parts of members of `𝓕₃`. Well-behaved by (4.11).
  have h₄ := star h₃ ha₃
  set 𝓕₄ : Set (UnlabeledPatchwork α β) := {P₂ | ∃ P₁ ∈ 𝓕₃, IsComplemented P₁.G P₂.G ∧
    P₂.G.roots = P₁.G.roots ∧ IsCompletionOf (P₁.restrict P₂.G) P₂} with h𝓕₄
  -- `𝓕₅`: one edge added to a member of `𝓕₄` by (4.6), with the active members kept.
  let 𝓕₅ : Set (UnlabeledPatchwork α β) :=
    {P | (∃ f ∈ P.G.edgeSet, P.deleteEdges {f} ∈ GM20.completions Unit 𝓕₄ ∧
      ∀ v, P.G.Inc f v → v ∈ P.G.roots) ∧ IsActive P}
  have h₅ : Steady b0 𝓕₅ :=
    (extraEdge h₄ (𝓕₂ := {P | ∃ f ∈ P.G.edgeSet, P.deleteEdges {f} ∈ GM20.completions Unit 𝓕₄ ∧
      ∀ v, P.G.Inc f v → v ∈ P.G.roots}) fun _ hP ↦ hP).mono fun _ hP ↦ hP.1
  -- `𝓕₂` lies in the set of members of `𝓕₅` with other roots, at most `K` of them, which is
  -- well-behaved by (4.5).
  refine (roots h₅ (fun _ hP ↦ hP.2) K).mono ?_
  intro P₂ hP₂
  obtain ⟨f, hf, hk, P₁, hP₁, A, hA, heq, hroots, hres⟩ := h₂ P₂ hP₂
  have hfE : f ∈ P₂.G.edgeSet := P₂.dom_subset hf
  have hG : P₂.G.roots = P₁.G.roots := congrArg (·.roots) heq
  have hV : P₂.G.vertexSet = (P₁.G.vertexSet \ A.vertexSet) ∪ A.rootSet :=
    congrArg (·.vertexSet) heq
  have hE : P₂.G.edgeSet \ {f} = P₁.G.edgeSet \ A.edgeSet := congrArg (·.edgeSet) heq
  have hInc : ∀ e v, (P₂.G.Inc e v ∧ e ∉ ({f} : Set β)) ↔
      (e ∈ P₁.G.edgeSet \ A.edgeSet ∧ P₁.G.Inc e v) := fun e v ↦ by
    have := congrArg (·.Inc) heq
    exact Iff.of_eq (congrFun (congrFun this e) v)
  have hAμ : A.rootSet = {x | x ∈ P₂.μ f} := by
    rw [← hroots]
    rfl
  have hμf : {x | x ∈ P₂.μ f} = P₂.G.ends f := P₂.μ_set f hf
  -- The roots `r`: the roots of `P₂`, followed by the terms of `μ₂(f)` that are not roots.
  let r : List α := P₂.G.roots ++ marchSlash (P₂.μ f) {x | x ∈ P₂.G.roots}
  have hrn : r.Nodup := by
    refine List.Nodup.append P₂.G.roots_nodup (nodup_marchSlash (P₂.μ_nodup f hf) _) ?_
    intro x hx hx'
    exact (mem_marchSlash.mp hx').2 hx
  have hrμ : ∀ x ∈ P₂.μ f, x ∈ r := fun x hx ↦ by
    by_cases hxr : x ∈ P₂.G.roots
    · exact List.mem_append_left _ hxr
    · exact List.mem_append_right _ (mem_marchSlash.mpr ⟨hx, hxr⟩)
  have hrs₂ : ∀ x ∈ r, x ∈ P₂.G.vertexSet := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact P₂.G.roots_subset x hx
    · have h₁ : x ∈ {x | x ∈ P₂.μ f} := (mem_marchSlash.mp hx).1
      rw [hμf] at h₁
      exact P₂.G.vertex_mem_of_inc h₁
  have hrs₁ : ∀ x ∈ r, x ∈ P₁.G.vertexSet := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · exact P₁.G.roots_subset x (hG ▸ hx)
    · have h₁ : x ∈ A.rootSet := hAμ ▸ (mem_marchSlash.mp hx).1
      exact hA.le.vertexSet_subset (A.roots_subset x h₁)
  have hlen : P₂.G.roots.length ≤ K := hG ▸ hK P₁ hP₁
  have hrlen : r.length ≤ K + k := by
    have h₁ : (marchSlash (P₂.μ f) {x | x ∈ P₂.G.roots}).length ≤ (P₂.μ f).length :=
      List.length_filter_le _ _
    have h₂ : (P₂.μ f).length ≤ k := by
      rw [← ncard_march (P₂.μ_nodup f hf), hμf]
      exact hk
    simp only [r, List.length_append]
    omega
  let P₅ := P₂.reroot r hrn hrs₂
  let P₃ := P₁.reroot r hrn hrs₁
  have hP₃ : P₃ ∈ 𝓕₃ := ⟨hrlen, P₁, hP₁, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hle : (P₂.G.deleteEdges {f}).toHypergraph ≤ P₁.G.toHypergraph := by
    rw [heq]
    exact complement_le hA
  -- "`((G₁⁻, μ₂(f)), μ₁, Δ₁) ∈ 𝓕₃`, and so `P₂ \ f ∈ 𝓕₄`", with the roots `r`.
  have hP₄ : P₅.deleteEdges {f} ∈ 𝓕₄ := by
    refine ⟨P₃, hP₃, ⟨hle, fun _ _ hv ↦ hv, ?_⟩, rfl, ?_⟩
    · intro v e hv he hinc
      have heA : e ∈ A.edgeSet := by
        by_contra heA
        have : e ∈ P₂.G.edgeSet \ {f} := hE ▸ ⟨he.1, heA⟩
        exact he.2 this
      have hvA : v ∈ A.vertexSet := A.vertex_mem_of_inc ((GM10.inc_iff_of_le hA.le heA).mpr hinc)
      have hv' : v ∈ P₂.G.vertexSet := hv
      rw [hV] at hv'
      rcases hv' with hv' | hv'
      · exact absurd hvA hv'.2
      · rw [hAμ] at hv'
        exact hrμ v hv'
    · exact
      { G_eq := rfl
        dom_eq := hres.dom_eq
        μ_eq := hres.μ_eq
        Δ_eq := hres.Δ_eq }
  have hends : ∀ v, P₅.G.Inc f v → v ∈ P₅.G.roots := fun v hv ↦ by
    have hm : v ∈ {x | x ∈ P₂.μ f} := by
      rw [hμf]
      exact hv
    exact hrμ v hm
  -- `P₂` is active, since `P₁` is.
  have hact : IsActive P₅ := by
    intro v hv
    have hv' : v ∈ P₂.G.vertexSet := hv
    rw [hV] at hv'
    rcases hv' with hv' | hv'
    · obtain ⟨e, he, hinc⟩ := ha P₁ hP₁ v hv'.1
      have heA : e ∉ A.edgeSet := fun heA ↦
        hv'.2 (A.vertex_mem_of_inc ((GM10.inc_iff_of_le hA.le heA).mpr hinc))
      have h₂ := (hInc e v).mpr ⟨⟨P₁.dom_subset he, heA⟩, hinc⟩
      have hdom : e ∈ (P₂.deleteEdges {f}).dom := by
        rw [hres.dom_eq, Patchwork.restrict_dom hle]
        exact ⟨he, ⟨P₂.G.edge_mem_of_inc h₂.1, h₂.2⟩⟩
      exact ⟨e, hdom.1, h₂.1⟩
    · rw [hAμ, hμf] at hv'
      exact ⟨f, hf, hv'⟩
  -- "and therefore `P₂ ∈ 𝓕₅`", with the roots `r`; then (4.5) restores the roots of `P₂`.
  refine ⟨hlen, P₅, ⟨⟨f, hfE, ⟨_, hP₄, IsCompletionOf.refl _⟩, hends⟩, hact⟩, ?_⟩
  exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

-- Adapted from GraphMinor/GM20/Section4h.lean (wellBehaved_replaceSet).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem replaceMany {𝓕₁ : Set (UnlabeledPatchwork α β)} (h : Steady b0 𝓕₁)
    (ha : ∀ P ∈ 𝓕₁, IsActive P) (k : ℕ) : ∀ w, Steady b0 (replaceSet 𝓕₁ k w)
  | 0 => h.completions.mono (replaceSet_zero_subset 𝓕₁ k)
  | w + 1 => by
    have ih := replaceMany h ha k w
    exact (ih.unite (replace (ih.mono inter_subset_left) (fun _ hP ↦ hP.2) k
      (𝓕₂ := replaceOne (replaceSet 𝓕₁ k w ∩ {P | IsActive P}) k) fun _ hP ↦ hP)).mono
      (replaceSet_succ_subset ha k w)

#print axioms extraEdge
#print axioms replaceMany
end Steady

end Halls

end
end SCG.GMT
