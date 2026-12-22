import GM.Linked
import GraphMinor.Thomas.RootedTree

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper
namespace Grove
variable {I : Type} {ι : I → Type} {r j k : ℕ}
  {T : ∀ i, RootedTree (ι i)} {rank : ∀ i, ι i → ℕ}
open GraphMinor.GM18
variable {α β Ω : Type} [Preorder Ω] {P : Frame j}
  {D : Family P I} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β}
-- Adapted from GraphMinor/GM18/Section6Stars.lean (private tree orientation lemmas).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
open SimpleGraph
private noncomputable def treeRootOfIsTree {ι : Type*} {K : SimpleGraph ι}
    (hK : K.IsTree) : ι :=
  hK.connected.nonempty.some

private noncomputable def parentOfIsTree {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) (u : ι) : ι :=
  if u = treeRootOfIsTree hK then treeRootOfIsTree hK
  else (Thomas.treePath hK u (treeRootOfIsTree hK)).getVert 1

private theorem treePath_eq_cons_parentOfIsTree {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) {u : ι} (hu : u ≠ treeRootOfIsTree hK) :
    ∃ (hadj : K.Adj u (parentOfIsTree hK u)),
      Thomas.treePath hK u (treeRootOfIsTree hK) =
        Walk.cons hadj (Thomas.treePath hK (parentOfIsTree hK u) (treeRootOfIsTree hK)) := by
  generalize hp : Thomas.treePath hK u (treeRootOfIsTree hK) = p
  cases p with
  | nil => exact (hu rfl).elim
  | @cons _ v _ hadj q =>
    have hpar : parentOfIsTree hK u = v := by
      unfold parentOfIsTree
      rw [ite_eq_right hu, hp, Walk.getVert_cons_succ, Walk.getVert_zero]
    subst hpar
    refine ⟨hadj, ?_⟩
    have hpath : (Walk.cons hadj q).IsPath :=
      hp ▸ Thomas.treePath_isPath hK u (treeRootOfIsTree hK)
    have hq_path : q.IsPath := hpath.of_cons
    rw [Thomas.eq_treePath hK q hq_path]

private theorem treeDist_parentOfIsTree {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) {u : ι} (hu : u ≠ treeRootOfIsTree hK) :
    Thomas.treeDist hK (parentOfIsTree hK u) (treeRootOfIsTree hK) + 1 =
      Thomas.treeDist hK u (treeRootOfIsTree hK) := by
  obtain ⟨hadj, heq⟩ := treePath_eq_cons_parentOfIsTree hK hu
  unfold Thomas.treeDist
  rw [heq, Walk.length_cons]

private theorem iterate_parentOfIsTree_treeDist {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) (u : ι) :
    (parentOfIsTree hK)^[Thomas.treeDist hK u (treeRootOfIsTree hK)] u =
      treeRootOfIsTree hK := by
  generalize hd : Thomas.treeDist hK u (treeRootOfIsTree hK) = d
  induction d generalizing u with
  | zero =>
    by_contra hne
    exact absurd hd (ne_of_gt (Thomas.treeDist_pos_of_ne hK hne))
  | succ d ih =>
    have hu : u ≠ treeRootOfIsTree hK := by
      rintro rfl
      rw [Thomas.treeDist_self] at hd
      exact Nat.noConfusion hd
    have hpar_d : Thomas.treeDist hK (parentOfIsTree hK u) (treeRootOfIsTree hK) = d := by
      have := treeDist_parentOfIsTree hK hu
      omega
    rw [Function.iterate_succ_apply]
    exact ih (parentOfIsTree hK u) hpar_d

private theorem parentOfIsTree_eq_of_not_onTreePath {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) {u v : ι}
    (hadj : K.Adj u v) (hnot : ¬ Thomas.OnTreePath K v (treeRootOfIsTree hK) u) :
    u ≠ treeRootOfIsTree hK ∧ parentOfIsTree hK u = v := by
  have hu_not_supp : u ∉ (Thomas.treePath hK v (treeRootOfIsTree hK)).support := by
    rwa [← Thomas.onTreePath_iff_mem_treePath hK]
  have hpath : (Walk.cons hadj (Thomas.treePath hK v (treeRootOfIsTree hK))).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Thomas.treePath_isPath hK v (treeRootOfIsTree hK), hu_not_supp⟩
  have heq := Thomas.eq_treePath hK _ hpath
  have hu_ne : u ≠ treeRootOfIsTree hK := by
    rintro rfl
    exact hnot (Thomas.onTreePath_right K v (treeRootOfIsTree hK))
  refine ⟨hu_ne, ?_⟩
  unfold parentOfIsTree
  rw [ite_eq_right hu_ne, ← heq, Walk.getVert_cons_succ, Walk.getVert_zero]

private theorem adj_iff_parentOfIsTree {ι : Type*} [DecidableEq ι] {K : SimpleGraph ι}
    (hK : K.IsTree) (u v : ι) :
    K.Adj u v ↔
      (u ≠ treeRootOfIsTree hK ∧ parentOfIsTree hK u = v) ∨
      (v ≠ treeRootOfIsTree hK ∧ parentOfIsTree hK v = u) := by
  constructor
  · intro hadj
    by_cases hnot : ¬ Thomas.OnTreePath K v (treeRootOfIsTree hK) u
    · exact Or.inl (parentOfIsTree_eq_of_not_onTreePath hK hadj hnot)
    · push Not at hnot
      have hnot' : ¬ Thomas.OnTreePath K u (treeRootOfIsTree hK) v := by
        intro hv
        exact hadj.ne (Thomas.onTreePath_antisymm hK
          (Thomas.onTreePath_symm hnot) (Thomas.onTreePath_symm hv))
      exact Or.inr (parentOfIsTree_eq_of_not_onTreePath hK hadj.symm hnot')
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · obtain ⟨hadj, _⟩ := treePath_eq_cons_parentOfIsTree hK hu
      exact hadj
    · obtain ⟨hadj, _⟩ := treePath_eq_cons_parentOfIsTree hK hv
      exact hadj.symm

private noncomputable def rootedTreeOfIsTreeFintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : SimpleGraph ι} (hK : K.IsTree) : GM04.RootedTree ι where
  verts := Finset.univ
  root := treeRootOfIsTree hK
  parent := parentOfIsTree hK
  root_mem := Finset.mem_univ _
  parent_mem _ _ := Finset.mem_univ _
  parent_root := by
    change (if treeRootOfIsTree hK = treeRootOfIsTree hK then _ else _) = _
    rw [ite_eq_left rfl]
  exists_iterate_eq_root u _ :=
    ⟨Thomas.treeDist hK u (treeRootOfIsTree hK), iterate_parentOfIsTree_treeDist hK u⟩

private theorem arborescenceUnderlying_rootedTreeOfIsTreeFintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : SimpleGraph ι} (hK : K.IsTree) :
    arborescenceUnderlying (rootedTreeOfIsTreeFintype hK) = K := by
  ext u v
  rw [adj_iff_parentOfIsTree hK]
  simp [arborescenceUnderlying, rootedTreeOfIsTreeFintype]


theorem orient {J : Type} [Fintype J] {G : Patchwork Ω α β} {S : SimpleGraph J}
    {σ : J → Hypergraph α β} (a : IsRootless G) (b : G.IsRobust)
    (d : GM10.IsTreeDecomposition G.G.toHypergraph S σ)
    (r : GM18.IsRotund G.G.toHypergraph S σ) :
    ∃ (T : GM04.RootedTree J) (τ : J → RootedHypergraph α β),
      T.verts = Finset.univ ∧ arborescenceUnderlying T = S ∧ IsRootedDecomposition G T τ ∧
        ∀ u, (τ u).toHypergraph = σ u := by
  let U := rootedTreeOfIsTreeFintype d.isTree
  have e : arborescenceUnderlying U = S := arborescenceUnderlying_rootedTreeOfIsTreeFintype _
  obtain ⟨m,h,t⟩ := theorem_6_4_proof a b d r U rfl e
  exact ⟨U,m,rfl,e,h,t⟩

#print axioms orient

end Grove

end
end SCG.GMT
