import HardyGM.WidthRate

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
namespace TreesOf
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

variable
  {K : ℕ} {w : Lane} {L G time : I → ℕ}


abbrev loc (T : ∀ i, RootedTree (ι i)) (τ : ∀ i, ι i → RootedHypergraph α β)
    (x : Sigma ι) : Set (RootedHypergraph α β) :=
  {A | ∃ y ∈ (T x.1).children x.2, A = GM04.cross (τ x.1) ((T x.1).subtreeAt y) y}

abbrev outer (H : I → Patchwork Ω α β) (T : ∀ i, RootedTree (ι i))
    (τ : ∀ i, ι i → RootedHypergraph α β) (x : Sigma ι) :=
  toPartialPatchwork (Grove.piece H T τ x)

structure Hub (H : I → Patchwork Ω α β) (T : ∀ i, RootedTree (ι i))
    (τ : ∀ i, ι i → RootedHypergraph α β) (x : Sigma ι) where
  active : x.2 ∈ (T x.1).verts
  core : PartialPatchwork Ω α β
  fresh : RootedHypergraph α β → β
  heart : IsPlaceHeart (outer H T τ x) (loc T τ x) fresh core

namespace Hub
variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))

def mkAt [Infinite β] (m : x.2 ∈ (T x.1).verts) : Hub H T τ x := by
  have a := (isRootedLocation_children (tree x.1).isTreeDecomposition m).1
  exact Classical.choice (by
    obtain ⟨f,Q,h,_⟩ := exists_fresh_isPlaceHeart (outer H T τ x) a
    exact ⟨⟨m,Q,f,h⟩⟩)

variable (b : Hub H T τ x)
include tree b in
theorem sub : (outer H T τ x).G.toHypergraph ≤ (H x.1).G.toHypergraph :=
  (tree x.1).isTreeDecomposition.cross_le ((T _).subtreeAt_subset_verts _)
    ((T _).self_mem_subtreeAt b.active)

include tree b in
theorem removable (a : (H x.1).IsRemovable) : b.core.IsRemovable :=
  SmallBag.heart_removable (a.restrict (b.sub tree)) b.heart

include tree b in
theorem vertices : b.core.G.vertexSet = (τ x.1 x.2).vertexSet :=
  b.heart.vertexSet_eq.trans (congrArg Hypergraph.vertexSet
    (isRootedLocation_children (tree x.1).isTreeDecomposition b.active).2)

include tree b in
theorem old {e : β} (h : e ∈ (rootedLocationCore (outer H T τ x).G (loc T τ x)).edgeSet) :
    e ∈ (H x.1).G.edgeSet := by
  exact (b.sub tree).edgeSet_subset (mem_rootedLocationCore_edgeSet_iff.mp h).1

include tree b in
theorem edges :
    b.core.G.edgeSet.ncard ≤ (H x.1).G.edgeSet.ncard + Pieces.capacity (H x.1).G := by
  obtain ⟨fin,size⟩ := children tree (i := x.1) (v := x.2)
  rw [b.heart.edgeSet_eq]
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add
    (Set.ncard_le_ncard (fun _ h => b.old tree h) (H x.1).G.edgeSet_finite)
    ((Set.ncard_image_le fin).trans size))

end Hub
end TreesOf

#print axioms TreesOf.Hub.edges
#print axioms TreesOf.Hub.removable
end
end SCG.Hardy
