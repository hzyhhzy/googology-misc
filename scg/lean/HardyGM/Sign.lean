import HardyGM.Pieces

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

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT
namespace TreesOf
variable {α β Ω I : Type} [Preorder Ω]
  {ι : I → Type} {T : ∀ i, RootedTree (ι i)} {H : I → Patchwork Ω α β}
  {τ : ∀ i, ι i → RootedHypergraph α β} {D : Family P I}
  {x y : Sigma ι}

def sub (T : ∀ i, RootedTree (ι i)) (H : I → Patchwork Ω α β)
    (τ : ∀ i, ι i → RootedHypergraph α β) (x : Sigma ι) :=
  if x.2 ∈ (T x.1).verts then GM04.cross (τ x.1) ((T x.1).subtreeAt x.2) x.2 else (H x.1).G

def catalogue (h : ∀ i, IsRootedDecomposition (H i) (T i) (τ i)) :
    Signatures (Grove.strata T τ) where
  Key := I × RootedHypergraph α β
  tag x := (x.1,sub T H τ x)
  allowed x := Prod.mk x.1 '' Pieces.all (H x.1).G
  finite _ := (Pieces.finite _).image _
  mem x := by
    refine ⟨_,?_,rfl⟩
    unfold sub
    split
    · exact (h _).isTreeDecomposition.cross_le ((T _).subtreeAt_subset_verts _)
        ((T _).self_mem_subtreeAt ‹_›)
    exact le_refl (H x.1).G.toHypergraph
  sub := by
    rintro x y ⟨e⟩
    exact Set.Subset.refl _

variable (tree : ∀ i, IsRootedDecomposition (H i) (T i) (τ i))

theorem count (x : Sigma ι) : (catalogue tree).count x ≤ Pieces.capacity (H x.1).G :=
  (Set.ncard_image_le (Pieces.finite _)).trans (Pieces.count _)

theorem block_bound (k : ℕ) (x : Sigma ι) :
    (catalogue tree).block k x < (Pieces.capacity (H x.1).G+1)^k :=
  ((catalogue tree).block_bound k x).trans_le (Nat.pow_le_pow_left
    (Nat.add_le_add_right (count tree x) _) _)

theorem rep_index (x : Sigma ι) : ((catalogue tree).rep x).1 = x.1 :=
  congrArg Prod.fst ((catalogue tree).twin x).tag

theorem rep_piece (m : (Grove.active D T).on s x) :
    Grove.piece H T τ ((catalogue tree).rep x) = Grove.piece H T τ x := by
  have u := (catalogue tree).rep_on Grove.active_closed m
  have e : sub T H τ ((catalogue tree).rep x) = sub T H τ x :=
    congrArg Prod.snd ((catalogue tree).twin x).tag
  rw [sub,ite_eq_left u.2,sub,ite_eq_left m.2] at e
  unfold Grove.piece
  rw [e,rep_index]

include tree in
theorem children {i : I} {v : ι i} :
    let L := {A | ∃ y ∈ (T i).children v, A = GM04.cross (τ i) ((T i).subtreeAt y) y}
    L.Finite ∧ L.ncard ≤ Pieces.capacity (H i).G := by
  intro L
  have l : L ⊆ Pieces.all (H i).G := by
    rintro _ ⟨y,e,rfl⟩
    exact (tree i).isTreeDecomposition.cross_le ((T _).subtreeAt_subset_verts _)
      ((T _).self_mem_subtreeAt ((T i).children_subset_verts _ e))
  exact ⟨(Pieces.finite _).subset l,
    (Set.ncard_le_ncard l (Pieces.finite _)).trans (Pieces.count _)⟩

end TreesOf

#print axioms TreesOf.block_bound
#print axioms TreesOf.rep_piece
#print axioms TreesOf.children

end
end SCG.Hardy
