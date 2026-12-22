import GM.PaidLayers
import GraphMinor.GM04.Decomposition.Basic

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper
variable {b0 : Charge}
namespace Grove
variable {I : Type} {ι : I → Type} {r j k : ℕ}
  {T : ∀ i, RootedTree (ι i)} {rank : ∀ i, ι i → ℕ}
/-- All decomposition trees share the same relation, even across different
index types. The root gets level 1, below each actual adhesion. -/
inductive Child (T : ∀ i, RootedTree (ι i)) : Sigma ι → Sigma ι → Prop
  | atTree {i} {u v : ι i} (h : v ∈ (T i).children u) : Child T ⟨i,u⟩ ⟨i,v⟩

theorem arc {i} {u v : ι i} (h : v ∈ (T i).children u) :
    (T i).Reaches u v ∧ u ≠ v := by
  obtain ⟨e,rfl⟩ := (T i).mem_children_iff.mp h
  exact ⟨(T i).reaches_parent ((T i).edges_subset_verts e),(T i).parent_ne_self e⟩

def layers (T : ∀ i, RootedTree (ι i)) (rank : ∀ i, ι i → ℕ) : Layers (Sigma ι) where
  level x := rank x.1 x.2
  size x := ((T x.1).subtreeAt x.2).card
  edge := Child T
  drop := by
    rintro x y ⟨h⟩
    exact (T _).subtreeAt_card_lt_of_reaches_of_ne (arc h).1 (arc h).2

theorem between {i} {u v w : ι i} (h : v ∈ (T i).children u)
    (a : (T i).Reaches u w) (b : (T i).Reaches w v) : w = u ∨ w = v := by
  refine or_iff_not_imp_right.mpr fun ne => ?_
  have r := (T i).reaches_parent_of_reaches_of_ne b ne
  rw [((T i).mem_children_iff.mp h).2] at r
  exact (T i).reaches_antisymm r a

/-- Every vertex on the original tree path is charged. -/
theorem trace {x y : Sigma ι} (p : (layers T rank).Path r x y)
    (l : r ≤ (layers T rank).level x) (d : r ≤ (layers T rank).level y) :
    ∃ i, ∃ u v : ι i, x = ⟨i,u⟩ ∧ y = ⟨i,v⟩ ∧ (T i).Reaches u v ∧ v ∈ (T i).edges ∧
      ∀ w, (T i).Reaches u w → (T i).Reaches w v → r ≤ rank i w := by
  induction p with
  | one e =>
    change Child T _ _ at e
    cases e with
    | @atTree i u v h =>
      refine ⟨i,u,v,rfl,rfl,(arc h).1,((T i).mem_children_iff.mp h).1,?_⟩
      intro w a b
      rcases between h a b with rfl|rfl
      · exact l
      exact d
  | more e m _ ih =>
    change Child T _ _ at e
    cases e with
    | @atTree i u v h =>
      obtain ⟨i',a,b,eq,rfl,g,q,t⟩ := ih m d
      cases eq
      refine ⟨i,u,b,rfl,rfl,(T i).reaches_trans (arc h).1 g,q,?_⟩
      intro w e₁ e₂
      rcases g.total_of_reaches (T i) e₂ with a|a
      · exact t w a e₂
      rcases between h e₁ a with rfl|rfl
      · exact l
      exact m

def height (T : ∀ i, RootedTree (ι i)) (rank : ∀ i, ι i → ℕ) (i : I) (u : ι i) : ℕ :=
  if u ∈ (T i).edges then rank i u + 2 else 1

theorem height_eq {i} {u : ι i} (h : u ∈ (T i).edges) :
    height T rank i u = rank i u + 2 := ite_eq_left h

theorem height_pos (i) (u) : 0 < height T rank i u := by
  unfold height
  split <;> omega

theorem height_le (bd : ∀ i, ∀ u ∈ (T i).edges, rank i u ≤ k) (i) (u) :
    height T rank i u ≤ k+2 := by
  unfold height
  split
  · exact Nat.add_le_add_right (bd _ _ ‹_›) 2
  omega

#print axioms trace

variable {P : Frame j} {D : Family P I} {R : Sigma ι → Sigma ι → Prop}

def nodeFamily (D : Family P I) (ι : I → Type) : Family P (Sigma ι) where
  on s x := D.on s x.1
  grow h e := D.grow h e

theorem closed (T : ∀ i, RootedTree (ι i)) (rank : ∀ i, ι i → ℕ) :
    (layers T rank).Closed (nodeFamily D ι) := by
  rintro s x y a ⟨h⟩
  exact a

def Linked (T : ∀ i, RootedTree (ι i)) (rank : ∀ i, ι i → ℕ)
    (R : Sigma ι → Sigma ι → Prop) :=
  ∀ i, ∀ v ∈ (T i).edges, ∀ u ∈ (T i).edges, (T i).Reaches u v →
    rank i v = rank i u →
    (∀ w ∈ (T i).edges, (T i).Reaches u w → (T i).Reaches w v → rank i v ≤ rank i w) →
    R ⟨i,v⟩ ⟨i,u⟩

theorem gap (tr : ∀ {x y z}, R x y → R y z → R x z) (l : Linked T rank R) :
    (layers T (height T rank)).gap R := by
  intro x y z p e a
  refine tr a ?_
  obtain ⟨i,u,v,rfl,rfl,b,h,t⟩ := trace p le_rfl e.ge
  change height T rank i v = height T rank i u at e
  rw [height_eq h] at e
  have hu : u ∈ (T i).edges := by
    by_contra n
    rw [height,ite_eq_right n] at e
    omega
  rw [height_eq hu] at e
  refine l i v h u hu b (Nat.add_right_cancel e) ?_
  intro w hw a b
  have d : height T rank i u ≤ height T rank i w := t w a b
  rw [height_eq hu,height_eq hw,← e] at d
  exact Nat.le_of_add_le_add_right d

theorem fixed (v0 : Visible b0 P) (tr : ∀ {x y z}, R x y → R y z → R x z) (l : Linked T rank R)
    (bd : ∀ i, ∀ u ∈ (T i).edges, rank i u ≤ k)
    (loc : (layers T (height T rank)).LocalCost b0 (nodeFamily D ι) R (k+2)) :
    Paid b0 (nodeFamily D ι) R :=
  Layers.charged (R := R) v0 (gap (R := R) tr l) (closed _ _) loc
    (fun x => height_le bd x.1 x.2) (fun x => height_pos _ _)

#print axioms fixed

end Grove

end
end SCG.GMT
