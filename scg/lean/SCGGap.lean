import SCGPeak
import SCGSlices

/-! The gap order and the linear extension used in the lower bound. -/
namespace SCG.F
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F} {P : Idx → F → Prop}

/-- The current forest includes the entire sibling tail. Once an index drops
below i the traversal cannot descend past it. -/
inductive Seen (i : Idx) : F → F → Prop
  | root {j : Idx} {a t : F} : i ≤ j → Seen i (node j a t) (node j a t)
  | down {j : Idx} {a t x : F} : i ≤ j → Seen i a x → Seen i (node j a t) x
  | next {j : Idx} {a t x : F} : Seen i t x → Seen i (node j a t) x

theorem Seen.norm (h : Seen i x y) (n : Norm P x) : Norm P y := by
  induction h with
  | root => exact n
  | down _ _ ih => exact ih n.args
  | next _ ih => exact ih n.rest

theorem Seen.ceiling (h : Seen i x y) (n : Ceiling p x) : Ceiling p y := by
  induction h with
  | root => exact n
  | down _ _ ih => exact ih n.args
  | next _ ih => exact ih n.rest

theorem Seen.trans (h : Seen i x y) (k : Seen i y z) : Seen i x z := by
  induction h with
  | root => exact k
  | down l _ ih => exact .down l (ih k)
  | next _ ih => exact .next (ih k)

theorem Seen.mono (h : Seen i x y) (l : j ≤ i) : Seen j x y := by
  induction h with
  | root m => exact .root (l.trans m)
  | down m _ ih => exact .down (l.trans m) ih
  | next _ ih => exact .next ih

theorem Seen.walk (h : Seen i x (node j a t)) : Walk i x j a := by
  induction x with
  | nil => cases h
  | node k b u ib it =>
    cases h with
    | root l => exact .root l
    | down l g => exact .down l (ib g)
    | next g => exact .next (it g)

theorem Seen.count_le (h : Seen i x y) : y.count ≤ x.count := by
  induction h <;> simp only [count_node] <;> omega

theorem Norm.tail_lt (h : Norm P (node i a t)) : t < node i a t := by
  induction t generalizing i a with
  | nil => exact nil_lt_node
  | node j b u _ ih =>
    have e : one j b ≤ one i a := h.under.1
    rcases (idx_le e).lt_or_eq with k|rfl
    · exact lt_idx k
    rcases (one_le_one.mp e).lt_or_eq with m|rfl
    · exact lt_arg m
    exact node_lt_node_same.mpr (ih h.rest)

theorem Shape.smaller (h : Shape i a) (w : Walk i a i b) : b < a := by
  cases i using WithTop.recTopCoe with
  | top => exact (w.hit.not_lo (shape_top.mp h)).elim
  | coe p => exact (shape_coe.mp h).smaller w

theorem Seen.le (w : Seen i x (node i b u)) (n : Physical x) : node i b u ≤ x := by
  induction x with
  | nil => cases w
  | node j a t _ ih =>
    cases w with
    | root => exact le_rfl
    | next k => exact (ih k n.rest).trans n.tail_lt.le
    | down l g =>
      rcases l.lt_or_eq with h|rfl
      · exact (lt_idx h).le
      · exact (lt_arg (Shape.smaller n.hd g.walk)).le

/-- Ordered, label preserving topological embedding with a priority gap
between a matched node and its matched parent. -/
inductive Gap : F → F → Prop
  | nil (y : F) : Gap nil y
  | node {i : Idx} {a b t u y : F} : Seen i y (node i b u) → Gap a b → Gap t u → Gap (node i a t) y

theorem Gap.le (h : Gap x y) (n : Physical y) : x ≤ y := by
  induction h with
  | nil => exact nil_le
  | node w _ _ ia it =>
    have m := w.norm n
    refine le_trans ?_ (w.le n)
    exact node_le_node.mpr ((ia m.args).lt_or_eq.imp_right fun e => ⟨e,it m.rest⟩)

theorem Gap.refl (x : F) : Gap x x := by
  induction x with
  | nil => exact .nil _
  | node _ _ _ ia it => exact .node (.root le_rfl) ia it

theorem Gap.jump (h : Gap (F.node i a t) x) (w : Seen i y x) : Gap (F.node i a t) y := by
  cases h with
  | node r u v => exact .node (w.trans r) u v

/-- A finite-index comparison can be read with the header separate. -/
theorem head_kids (e : a.hdTop = b.hdTop) :
    a ≤ b ↔ a.kids ≤ b.kids := by
  have h := cat_le_cat (x := a.hdTop) (y := a.kids) (z := b.kids)
  rwa [show a.hdTop ++ a.kids = a from high_low _ _, e,
    show b.hdTop ++ b.kids = b from high_low _ _] at h

/-- The value of a matched peak can decide the comparison before the graph
constructor must read either subtree below it. -/
theorem compare_head (n : Physical (node ↑p a t)) (hp : 2 ≤ p)
    (e : a.hdTop ≤ b.hdTop)
    (k : a.hdTop = b.hdTop → peak p a ≤ peak p b)
    (below : a.hdTop = b.hdTop → peak p a = peak p b → a.kids ≤ b.kids ∧ t ≤ u) :
    node ↑p a t ≤ node ↑p b u := by
  rcases e.lt_or_eq with r|r
  · exact (lt_arg (lt_of_high_lt (i := ⊤) r)).le
  rcases (k r).lt_or_eq with l|l
  · exact (lt_arg (lt_of_peak_lt n.box n.args hp r l)).le
  obtain ⟨c,m⟩ := below r l
  exact node_le_node.mpr (((head_kids r).mpr c).lt_or_eq.imp_right fun d => ⟨d,m⟩)

end SCG.F

namespace SCG

theorem realize_by_gap {X : Type} {r : X → X → Prop}
    (h : ∀ n, ∃ f : Slice n → X, ∀ x y, r (f x) (f y) → F.Gap x.val.val y.val.val) :
    SliceRealization r := by
  intro n
  obtain ⟨f,e⟩ := h n
  exact ⟨f,fun x y g => (e x y g).le y.val.property.1⟩

#print axioms F.Gap.le
#print axioms F.compare_head
end SCG
