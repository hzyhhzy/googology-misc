import SCGVia

namespace SCG.F
open Three
variable {x y z a b t u : F} {i j k : Idx} {p q : ℕ}
theorem Norm.to_two (h : Physical x) (l : x < leaf 3) : AtMost d2 x :=
  (h.lo_of_lt l).imp fun _ _ b => idx_lt_succ_iff.mp b

theorem seen_payload (n : Physical x) (k : x < leaf 3) (w : Seen d2 x (node ⊤ b u))
    (f : Physical b) (l : b < leaf 3) : b < x := by
  cases x with
  | nil => cases w
  | node j a t =>
    obtain ⟨_,_,o,m,_⟩ := w.walk.exists_root n.atMost
    obtain rfl : j = d2 := (le_antisymm (n.to_two k).1 (o.trans m))
    cases b with
    | nil => exact nil_lt_node
    | node i c b =>
      rcases (show i ≤ d2 from (f.to_two l).1).lt_or_eq with p|p
      · exact lt_idx p
      subst i
      exact lt_arg (w.walk.in_colour n (.root le_rfl))

theorem seen_colour (n : Physical x) (h : Hi ⊤ x) (l : x < S)
    (w : Seen d2 x (node ⊤ b u)) (nb : Physical b) (k : b < leaf 3) :
    node ⊤ b u ≤ x := by
  induction x with
  | nil => cases w
  | node j a t _ ih =>
    obtain rfl : j = ⊤ := top_le_iff.mp h.1
    cases w with
    | root => exact le_rfl
    | down _ s =>
      have y := (hi_top_strict h n (show node ⊤ a t < crown 3 from l)).1.2.1
      exact (lt_arg (seen_payload n.args y s nb k)).le
    | next s => exact (ih n.rest h.2 (n.tail_lt.trans l) s).trans n.tail_lt.le

theorem Via.colour (v : Via d2 x y) (n : Physical x) (h : Hi ⊤ x) (l : x < S)
    (m : Physical y) (e : Hi ⊤ y) (z : y < S) : y ≤ x := by
  cases y with
  | nil => exact nil_le
  | node j b t =>
    obtain rfl : j = ⊤ := top_le_iff.mp e.1
    obtain ⟨u,r,w⟩ := v (.root le_top)
    have y := (hi_top_strict e m (show node ⊤ b t < crown 3 from z)).1.2.1
    exact (node_le_node_same.mpr r).trans (seen_colour n h l w m.args y)

#print axioms Via.colour

end SCG.F
