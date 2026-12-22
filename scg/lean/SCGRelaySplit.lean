import SCGRelay

namespace SCG.Relay
noncomputable section
open F Tower Graph
open Three (d0 d1 d2 d3 rootIdx Thin)
open scoped Classical
variable {i j : Idx} {n p k : ℕ} {x y z a b t u : F}
theorem little_head (m : Physical x) (h : AtMost d1 x) :
    (body x).hdTop < S ∧ AtMost d2 (body x).kids := by
  cases x with
  | nil => exact ⟨nil_lt_node,all_nil⟩
  | node i a t =>
    rcases Three.low_cases h.1 with rfl|rfl
    · exact ⟨m.box.limit.trans_lt (crown_strict (by decide)),m.box.child.mono one_two⟩
    exact ⟨m.box.limit.trans_lt (crown_strict (by decide)),m.box.child⟩

def left (x : Base n) : Arg n :=
  ⟨(body x.val).kids,x.ok.body.cut.2,(little_head x.ok.norm x.low).2⟩

def tone (x : Base n) : Hue n :=
  ⟨(body x.val).hdTop,x.ok.body.cut.1,hi_high ..,(little_head x.ok.norm x.low).1⟩

def right (x : Base n) : Base n :=
  ⟨tail x.val,x.ok.tail,by
    obtain ⟨x,h,l⟩ := x
    cases x with
    | nil => exact all_nil
    | node => exact l.2⟩

theorem base_compare {x y : Base n} (a : x.val ≠ nil) (b : y.val ≠ nil)
    (e : rootIdx x.val = rootIdx y.val)
    (u : (tone x).val ≤ (tone y).val) (v : (left x).val ≤ (left y).val)
    (z : (right x).val ≤ (right y).val) : x.val ≤ y.val := by
  have l : body x.val ≤ body y.val := by
    rcases u.lt_or_eq with t|t
    · exact (lt_of_high_lt (i := ⊤) t).le
    exact (head_kids t).mpr v
  conv => lhs; rw [split a]
  conv => rhs; rw [split b]
  rw [e]
  exact node_le_node.mpr (l.lt_or_eq.imp_right fun k => ⟨k,z⟩)

namespace Hue
variable {h g : Hue n}

theorem head_hi (g : Hue n) (e : g.val ≠ nil) : rootIdx g.val = ⊤ := by
  obtain ⟨v,z,u,t⟩ := g
  cases v with
  | nil => contradiction
  | node => exact top_le_iff.mp u.1

theorem head_bound (g : Hue n) : body g.val < leaf 3 := by
  obtain ⟨v,z,u,l⟩ := g
  cases v with
  | nil => exact nil_lt_node
  | node => exact (hi_top_strict u z.norm l).1.2.1

def arg (h : Hue n) : Arg n := ⟨body h.val,h.ok.body,h.ok.body.norm.to_two h.head_bound⟩

def rest (h : Hue n) : Hue n :=
  ⟨tail h.val,h.ok.tail,by
    obtain ⟨x,m,k,l⟩ := h
    cases x with
    | nil => exact all_nil
    | node => exact k.2,by
    obtain ⟨x,m,k,l⟩ := h
    cases x with
    | nil => exact l
    | node => exact m.norm.tail_lt.trans l⟩

theorem compare (a : h.val ≠ nil) (b : g.val ≠ nil)
    (l : h.arg.val ≤ g.arg.val) (r : h.rest.val ≤ g.rest.val) : h.val ≤ g.val := by
  conv => lhs; rw [split a,h.head_hi a]
  conv => rhs; rw [split b,g.head_hi b]
  exact node_le_node.mpr (l.lt_or_eq.imp_right fun k => ⟨k,r⟩)

theorem via (p : Via d2 h.val g.val) : g.val ≤ h.val :=
  p.colour h.ok.norm h.high h.ordinary g.ok.norm g.high g.ordinary

end Hue

theorem arg_split (x : Arg n) :
    (∃ y : Base n, y.val = x.val) ∨ ∃ z : Zone n, z.x.val = x.val := by
  obtain ⟨x,h,l⟩ := x
  cases x with
  | nil => exact Or.inl ⟨⟨nil,h,all_nil⟩,rfl⟩
  | node i a t =>
    rcases (show i ≤ d2 from l.1).lt_or_eq with m|rfl
    · exact Or.inl ⟨⟨_,h,h.norm.atMost.mono (idx_lt_succ_iff.mp m)⟩,rfl⟩
    exact Or.inr ⟨⟨⟨2,a,t,le_rfl,h.norm⟩,rfl,h.ceil⟩,rfl⟩

theorem Zone.not_low (z : Zone n) : ¬AtMost d1 z.x.val := by
  intro a
  have h : z.x.q ≤ 1 := WithTop.coe_le_coe.mp a.1
  have := z.two
  omega

theorem Zone.least (z : Zone n) (x : Base n) : x.val < z.x.val := by
  have u := x.low
  cases h : x.val with
  | nil => exact nil_lt_node
  | node i a t =>
    rw [h] at u
    exact lt_idx (lt_of_le_of_lt u.1 (WithTop.coe_lt_coe.mpr (show 1 < z.x.q by have := z.two; omega)))

#print axioms little_head
#print axioms arg_split
#print axioms Hue.via

end
end SCG.Relay
