import SCGDecodeOrder

namespace SCG.F
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F}
  {P : Idx → F → Prop}

theorem Hit.walk (h : Hit i x y) : ∃ j, Walk i x j y := by
  induction h with
  | root l => exact ⟨_,.root l⟩
  | down l _ ih =>
    obtain ⟨j,w⟩ := ih
    exact ⟨j,.down l w⟩
  | next _ ih =>
    obtain ⟨j,w⟩ := ih
    exact ⟨j,.next w⟩

theorem Hit.exists_root (h : Hit i x y) (g : x.All P) :
    ∃ k b, i ≤ k ∧ P k b ∧ (y = b ∨ Hit i b y) := by
  obtain ⟨j,w⟩ := h.walk
  obtain ⟨k,b,l,d,u⟩ := w.exists_root g
  exact ⟨k,b,l,d,u.imp And.right Walk.hit⟩

theorem Walk.of_arg (h : Walk i (arg j x) k b) (l : i ≤ j) :
    Walk i (decode x) k b := by
  cases j using WithTop.recTopCoe with
  | top => exact h
  | coe p =>
    rw [arg_coe,fill,decode_high (x := x), decode_low (x := x)] at h
    rcases walk_cat.mp h with h|h
    · rcases le_total (reserve p (low ⊤ (decode x))) (high ⊤ (decode x)) with m|m
      · rw [max_eq_left m] at h
        exact h.full
      rw [max_eq_right m] at h
      apply Walk.full' (k := ⊤)
      generalize low ⊤ (decode x) = t at h ⊢
      cases t with
      | nil => exact (not_walk_nil h).elim
      | node j a u =>
        by_cases e : j = ↑(p+1)
        · subst j
          rw [reserve_succ] at h
          exact .down (l.trans (WithTop.coe_le_coe.mpr (Nat.le_succ _))) h.full
        rw [reserve_ne e] at h
        exact (not_walk_nil h).elim
    exact h.full'

theorem Walk.of_decode (h : Walk i (decode x) j y) :
    ∃ a, Walk i x j a ∧ y = arg j a := by
  induction x with
  | nil => exact (not_walk_nil h).elim
  | node k a t ia it =>
    rw [decode_node,walk_node] at h
    rcases h with ⟨l,⟨rfl,rfl⟩|h⟩|h
    · exact ⟨_,.root l,rfl⟩
    · obtain ⟨b,w,e⟩ := ia (h.of_arg l)
      exact ⟨b,.down l w,e⟩
    obtain ⟨b,w,e⟩ := it h
    exact ⟨b,.next w,e⟩

theorem Hit.of_arg (h : Hit i (arg j x) y) (l : i ≤ j) : Hit i (decode x) y := by
  obtain ⟨_,w⟩ := h.walk
  exact (w.of_arg l).hit

theorem Hit.raise (h : Hit ↑p x y) (nx : OT x) :
    Hit ↑(p+1) x y ∨ ∃ b, Walk ↑p x ↑p b ∧ y ≤ b := by
  obtain ⟨j,w⟩ := h.walk
  rcases w.split_level with w'|rfl|⟨b,r,s⟩
  · exact .inl w'.hit
  · exact .inr ⟨y,w,le_rfl⟩
  exact .inr ⟨b,r,(r.data nx s.hit).le⟩

theorem Norm.reserve (h : Norm P x) (p : ℕ) : Norm P (F.reserve p x) := by
  cases x with
  | nil => exact norm_nil
  | node i a t =>
    rw [F.reserve]
    split
    · exact h.args.high _
    exact norm_nil

theorem norm_max (hx : Norm P x) (hy : Norm P y) : Norm P (max x y) := by
  rcases le_total x y with l|l
  · rwa [max_eq_right l]
  rwa [max_eq_left l]

theorem norm_fill (ha : Norm P a) (ht : Norm P t) (hi : Hi ⊤ a) (lo : AtMost ↑(p+1) t) :
    Norm P (fill p a t) :=
  (norm_max ha (ht.reserve p)).cat_cut ht ((hi.mono le_top).max (reserve_hi p t)) (lo_cut lo)

theorem norm_arg (h : Shape i x) (n : Norm P (decode x)) : Norm P (arg i x) := by
  cases i using WithTop.recTopCoe with
  | top => exact n
  | coe p =>
    change Box p x at h
    rw [arg_coe]
    apply norm_fill _ _ (hi_decode.mpr (hi_high _ _)) (atMost_decode.mpr h.child)
    · rw [decode_high]
      exact n.high _
    · rw [kids,decode_low]
      exact n.low _

theorem less_than_prepended (ny : OT y) (cy : Clear ↑(p+1) y) :
    low (cut p) y < node ↑(p+1) y t := by
  have a := atMost_cut (ny.lo_low (cut p))
  generalize e : low (cut p) y = x at a ⊢
  cases x with
  | nil => exact nil_lt_node
  | node j b u =>
    rcases a.1.lt_or_eq with l|l
    · exact lt_idx l
    subst j
    exact lt_arg (cy (Hit.full' (j := cut p) (by rw [e]; exact .root le_rfl)))

theorem child_lt_fill (hi : Hi ⊤ x) (ny : OT y) (cy : Clear ↑(p+1) y) :
    y < fill p x (node ↑(p+1) y t) := by
  unfold fill
  rw [reserve_succ]
  have lo : Lo (cut p) (low (cut p) y) := ny.lo_low _
  have l := less_than_prepended (t := t) ny cy
  have eq := high_low (cut p) y
  apply eq.symm.trans_lt
  rcases le_total x (high (cut p) y) with g|g
  · rw [max_eq_right g,cat_lt_cat]
    exact l
  rw [max_eq_left g]
  rcases g.lt_or_eq with u|u
  · exact cat_lt_of_cut (hi_high _ _) (hi.mono le_top) u lo
  rw [← u,cat_lt_cat]
  exact l

theorem Hit.kid_lt_fill (h : Hit ↑(p+1) t y) (hi : Hi ⊤ x)
    (nt : OT t) (lo : AtMost ↑(p+1) t) : y < fill p x t := by
  cases t with
  | nil => exact (not_hit_nil h).elim
  | node i b u =>
    have all := all_and.mpr ⟨nt.all, all_and.mpr ⟨lo, nt.under_of_le le_rfl⟩⟩
    obtain ⟨j,c,l,⟨⟨cc,_⟩,m,r⟩,g⟩ := h.exists_root all
    obtain rfl := le_antisymm m l
    obtain rfl := le_antisymm lo.1 (idx_le r)
    have cb := one_le_one.mp r
    have yc : y ≤ c := by
      rcases g with rfl|g
      · exact le_rfl
      exact (cc g).le
    exact (yc.trans cb).trans_lt (child_lt_fill hi nt.args nt.hd)

theorem Hit.le_of_leaf (h : Hit ↑p a y) (n : OT a) (l : a ≤ leaf p) : y = nil := by
  cases a with
  | nil => exact (not_hit_nil h).elim
  | node j b t =>
    rcases (idx_le l).lt_or_eq with g|g
    · rcases hit_node.mp h with ⟨w,_⟩|w
      · exact (g.not_ge w).elim
      have l' : Lo ↑p t := by
        exact n.under.atMost.lo g
      exact (w.not_lo l').elim
    subst j
    simp [leaf,one] at l
    rcases l with ⟨rfl,rfl⟩
    simpa [hit_node] using h

theorem Hit.hd_lt_fill (h : Hit ↑(p+1) x y) (hi : Hi ⊤ x)
    (nx : OT x) (l : x ≤ crown (p+1)) : y < fill p x t := by
  obtain ⟨j,b,_,⟨rfl,m,nb⟩,g⟩ := h.exists_root (hi_top_all hi nx l)
  have yn : y ≤ leaf (p+1) := by
    rcases g with rfl|g
    · exact m
    rw [g.le_of_leaf nb m]
    exact nil_le
  have e : x ≠ nil := fun h' => not_hit_nil (h' ▸ h)
  have d := Lo.lt_hi (x := leaf (p+1)) (all_one.mpr (WithTop.coe_lt_top _)) hi e
  exact (yn.trans_lt d).trans_le ((le_max_left _ _).trans le_cat)

theorem arg_is_clear (nx : Physical x) (hx : Shape i x) (ot : OT (decode x)) :
    Clear i (arg i x) := by
  cases i using WithTop.recTopCoe with
  | top => exact Lo.clear (lo_decode.mpr (shape_top.mp hx))
  | coe p =>
    change Box p x at hx
    intro y h
    rcases (h.of_arg le_rfl).raise ot with g|⟨b,w,l⟩
    · rw [arg_coe]
      have hi := hi_decode.mpr (hi_high ⊤ x)
      have e : decode x.hdTop ++ decode x.kids = decode x := by rw [← decode_cat,hdTop,kids,high_low]
      have n := norm_cat (P := Clear) (by rwa [e] : OT (decode x.hdTop ++ decode x.kids))
      rw [← e,hit_cat] at g
      rcases g with g|g
      · exact g.hd_lt_fill hi n.1 (decode_le_crown hx.limit)
      exact g.kid_lt_fill hi n.2 (atMost_decode.mpr hx.child)
    obtain ⟨b',r,rfl⟩ := w.of_decode
    exact l.trans_lt (arg_strict (r.hit.norm nx) nx (r.data nx) hx (hx.smaller r))

theorem decode_ot (h : Physical x) : OT (decode x) := by
  induction x with
  | nil => exact norm_nil
  | node i a t ia it =>
    have na := ia h.args
    exact ⟨arg_is_clear h.args h.hd na,norm_arg h.hd na,decode_under h.rest h.first h.under,it h.rest⟩

theorem idx_zero (h : i ≤ ↑(0 : ℕ)) : i = ↑(0 : ℕ) := by
  obtain ⟨p,rfl,l⟩ := WithTop.le_coe_iff.mp h
  rw [Nat.eq_zero_of_le_zero l]

theorem decode_lt_E (h : Rooted x) : decode x < E := by
  obtain ⟨n,m⟩ := h
  cases x with
  | nil => exact nil_lt_node
  | node i a t =>
    have e := idx_zero m.1
    subst i
    exact lt_arg (lt_R_of_head_le (arg_cap n.args n.box))

def readSegment (x : {x : F // Rooted x}) : Segment :=
  ⟨decode x.val, decode_ot x.property.1, decode_lt_E x.property⟩

theorem readSegment_strict : StrictMono (fun x : {x : F // Rooted x} => (readSegment x).val) :=
  fun x y l => decode_strict x.property.1 y.property.1 l

#print axioms decode_ot
#print axioms decode_lt_E

end SCG.F
