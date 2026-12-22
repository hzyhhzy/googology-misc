import SCGCeiling

/-! A visible high-priority occurrence forces an initial left spine.
This works directly with the BM4 forest, including visits through payloads. -/
namespace SCG.F
variable {p q j : ℕ} {i : Idx} {a b c t x y : F} {P : Idx → F → Prop}

theorem Norm.below_self (h : Norm P x) : Under x x := by
  cases x with
  | nil => exact all_nil
  | node i a t =>
    have l : one i a ≤ node i a t := node_le_node_same.mpr nil_le
    exact ⟨l,h.under.mono l⟩

theorem Box.lift₂ (h : Box p a) (hp : 2 ≤ p) (n : Physical a) :
    a.kids.All (fun j b => j = ↑(p+1) → b.hdTop ≤ a.hdTop) := by
  rcases h.limit.lt_or_eq with r|r
  · exact h.lift r
  have l : S ≤ a.hdTop := by
    rw [r]
    rcases (show 3 ≤ p+1 by omega).lt_or_eq with d|d
    · exact (crown_strict d).le
    rw [← d]
  apply (n.low ⊤).all.imp
  rintro j b ⟨s,_⟩ rfl
  exact (shape_coe.mp s).cap.trans l

def spine (p q : ℕ) (c : F) := c ++ climb (p+1) c (q-p)

theorem spine_header (hi : Hi ⊤ c) (p q : ℕ) : (spine p q c).hdTop = c :=
  (eq_or_cat_lt hi (climb_lo (p+1) _ c)).1

@[simp] theorem spine_base (p : ℕ) (c : F) : spine p p c = c := by simp [spine]

theorem spine_succ (l : p < q) (c : F) :
    spine p q c = c ++ one ↑(p+1) (spine (p+1) q c) := by
  unfold spine
  rw [show q - p = q - (p+1) + 1 by omega,climb_succ]
  rfl

theorem Walk.spine {p q : ℕ} {a b : F} (w : Walk ↑p a ↑q b) (h : Box p a) (n : Physical a) (hp : 2 ≤ p) :
    F.spine p q b.hdTop ≤ a := by
  rcases w.split_level with g|e|⟨c,u,v⟩
  · have l : p < q := WithTop.coe_le_coe.mp g.le
    rcases g.split ⊤ with m|m
    · have k := hi_top_all (hi_high ⊤ a) (n.high ⊤) h.cap
      obtain ⟨_,_,_,⟨rfl,le,nt⟩,⟨e,_⟩|u⟩ := m.exists_root k
      · exact (WithTop.coe_ne_top e).elim
      have f : b = nil := (u.mono (WithTop.coe_le_coe.mpr (show 3 ≤ p+1 by omega))).le_leaf nt le
      have ne : high ⊤ a ≠ nil := fun e => not_walk_nil (e ▸ m)
      apply le_of_lt
      apply lt_of_high_lt (i := ⊤)
      exact (spine_header (hi_high ⊤ b) p q).trans_lt (by rw [f]; exact nil_lt_iff.mpr ne)
    have z := all_and.mpr ⟨h.child,all_and.mpr ⟨h.lift₂ hp n,
      all_and.mpr ⟨(n.low ⊤).all,((n.low ⊤).below_self.imp'
        (Q := fun j x => one j x ≤ a.kids ∧ x.count < a.kids.count) (fun _ _ lt e => ⟨e,lt⟩))⟩⟩⟩
    obtain ⟨i,c,d,⟨u,lift,⟨sh,nc⟩,le,sub⟩,step⟩ := m.exists_root z
    obtain rfl := le_antisymm d u
    have k : F.spine (p+1) q b.hdTop ≤ c := by
      rcases step with ⟨e,rfl⟩|next
      · obtain rfl : q = p + 1 := WithTop.coe_eq_coe.mp e
        rw [spine_base]
        exact high_le _ _
      · exact next.spine (p := p+1) (shape_coe.mp sh) nc (by omega)
    have hb : b.hdTop ≤ a.hdTop :=
      (spine_header (hi_high ⊤ b) _ _).symm.trans_le (((high_mono ⊤) k).trans (lift rfl))
    rcases hb.lt_or_eq with lt|e
    · exact (lt_of_high_lt (i := ⊤)
        ((spine_header (hi_high ⊤ b) p q).trans_lt lt)).le
    rw [spine_succ l,e]
    rw [e] at k
    have y := (cat_le_cat (x := a.hdTop)).mpr ((one_le_one.mpr k).trans le)
    exact y.trans_eq (high_low _ _)
  · obtain rfl : q = p := WithTop.coe_eq_coe.mp e
    rw [spine_base]
    exact (high_le _ _).trans (h.smaller w).le
  · exact (v.spine (shape_coe.mp (u.data n)) (u.hit.norm n) hp).trans (h.smaller u).le
termination_by a.count
decreasing_by
  · exact sub.trans_le (low_count ⊤ a)
  · exact u.hit.count_lt

theorem Walk.header (w : Walk ↑p a ↑q b) (h : Box p a) (n : Physical a) (hp : 2 ≤ p) :
    b.hdTop ≤ a.hdTop :=
  (spine_header (hi_high ⊤ b) p q).symm.trans_le ((high_mono ⊤) (w.spine h n hp))

theorem spine_next (l : p < q) (h : Box p a) (n : Physical a) (hp : 2 ≤ p)
    (s : spine p q a.hdTop ≤ a) :
    ∃ c t, a.kids = node ↑(p+1) c t ∧ c.hdTop = a.hdTop ∧ spine (p+1) q c.hdTop ≤ c := by
  rw [spine_succ l] at s
  have u : one ↑(p+1) (spine (p+1) q a.hdTop) ≤ a.kids :=
    (cat_le_cat (x := a.hdTop)).mp (s.trans_eq (high_low ⊤ a).symm)
  have v := h.child
  have t := h.lift₂ hp n
  cases e : a.kids with
  | nil => rw [e] at u; exact (nil_lt_node.not_ge u).elim
  | node i c r =>
    rw [e] at u v t
    have eq : i = ↑(p+1) := le_antisymm v.1 (idx_le u)
    subst i
    have k := arg_le u
    have he : c.hdTop = a.hdTop := le_antisymm (t.1 rfl)
      ((spine_header (hi_high ⊤ a) (p+1) q).symm.trans_le ((high_mono ⊤) k))
    exact ⟨_,_,rfl,he,he.symm ▸ k⟩

theorem on_spine {p q : ℕ} {a : F} (l : p ≤ q) (h : Box p a) (n : Physical a)
    (hp : 2 ≤ p) (s : spine p q a.hdTop ≤ a) :
    q ≤ p + a.count ∧ ∃ b, Walk ↑p (one ↑p a) ↑q b ∧ b.hdTop = a.hdTop := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨by omega,_,.root le_rfl,rfl⟩
  obtain ⟨c,t,eq,he,k⟩ := spine_next l h n hp s
  have nc := n.low ⊤
  change Physical a.kids at nc
  rw [eq] at nc
  obtain ⟨bnd,b,w,hb⟩ := on_spine (p := p+1) l nc.box nc.args (by omega) k
  have down : Walk ↑(p+1) a.kids ↑q b := by
    rw [eq]
    rcases walk_node.mp w with h|h
    · exact walk_node.mpr (Or.inl h)
    · exact (not_walk_nil h).elim
  have m : c.count < a.count := by
    have g : a.kids.count ≤ a.count := low_count _ _
    rw [eq,count_node] at g
    omega
  exact ⟨by omega, b,.down le_rfl (down.full'.mono (WithTop.coe_le_coe.mpr (Nat.le_succ p))),
    hb.trans he⟩
termination_by q - p

#print axioms Walk.spine
#print axioms on_spine

end SCG.F
