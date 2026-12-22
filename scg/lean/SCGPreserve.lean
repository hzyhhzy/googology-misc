import SCGReplace

namespace SCG.F
variable {i j k : Idx} {p q n : ℕ} {a b c t u v x y z : F} {P Q : Path}

theorem physical_tiles (h : Physical (one i a)) (n : ℕ) : Physical (tiles i a n) := by
  induction n with
  | zero => exact norm_nil
  | succ n ih => exact ⟨h.hd,h.args,tiles_all le_rfl n,ih⟩

theorem physical_horizontal (h : Physical (one i (a ++ leaf 0))) (n : ℕ) :
    Physical (tiles i a n) :=
  physical_tiles (norm_one.mpr ⟨physical_cut_last h.args h.hd, (norm_cat h.args).1⟩) n

theorem physical_vertical (li : P.live ↑(p+1))
    (h : Physical (one ↑p (P.run (leaf (p+1))))) (n : ℕ) :
    Physical (stack p P n) := by
  induction n with
  | zero => exact norm_nil
  | succ n ih =>
    have s := safe_vertical li h.safe (n+1)
    have l := (stack_lt_leaf p P n).le
    have m := local_last l (fun e => (WithTop.coe_ne_top e).elim)
    obtain ⟨v,r⟩ := P.replace_aux l m h.args ih s.args
    exact norm_one.mpr ⟨r.back h.args v h.hd s.1,v⟩

theorem Walk.le_leaf (w : Walk ↑p a j b) (n : Physical a) (l : a ≤ leaf p) : b = nil := by
  cases a with
  | nil => exact (not_walk_nil w).elim
  | node k t u =>
    rcases (idx_le l).lt_or_eq with g|g
    · exact (w.hit.not_lo (n.atMost.lo g)).elim
    subst k
    simp [leaf,one] at l
    rcases l with ⟨rfl,rfl⟩
    exact hit_node.mp w.hit |>.elim (fun e => e.2.resolve_right not_hit_nil) (fun v => (not_hit_nil v).elim)

theorem NoBack.higher (h : Hi ⊤ a) (n : Physical a)
    (l : a ≤ crown p) (g : p ≤ q) : NoBack q a := by
  intro b w
  obtain ⟨j,t,_,⟨rfl,m,nt⟩,k⟩ := w.exists_root (hi_top_all h n l)
  rcases k with ⟨e,_⟩|k
  · exact (WithTop.coe_ne_top e).elim
  rw [(k.mono (WithTop.coe_le_coe.mpr g)).le_leaf nt m]
  exact nil_lt_iff.mpr (fun e => not_walk_nil (e ▸ w))

theorem climb_bound (p n : ℕ) (a : F) : AtMost ↑p (climb p a n) := by
  cases n with
  | zero => exact all_nil
  | succ => exact all_one.mpr le_rfl

theorem climb_lo (p n : ℕ) (a : F) : Lo ⊤ (climb p a n) :=
  (climb_bound p n a).lo (WithTop.coe_lt_top _)

theorem physical_climb (hi : Hi ⊤ a) (na : Physical a) (ca : a ≤ S)
    (p n : ℕ) (l : a ≤ crown (p+1)) (s : NoBack p a) :
    Physical (climb p a n) := by
  induction n generalizing p with
  | zero => exact norm_nil
  | succ n ih =>
    have nc := ih (p+1) (l.trans (crown_strict (Nat.lt_succ_self _)).le)
      (NoBack.higher hi na l le_rfl)
    have h : Safe (climb p a (n+1)) := by
      apply safe_climb na.safe
      intro q g
      rcases g.eq_or_lt with rfl|r
      · exact s
      exact NoBack.higher hi na l r
    refine norm_one.mpr ⟨shape_coe.mpr ?_,na.cat_cut nc hi (climb_lo _ _ _)⟩
    have e := eq_or_cat_lt hi (climb_lo (p+1) n a)
    refine ⟨e.1.le.trans ca,e.1.le.trans l,?_,?_,h.hd rfl⟩
    · rw [kids,e.2]
      exact climb_bound _ _ _
    intro _
    rw [kids,hdTop,e.1,e.2]
    cases n with
    | zero => exact all_nil
    | succ n =>
      exact all_one.mpr (fun _ => (eq_or_cat_lt hi (climb_lo (p+1+1) n a)).1.le)

theorem hi_mark (hi : Hi ⊤ a) : Hi ⊤ (a ++ mark) :=
  all_cat.mpr ⟨hi,all_one.mpr le_rfl⟩

theorem box_before_mark (hi : Hi ⊤ a) (h : Physical (one ↑p (a ++ mark))) :
    a ≤ S ∧ a < crown (p+1) ∧ NoBack p a := by
  have e : (a ++ mark).hdTop = a ++ mark := (hi_mark hi).high_eq
  have g : a < (a ++ mark).hdTop :=
    (lt_cat.mpr (by simp [mark,one])).trans_eq e.symm
  exact ⟨(g.trans_le h.box.cap).le,g.trans_le h.box.limit,
    (shape_coe.mp (physical_cut_last h.args h.hd)).smaller⟩

theorem physical_mark (hi : Hi ⊤ a) (h : Physical (one ↑p (a ++ mark))) (n : ℕ) :
    Physical (climb p a n) := by
  obtain ⟨c,l,b⟩ := box_before_mark hi h
  exact physical_climb hi (norm_cat h.args).1 c p n l.le b

theorem preserve_horizontal (h : Rooted (P.run (one i (a ++ leaf 0)))) (n : ℕ) :
    Rooted (P.run (tiles i a n)) :=
  P.restore (tracks_horizontal i a n) (fun e => tiles_all e.ge n) h
    (physical_horizontal (P.norm_sub h.1) n)

theorem preserve_vertical (li : Q.live ↑(p+1))
    (h : Rooted (P.run (one ↑p (Q.run (leaf (p+1)))))) (n : ℕ) :
    Rooted (P.run (stack p Q n)) :=
  P.restore (tracks_vertical p Q n) (fun e => (WithTop.coe_ne_top e).elim) h
    (physical_vertical li (P.norm_sub h.1) n)

theorem preserve_climb (hi : Hi ⊤ a) (h : Rooted (P.run (one ↑p (a ++ mark)))) (n : ℕ) :
    Rooted (P.run (climb p a n)) :=
  P.restore (tracks_climb p a n) (fun e => (WithTop.coe_ne_top e).elim) h
    (physical_mark hi (P.norm_sub h.1) n)

theorem preserve_delete (h : Rooted (t ++ leaf 0)) : Rooted t :=
  ⟨(norm_cat h.1).1,(all_cat.mp h.2).1⟩

#print axioms preserve_horizontal
#print axioms preserve_vertical
#print axioms preserve_climb
end SCG.F
