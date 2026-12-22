import HardyDelay

namespace SCG.Hardy
open scoped Classical
noncomputable section

open F
variable {x y a b t : F} {k : ℕ} {i : Idx}

abbrev next (x : F) := x ++ leaf 0

theorem next_lt (x : F) : x < next x := lt_cat.mpr (by simp [leaf,one])

theorem next_strict : StrictMono next := by
  intro x y h
  exact (le_of_not_gt (fun t => h.not_ge (lt_cat_leaf0 t))).trans_lt (next_lt y)

theorem next_phys (h : Physical x) : Physical (next x) := by
  apply h.cat (physical_leaf _)
  apply all_visible
  intro i a _
  apply all_one.mpr
  rcases (zero_idx_le i).lt_or_eq with l|l
  · exact (lt_idx l).le
  subst i
  exact one_le_one.mpr nil_le

theorem next_cut (h : Physical x) :
    (next x).hdTop = x.hdTop ∧ (next x).kids = next x.kids := by
  have m : Lo ⊤ (next x.kids) :=
    all_cat.mpr ⟨h.lo_low ⊤,all_one.mpr (WithTop.coe_lt_top _)⟩
  have g := eq_or_cat_lt (hi_high ⊤ x) m
  have e : high ⊤ x ++ next x.kids = next x := by
    rw [next,← cat_assoc,kids,high_low]
  rw [e] at g
  exact g

theorem next_box (h : Physical x) (v : F.Box 0 x) : F.Box 0 (next x) := by
  obtain ⟨a,b⟩ := next_cut h
  refine ⟨a.le.trans v.cap,a.le.trans v.limit,?_,?_,?_⟩
  · rw [b]
    exact all_cat.mpr ⟨v.child,all_one.mpr (zero_idx_le _)⟩
  · rw [a,b]
    intro u
    refine all_cat.mpr ⟨v.lift u,all_one.mpr ?_⟩
    intro f
    exact ((coe_lt_succ 0).ne f).elim
  intro z w
  rcases walk_cat.mp w with w|w
  · exact (v.smaller w).trans (next_lt _)
  rcases walk_node.mp w with ⟨_,⟨_,rfl⟩|h⟩|h
  · exact nil_le.trans_lt (next_lt _)
  · exact (not_walk_nil h).elim
  exact (not_walk_nil h).elim

def raise (x : F) := next (next (next x))

theorem raise_strict : StrictMono raise := next_strict.comp (next_strict.comp next_strict)

theorem raise_card (x : F) : (raise x).count = x.count + 3 := by
  simp [raise,next,leaf]

theorem raise_phys (h : Physical x) : Physical (raise x) :=
  next_phys (next_phys (next_phys h))

theorem raise_box (h : Physical x) (v : F.Box 0 x) : F.Box 0 (raise x) :=
  next_box (next_phys (next_phys h)) (next_box (next_phys h) (next_box h v))

theorem small_root : Physical (one lo small) := by
  apply norm_one.mpr
  exact ⟨next_box (physical_leaf 0) (next_box norm_nil (box_nil 0)),next_phys (physical_leaf 0)⟩

theorem small_lt (x : F) : small < raise x :=
  (show small < raise nil from next_lt small).trans_le (raise_strict.monotone nil_le)

theorem small_card : small.count = 2 := rfl

/-- At every top-level root append three zero leaves to the argument.
A finite number of ω² summands still fits strictly between any two images. -/
def stretch : F → F
  | nil => nil
  | node i a t => node i (raise a) (stretch t)

theorem stretch_size (x : F) : (stretch x).count ≤ 4*x.count := by
  induction x with
  | nil => simp [stretch]
  | node i a t _ ih =>
    rw [stretch,count_node,count_node,raise_card]
    omega

theorem lower_small (x : F) (h : x ≠ nil) (k : ℕ) : padTail k < stretch x := by
  cases x with
  | nil => contradiction
  | node i a t =>
    cases k with
    | zero => exact nil_lt_node
    | succ k =>
      rcases (zero_idx_le i).lt_or_eq with l|l
      · exact lt_idx l
      subst i
      exact lt_arg (small_lt _)

theorem spaced {x y : F} (h : x < y) (k : ℕ) : stretch x ++ padTail k < stretch y := by
  induction x generalizing y with
  | nil => exact lower_small y (nil_lt_iff.mp h) k
  | node i a t _ ih =>
    cases y with
    | nil => exact (not_lt_nil h).elim
    | node j b u =>
      rcases node_lt_iff.mp h with l|⟨rfl,l|⟨rfl,l⟩⟩
      · exact lt_idx l
      · exact lt_arg (raise_strict l)
      exact node_lt_node_same.mpr (ih l)

theorem stretch_strict : StrictMono stretch := by
  intro x y h
  exact le_cat.trans_lt (spaced h 0)

theorem stretch_under (v : Under (one i a) t) : Under (one i (raise a)) (stretch t) := by
  induction t with
  | nil => exact all_nil
  | node j b t _ ih => exact ⟨stretch_strict.monotone v.1,ih v.2⟩

theorem stretch_root (h : Rooted x) : Rooted (stretch x) := by
  induction x with
  | nil => exact h
  | node i a t _ ih =>
    obtain rfl : i = lo := le_antisymm h.2.1 (zero_idx_le _)
    have g := ih ⟨h.1.rest,h.2.2⟩
    exact ⟨⟨raise_box h.1.args h.1.box,raise_phys h.1.args,stretch_under h.1.under,g.1⟩,
      le_rfl,g.2⟩

theorem stretch_room (h : Rooted x) (k : ℕ) : Rooted (stretch x ++ padTail k) := by
  refine ⟨(stretch_root h).1.cat (physical_tiles small_root k) ?_,
    all_cat.mpr ⟨(stretch_root h).2,tiles_all le_rfl k⟩⟩
  induction x with
  | nil => exact all_nil
  | node i a t _ ih =>
    obtain rfl : i = lo := le_antisymm h.2.1 (zero_idx_le _)
    exact ⟨tiles_all (one_le_one.mpr (small_lt _).le) k,ih ⟨h.1.rest,h.2.2⟩⟩

theorem room_count (x : F) (k : ℕ) : (stretch x ++ padTail k).count ≤ 4*x.count+3*k := by
  rw [count_cat,padTail,tile_count,small_card]
  exact Nat.add_le_add_right (stretch_size x) _

#print axioms spaced
#print axioms stretch_room
#print axioms room_count

end
end SCG.Hardy
