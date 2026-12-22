import SCGDecodeOrder

/-! A single layer of the encoding. The special case always passes its input
to the next level, even at the least element with this marker. This variant
is used only strictly below E. -/
namespace SCG.F
variable {i j : Idx} {p q : ℕ} {a b c t u v x y z : F}

abbrev pivot (p : ℕ) := high (cut p)
abbrev tailAt (p : ℕ) := low (cut p)
def front (p : ℕ) (x : F) := min x.hdTop (crown (p+1))

def regular (p : ℕ) (x : F) : F :=
  if x.hdTop < pivot p x then
    max (tailAt p x) (node ↑(p+1) (pivot p x) (tailAt p x))
  else tailAt p x

def body (p : ℕ) (x : F) : F :=
  if crown (p+1) ≤ x.hdTop then one ↑(p+1) x else regular p x

def stair (p : ℕ) (x : F) : F := front p x ++ body p x

def layer (i : Idx) (x : F) : F :=
  WithTop.recTopCoe (C := fun _ => F) x (fun p => stair p x) i

@[simp] theorem layer_top : layer ⊤ x = x := rfl
@[simp] theorem layer_coe : layer ↑p x = stair p x := rfl

theorem hi_crown (p : ℕ) : Hi ⊤ (crown p) := all_one.mpr le_rfl

theorem front_hi (p : ℕ) (a : F) : Hi ⊤ (front p a) := by
  unfold front
  rcases le_total a.hdTop (crown (p+1)) with l|l
  · rw [min_eq_left l]
    exact hi_high _ _
  rw [min_eq_right l]
  exact hi_crown _

theorem front_le (p : ℕ) (a : F) : front p a ≤ a.hdTop := min_le_left _ _
theorem front_limit (p : ℕ) (a : F) : front p a ≤ crown (p+1) := min_le_right _ _

theorem front_mono (p : ℕ) : Monotone (front p) :=
  fun _ _ h => min_le_min (high_mono _ h) le_rfl

theorem front_of_lt (l : a.hdTop < crown (p+1)) : front p a = a.hdTop :=
  min_eq_left l.le

theorem front_of_le (l : crown (p+1) ≤ a.hdTop) : front p a = crown (p+1) :=
  min_eq_right l

theorem front_lt_iff : front p a < crown (p+1) ↔ a.hdTop < crown (p+1) := by
  rcases lt_or_ge a.hdTop (crown (p+1)) with l|l
  · rw [front_of_lt l]
  rw [front_of_le l]
  exact iff_of_false (lt_irrefl _) l.not_gt

theorem body_of_lt (l : a.hdTop < crown (p+1)) : body p a = regular p a :=
  if_neg l.not_ge

theorem body_of_le (l : crown (p+1) ≤ a.hdTop) : body p a = one ↑(p+1) a :=
  if_pos l

theorem tail_bound (n : OT a) (p : ℕ) : AtMost ↑(p+1) (tailAt p a) :=
  atMost_cut (n.lo_low _)

theorem regular_cases (p : ℕ) (a : F) :
    regular p a = tailAt p a ∨
    a.hdTop < pivot p a ∧ tailAt p a ≤ node ↑(p+1) (pivot p a) (tailAt p a) ∧
      regular p a = node ↑(p+1) (pivot p a) (tailAt p a) := by
  unfold regular
  split
  next h =>
    rcases le_total (tailAt p a) (node ↑(p+1) (pivot p a) (tailAt p a)) with l|l
    · exact .inr ⟨h,l,max_eq_right l⟩
    exact .inl (max_eq_left l)
  exact .inl rfl

theorem body_bound (n : OT a) (p : ℕ) : AtMost ↑(p+1) (body p a) := by
  rcases lt_or_ge a.hdTop (crown (p+1)) with g|g
  · rw [body_of_lt g]
    rcases regular_cases p a with h|⟨_,_,h⟩
    · rw [h]
      exact tail_bound n p
    rw [h]
    exact ⟨le_rfl,tail_bound n p⟩
  rw [body_of_le g]
  exact all_one.mpr le_rfl

theorem body_lo (n : OT a) (p : ℕ) : Lo ⊤ (body p a) :=
  (body_bound n p).lo (WithTop.coe_lt_top _)

theorem stair_head (n : OT a) (p : ℕ) : (stair p a).hdTop = front p a :=
  (eq_or_cat_lt (front_hi p a) (body_lo n p)).1

theorem stair_kids (n : OT a) (p : ℕ) : (stair p a).kids = body p a :=
  (eq_or_cat_lt (front_hi p a) (body_lo n p)).2

theorem hd_le_pivot (p : ℕ) (x : F) : x.hdTop ≤ pivot p x := by
  have l := high_le ⊤ (high (cut p) x)
  rwa [high_high le_top] at l

theorem tail_below_insert (na : OT a) (h : Clear ↑p a) (l : pivot p a < pivot p b) :
    tailAt p a < node ↑(p+1) (pivot p b) t := by
  have g := tail_bound na p
  generalize e : tailAt p a = x at g ⊢
  cases x with
  | nil => exact nil_lt_node
  | node j y z =>
    rcases g.1.lt_or_eq with m|m
    · exact lt_idx m
    subst j
    have w : Hit ↑p (tailAt p a) y := by
      rw [e]
      exact .root (WithTop.coe_le_coe.mpr (Nat.le_succ _))
    have r := (high_mono (cut p) (h w.full').le).trans_lt l
    apply lt_arg
    apply lt_of_high_lt (i := cut p)
    rwa [(hi_high (cut p) b).high_eq]

theorem regular_strict (na : OT a) (ca : Clear ↑p a) (e : a.hdTop = b.hdTop) (l : a < b) :
    regular p a < regular p b := by
  have ab : pivot p a ≤ pivot p b := high_mono _ l.le
  rcases ab.lt_or_eq with u|u
  · have bl := (hd_le_pivot p a).trans_lt u
    rw [e] at bl
    have t := tail_below_insert (t := tailAt p b) na ca u
    have r : node ↑(p+1) (pivot p a) (tailAt p a) <
        node ↑(p+1) (pivot p b) (tailAt p b) := lt_arg u
    unfold regular
    rw [if_pos bl]
    split
    · exact (max_lt t r).trans_le (le_max_right _ _)
    exact t.trans_le (le_max_right _ _)
  have tl : tailAt p a < tailAt p b := by
    have w : pivot p a ++ tailAt p a < pivot p b ++ tailAt p b := by
      simpa only [pivot,tailAt,high_low] using l
    rwa [u,cat_lt_cat] at w
  unfold regular
  rw [e,u]
  split
  · exact max_lt (tl.trans_le (le_max_left _ _))
      ((node_lt_node_same.mpr tl).trans_le (le_max_right _ _))
  exact tl

theorem stair_strict (na : OT a) (ca : Clear ↑p a) (l : a < b) : stair p a < stair p b := by
  rcases (front_mono p l.le).lt_or_eq with d|d
  · exact cat_lt_of_cut (front_hi p a) (front_hi p b) d (body_lo na p)
  unfold stair
  rw [d,cat_lt_cat]
  rcases lt_or_ge b.hdTop (crown (p+1)) with s|s
  · have r := (high_mono ⊤ l.le).trans_lt s
    rw [front_of_lt r,front_of_lt s] at d
    rw [body_of_lt r,body_of_lt s]
    exact regular_strict na ca d l
  have m : crown (p+1) ≤ a.hdTop := (front_of_le s).symm.le.trans (d.ge.trans (front_le p a))
  rw [body_of_le m,body_of_le s]
  exact one_lt_one.mpr l

theorem layer_strict (na : OT a) (ca : Clear i a) (l : a < b) : layer i a < layer i b := by
  cases i using WithTop.recTopCoe with
  | top => exact l
  | coe p => exact stair_strict na ca l

#print axioms layer_strict
end SCG.F
