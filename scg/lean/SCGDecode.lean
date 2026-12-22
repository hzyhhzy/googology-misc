import SCGShape

/-! Decoding of the physical forests into Buchholz syntax. -/
namespace SCG.F

variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F}
  {P Q : Idx → F → Prop}

/-- The finite-index children of a p-node stop at p+1. -/
abbrev cut (p : ℕ) : Idx := ↑(p+2)

theorem lo_cut (h : AtMost ↑(p+1) x) : Lo (cut p) x :=
  h.imp fun _ _ m => idx_lt_succ_iff.mpr m

theorem atMost_cut (h : Lo (cut p) x) : AtMost ↑(p+1) x :=
  h.imp fun _ _ m => idx_lt_succ_iff.mp m

def reserve (p : ℕ) : F → F
  | nil => nil
  | node j b _ => if j = ↑(p+1) then high (cut p) b else nil

def fill (p : ℕ) (h t : F) := max h (reserve p t) ++ t

def augment (i : Idx) (a : F) : F :=
  WithTop.recTopCoe (C := fun _ => F) a (fun p => fill p a.hdTop a.kids) i

def decode : F → F
  | nil => nil
  | node i a t => node i (augment i (decode a)) (decode t)

def arg (i : Idx) (a : F) := augment i (decode a)

@[simp] theorem decode_nil : decode nil = nil := rfl
@[simp] theorem decode_node : decode (node i a t) = node i (arg i a) (decode t) := rfl
@[simp] theorem arg_top : arg ⊤ a = decode a := rfl
@[simp] theorem decode_cat : decode (x ++ y) = decode x ++ decode y := by
  induction x <;> simp_all

@[simp] theorem decode_high (i : Idx) : decode (high i x) = high i (decode x) := by
  induction x with
  | nil => rfl
  | node j a t _ ih =>
    rcases lt_or_ge j i with l|l
    · rw [high_of_lt l, decode_node, high_of_lt l, decode_nil]
    · rw [high_of_le l, decode_node, decode_node, high_of_le l, ih]

@[simp] theorem decode_low (i : Idx) : decode (low i x) = low i (decode x) := by
  induction x with
  | nil => rfl
  | node j a t _ ih =>
    rcases lt_or_ge j i with l|l
    · rw [low_of_lt l, decode_node, low_of_lt l]
    · rw [low_of_le l, decode_node, low_of_le l, ih]

theorem arg_coe : arg ↑p a = fill p (decode a.hdTop) (decode a.kids) := by
  rw [hdTop,kids,decode_high,decode_low]
  rfl

theorem all_decode : All P (decode x) ↔ All (fun i a => P i (arg i a)) x := by
  induction x <;> simp_all

@[simp] theorem lo_decode : Lo i (decode x) ↔ Lo i x := all_decode
@[simp] theorem hi_decode : Hi i (decode x) ↔ Hi i x := all_decode
@[simp] theorem atMost_decode : AtMost i (decode x) ↔ AtMost i x := all_decode

@[simp] theorem reserve_nil : reserve p nil = nil := rfl
@[simp] theorem reserve_succ : reserve p (node ↑(p+1) a t) = high (cut p) a := if_pos rfl
theorem reserve_ne (h : i ≠ ↑(p+1)) : reserve p (node i a t) = nil := if_neg h

theorem reserve_hi (p : ℕ) (x : F) : Hi (cut p) (reserve p x) := by
  cases x with
  | nil => exact all_nil
  | node j b u =>
    rw [reserve]
    split
    · exact hi_high _ _
    · exact all_nil

theorem reserve_mono (l : x ≤ y) (hy : AtMost ↑(p+1) y) : reserve p x ≤ reserve p y := by
  cases x with
  | nil => exact nil_le
  | node i a t =>
    cases y with
    | nil => simp at l
    | node j b u =>
      by_cases e : i = ↑(p+1)
      · subst i
        have f := le_antisymm hy.1 (idx_le l)
        subst j
        rw [reserve_succ,reserve_succ]
        exact high_mono _ (arg_le l)
      rw [reserve_ne e]
      exact nil_le

theorem Hi.max (h : Hi i x) (g : Hi i y) : Hi i (max x y) := by
  rcases le_total x y with l|l
  · rwa [max_eq_right l]
  · rwa [max_eq_left l]

theorem fill_high (h : Hi ⊤ a) (l : AtMost ↑(p+1) t) :
    high (cut p) (fill p a t) = max a (reserve p t) :=
  (eq_or_cat_lt ((h.mono le_top).max (reserve_hi p t)) (lo_cut l)).1

theorem fill_lo (h : Hi ⊤ a) (l : AtMost ↑(p+1) t) :
    low (cut p) (fill p a t) = t :=
  (eq_or_cat_lt ((h.mono le_top).max (reserve_hi p t)) (lo_cut l)).2

theorem fill_head (h : Hi ⊤ a) (l : AtMost ↑(p+1) t) :
    (fill p a t).hdTop = max a (reserve p t).hdTop := by
  unfold hdTop
  rw [← high_high (show cut p ≤ ⊤ from le_top),fill_high h l]
  rcases le_total a (reserve p t) with e|e
  · rw [max_eq_right e, max_eq_right (show a ≤ high ⊤ (reserve p t) from
      h.high_eq.ge.trans (high_mono _ e))]
  · rw [max_eq_left e, max_eq_left ((high_le _ _).trans e), h.high_eq]

theorem head_arg (h : Box p a) :
    (arg ↑p a).hdTop = max (decode a.hdTop) (reserve p (decode a.kids)).hdTop := by
  rw [arg_coe]
  exact fill_head (hi_decode.mpr (hi_high _ _)) (atMost_decode.mpr h.child)

theorem head_arg_ge (h : Box p a) : decode a.hdTop ≤ (arg ↑p a).hdTop := by
  rw [head_arg h]
  exact le_max_left _ _

theorem fill_strict_right (h : Hi ⊤ a) (lt : t < u) (l : AtMost ↑(p+1) t)
    (r : AtMost ↑(p+1) u) : fill p a t < fill p a u := by
  have ml := max_le_max (le_refl a) (reserve_mono lt.le r)
  rcases ml.lt_or_eq with m|m
  · exact cat_lt_of_cut ((h.mono le_top).max (reserve_hi p t))
      ((h.mono le_top).max (reserve_hi p u)) m (lo_cut l)
  unfold fill
  rw [m,cat_lt_cat]
  exact lt

@[simp] theorem arg_nil (i : Idx) : arg i nil = nil := by
  cases i using WithTop.recTopCoe with
  | top => rfl
  | coe p => rw [arg_coe]; rfl

@[simp] theorem decode_leaf (p : ℕ) : decode (leaf p) = leaf p := by simp [leaf,one]
@[simp] theorem decode_crown (p : ℕ) : decode (crown p) = crown p := by simp [crown,leaf,one]

theorem crown_strict (h : p < q) : crown p < crown q :=
  one_lt_one.mpr (lt_idx (WithTop.coe_lt_coe.mpr h))

theorem decode_lt_leaf (h : a < leaf p) : decode a < leaf p := by
  cases a with
  | nil => exact nil_lt_node
  | node i a t =>
    rcases node_lt_iff.mp h with l|⟨rfl,l⟩
    · exact lt_idx l
    · simp at l

theorem decode_lt_crown (h : a < crown p) : decode a < crown p := by
  cases a with
  | nil => exact nil_lt_node
  | node i a t =>
    rcases node_lt_iff.mp h with l|⟨rfl,l|⟨_,l⟩⟩
    · exact lt_idx l
    · exact lt_arg (decode_lt_leaf l)
    · exact (not_lt_nil l).elim

theorem decode_le_crown (h : a ≤ crown p) : decode a ≤ crown p := by
  rcases h.lt_or_eq with l|rfl
  · exact (decode_lt_crown l).le
  exact (decode_crown p).le

theorem arg_cap {a : F} {p : ℕ} (n : Physical a) (h : Box p a) : (arg ↑p a).hdTop ≤ S := by
  rw [head_arg h]
  refine max_le (decode_le_crown h.cap) ?_
  have nk := n.low ⊤
  generalize e : a.kids = k
  change Physical a.kids at nk
  rw [e] at nk
  cases k with
  | nil => exact nil_le
  | node i b t =>
    rw [decode_node]
    by_cases l : i = ↑(p+1)
    · subst i
      rw [reserve_succ,hdTop,high_high le_top]
      exact arg_cap nk.args nk.box
    rw [reserve_ne l]
    exact nil_le
termination_by a.count
decreasing_by
  have g := low_count ⊤ a
  change a.kids.count ≤ a.count at g
  rw [e, count_node] at g
  omega

end SCG.F
