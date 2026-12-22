import SCGDecode

namespace SCG.F
variable {i j : Idx} {p q n : ℕ} {a b c t u v x y z : F}

def ReadOn (n : ℕ) : Prop :=
  ∀ ⦃x y : F⦄, x.count + y.count ≤ n → Physical x → Physical y → x < y → decode x < decode y

theorem ReadOn.mono (r : ReadOn n) (s : x.count + y.count ≤ n)
    (nx : Physical x) (ny : Physical y) (h : x ≤ y) : decode x ≤ decode y := by
  rcases h.lt_or_eq with l|rfl
  · exact (r s nx ny l).le
  exact le_rfl

theorem head_count (x : F) : x.hdTop.count ≤ x.count := high_count _ _
theorem kids_count (x : F) : x.kids.count ≤ x.count := low_count _ _
theorem head_kids_count (x : F) : x.hdTop.count + x.kids.count = x.count := count_split _ _
theorem kids_cons_count (e : x.kids = node i a t) :
    x.hdTop.count + (a.count + t.count + 1) = x.count := by
  have q := head_kids_count x
  rwa [e,count_node] at q

theorem ReadOn.head_eq (r : ReadOn n) {a : F} {p : ℕ} (s : a.count ≤ n)
    (na : Physical a) (h : Box p a) (l : a.hdTop < crown (p+1)) :
    (arg ↑p a).hdTop = decode a.hdTop := by
  rw [head_arg h]
  apply max_eq_left
  have nk : Physical a.kids := na.low ⊤
  have m := h.lift l
  generalize e : a.kids = k at nk m ⊢
  cases k with
  | nil => exact nil_le
  | node i b t =>
    rw [decode_node]
    by_cases w : i = ↑(p+1)
    · subst i
      rw [reserve_succ,hdTop,high_high le_top]
      have cnt := kids_cons_count e
      have l' : b.hdTop < crown (p+1+1) :=
        ((m.1 rfl).trans_lt l).trans (crown_strict (Nat.lt_succ_self _))
      have g := ReadOn.head_eq r (by omega : b.count ≤ n) nk.args nk.box l'
      have d := head_count b
      exact g.le.trans (r.mono (by omega) (nk.args.high ⊤) (na.high ⊤) (m.1 rfl))
    rw [reserve_ne w]
    exact nil_le
termination_by a.count
decreasing_by
  have := kids_cons_count e
  omega

theorem ReadOn.arg (r : ReadOn n) (s : x.count + y.count ≤ n) (nx : Physical x)
    (ny : Physical y) (hx : Shape i x) (hy : Shape i y) (lt : x < y) :
    F.arg i x < F.arg i y := by
  cases i using WithTop.recTopCoe with
  | top => exact r s nx ny lt
  | coe p =>
    change Box p x at hx
    change Box p y at hy
    have l : x.hdTop ≤ y.hdTop := high_mono _ lt.le
    rcases l.lt_or_eq with g|g
    · apply lt_of_high_lt (i := ⊤)
      have h := r.head_eq (by omega) nx hx (g.trans_le hy.limit)
      have a := head_count x
      have b := head_count y
      exact h.trans_lt ((r (x := x.hdTop) (y := y.hdTop) (by omega) (nx.high ⊤) (ny.high ⊤) g).trans_le (head_arg_ge hy))
    have k : x.kids < y.kids := by
      have w : x.hdTop ++ x.kids < y.hdTop ++ y.kids := by
        simpa only [hdTop,kids,high_low] using lt
      rwa [g,cat_lt_cat] at w
    rw [arg_coe,arg_coe,g]
    have a := kids_count x
    have b := kids_count y
    exact fill_strict_right (hi_decode.mpr (hi_high _ _))
      (r (by omega) (nx.low ⊤) (ny.low ⊤) k)
      (atMost_decode.mpr hx.child) (atMost_decode.mpr hy.child)

theorem read_on (n : ℕ) : ReadOn n := by
  induction n with
  | zero =>
    intro x y s _ _ l
    cases x <;> cases y <;> simp at s l
  | succ n ih =>
    intro x y s nx ny l
    cases y with
    | nil => exact (not_lt_nil l).elim
    | node j b u =>
      cases x with
      | nil => exact nil_lt_node
      | node i a t =>
        simp only [count_node] at s
        rw [decode_node,decode_node]
        rcases node_lt_iff.mp l with q|⟨rfl,q|⟨rfl,q⟩⟩
        · exact lt_idx q
        · exact lt_arg (ih.arg (by omega) nx.args ny.args nx.hd ny.hd q)
        · exact node_lt_node_same.mpr (ih (by omega) nx.rest ny.rest q)

theorem decode_strict (nx : Physical x) (ny : Physical y) (h : x < y) : decode x < decode y :=
  read_on _ le_rfl nx ny h

theorem decode_mono (nx : Physical x) (ny : Physical y) (h : x ≤ y) : decode x ≤ decode y :=
  (read_on _).mono le_rfl nx ny h

theorem arg_strict (nx : Physical x) (ny : Physical y) (hx : Shape i x)
    (hy : Shape i y) (h : x < y) : arg i x < arg i y :=
  (read_on _).arg le_rfl nx ny hx hy h

theorem decode_under (nx : Physical x) (ny : Physical (one i y))
    (h : Under (one i y) x) : Under (one i (arg i y)) (decode x) := by
  apply all_decode.mpr
  apply (all_and.mpr ⟨h,nx.all⟩).imp
  rintro j b ⟨l,g,m⟩
  exact decode_mono (norm_one.mpr ⟨g,m⟩) ny l

#print axioms decode_strict
end SCG.F
