import SCGNative

/-! A uniform bound on the special colour for each cofinal slice.
In particular it applies inside payloads and after arbitrarily many resets. -/
namespace SCG.F
variable {j p q n : ℕ} {i : Idx} {a t x y : F} {P : Path}

/-- At indices strictly above j the ordinary node must have a
strictly smaller header than S. The condition is hereditary. -/
def Ceiling (j : ℕ) : F → Prop
  | nil => True
  | node i a t => Ceiling j a ∧ Ceiling j t ∧ (∀ p : ℕ, i = ↑p → j < p → a.hdTop < S)

@[simp] theorem ceiling_nil : Ceiling j nil := trivial

@[simp] theorem ceiling_cat : Ceiling j (x ++ y) ↔ Ceiling j x ∧ Ceiling j y := by
  induction x with
  | nil => simp
  | node i a t _ ih =>
    rw [node_cat,Ceiling,Ceiling,ih]
    tauto

theorem Ceiling.args (h : Ceiling j (node i a t)) : Ceiling j a := h.1
theorem Ceiling.rest (h : Ceiling j (node i a t)) : Ceiling j t := h.2.1
theorem Ceiling.head (h : Ceiling j (node ↑p a t)) (l : j < p) : a.hdTop < S :=
  h.2.2 p rfl l

theorem Ceiling.join (h : Ceiling j (node i a t)) (l : x ≤ a)
    (u : Ceiling j x) (v : Ceiling j y) : Ceiling j (node i x y) :=
  ⟨u,v,fun p e m => ((high_mono ⊤) l).trans_lt (h.2.2 p e m)⟩

theorem Path.ceiling_sub (P : Path) (h : Ceiling j (P.run x)) : Ceiling j x := by
  induction P with
  | hole => exact h
  | skip _ _ _ ih => exact ih h.rest
  | enter _ _ ih => exact ih h.args

theorem Path.ceiling_replace (P : Path) (h : Ceiling j (P.run x)) (l : y ≤ x)
    (u : Ceiling j y) : Ceiling j (P.run y) := by
  induction P with
  | hole => exact u
  | skip _ _ _ ih => exact h.join le_rfl h.args (ih h.rest)
  | enter _ P ih => exact h.join (P.mono l) (ih h.args) ceiling_nil

theorem ceiling_tiles (h : Ceiling j (one i (a ++ leaf 0))) (n : ℕ) :
    Ceiling j (tiles i a n) := by
  induction n with
  | zero => exact ceiling_nil
  | succ _ ih => exact h.join le_cat (ceiling_cat.mp h.args).1 ih

theorem ceiling_stack (h : Ceiling j (one ↑p (P.run (leaf (p+1))))) (n : ℕ) :
    Ceiling j (stack p P n) := by
  induction n with
  | zero => exact ceiling_nil
  | succ n ih =>
    have l := (stack_lt_leaf p P n).le
    exact h.join (P.mono l) (P.ceiling_replace h.args l ih) ceiling_nil

theorem ceiling_climb (hi : Hi ⊤ a) (h : Ceiling j a)
    (n p : ℕ) (l : a < S ∨ p+n ≤ j+1) : Ceiling j (climb p a n) := by
  induction n generalizing p with
  | zero => exact ceiling_nil
  | succ n ih =>
    refine ⟨ceiling_cat.mpr ⟨h,ih (p+1) (l.imp_right (by omega))⟩,ceiling_nil,?_⟩
    intro q e g
    have eq : p = q := WithTop.coe_eq_coe.mp e
    rw [hdTop,(eq_or_cat_lt hi (climb_lo (p+1) n a)).1]
    exact l.resolve_right (by omega)

theorem Sweep.ceiling {f : ℕ → F} (s : Sweep x f) (h : Rooted x) (c : Ceiling j x)
    (n : ℕ) : Ceiling j (f n) := by
  cases s with
  | horizontal P i a =>
    exact P.ceiling_replace c (lt_arg (lt_cat.mpr (by simp [leaf,one]))).le
      (ceiling_tiles (P.ceiling_sub c) _)
  | vertical P p Q li =>
    exact P.ceiling_replace c (one_le_one.mpr (Q.mono (stack_lt_leaf _ _ _).le))
      (ceiling_stack (P.ceiling_sub c) _)
  | marked P p a hi =>
    have u := P.norm_sub h.1
    have l : a < S := by
      apply lt_of_lt_of_le _ u.box.cap
      rw [hdTop,(hi_mark hi).high_eq]
      exact lt_cat.mpr (by simp [mark,one])
    exact P.ceiling_replace c (one_le_one.mpr (cat_le_cat.mpr (climb_lt_marker _ _ _).le))
      (ceiling_climb hi (ceiling_cat.mp (P.ceiling_sub c).args).1 _ _ (.inl l))

theorem Plan.ceiling {f : ℕ → F} (s : Plan x f) (h : Rooted x) (c : Ceiling j x)
    (n : ℕ) : Ceiling j (f n) := by
  cases s with
  | zero => exact (ceiling_cat.mp c).1
  | copy s => exact s.ceiling h c n

theorem ceiling_crown (j p : ℕ) : Ceiling j (crown p) :=
  ⟨⟨ceiling_nil,ceiling_nil,fun _ _ _ => nil_lt_node⟩,ceiling_nil,
    fun _ e => (WithTop.coe_ne_top e.symm).elim⟩

theorem Ceiling.frame (c : Ceiling j x) (l : p ≤ j) : Ceiling j (F.frame p x) :=
  ⟨ceiling_cat.mpr ⟨ceiling_crown _ _,c⟩,ceiling_nil,fun q e m =>
    (m.not_ge ((show p = q from WithTop.coe_eq_coe.mp e) ▸ l)).elim⟩

theorem ceiling_first (n : ℕ) : Ceiling (n+3) (first n) := by
  rw [first,outside_run]
  have c := ceiling_climb (hi_crown 3) (ceiling_crown (n+3) 3) (n+1) 3 (.inr (by omega))
  exact ((c.frame (p := 2) (by omega)).frame (by omega)).frame (by omega)

theorem ceiling_down (h : Rooted x) (g : Rooted y) (l : y < x)
    (c : Ceiling j x) : Ceiling j y := by
  suffices aux : ∀ t : Trees, y < t.val → Ceiling j t.val → Ceiling j y from aux ⟨x,h⟩ l c
  intro t
  induction t using (wellFounded_lt (α := Trees)).induction with
  | h t ih =>
    intro lt u
    obtain ⟨f,s⟩ := t.property.plan (nil_le.trans_lt lt).ne'
    obtain ⟨n,m⟩ := s.cofinal t.property g lt
    have cc := s.ceiling t.property u n
    rcases m.lt_or_eq with r|r
    · exact ih ⟨f n,s.rooted t.property n⟩ (s.lt n) r cc
    exact r.symm ▸ cc

theorem below_first (n : ℕ) (h : Rooted x) (l : x < first n) : Ceiling (n+3) x :=
  ceiling_down (first_rooted n) h l (ceiling_first n)

#print axioms below_first

end SCG.F
