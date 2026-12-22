import SCGCut

/-! Buchholz 1986 §2. In particular the membership test for Gᵢ traverses
precisely the roots with index at least i, keeping the same i throughout. -/
namespace SCG.F

variable {i j k : Idx} {a b c t u v x y z : F}
  {P Q : Idx → F → Prop}

def Norm (P : Idx → F → Prop) : F → Prop
  | nil => True
  | node i a t => P i a ∧ Norm P a ∧ Under (one i a) t ∧ Norm P t

@[simp] theorem norm_nil : Norm P nil := trivial
theorem norm_node : Norm P (node i a t) ↔
    P i a ∧ Norm P a ∧ Under (one i a) t ∧ Norm P t := Iff.rfl

@[simp] theorem norm_one : Norm P (one i a) ↔ P i a ∧ Norm P a := by
  simp [one, norm_node, Under]

theorem Norm.hd (h : Norm P (node i a t)) : P i a := h.1
theorem Norm.args (h : Norm P (node i a t)) : Norm P a := h.2.1
theorem Norm.rest (h : Norm P (node i a t)) : Norm P t := h.2.2.2
theorem Norm.under (h : Norm P (node i a t)) : Under (one i a) t := h.2.2.1
theorem Norm.first (h : Norm P (node i a t)) : Norm P (one i a) :=
  norm_one.mpr ⟨h.hd,h.args⟩

theorem Norm.atMost (h : Norm P (node i a t)) : AtMost i (node i a t) :=
  ⟨le_rfl,h.under.atMost⟩

theorem Norm.all (h : Norm P x) : All (fun i a => P i a ∧ Norm P a) x := by
  induction x with
  | nil => trivial
  | node i a t _ ih => exact ⟨⟨h.hd,h.args⟩,ih h.rest⟩

theorem Norm.cat (hx : Norm P x) (hy : Norm P y)
    (cross : x.All fun i a => Under (one i a) y) : Norm P (x ++ y) := by
  induction x with
  | nil => exact hy
  | node i a t _ ih =>
    exact ⟨hx.hd,hx.args,all_cat.mpr ⟨hx.under,cross.1⟩,ih hx.rest cross.2⟩

theorem Norm.cat_cut (hx : Norm P x) (hy : Norm P y) (hi : Hi i x) (lo : Lo i y) :
    Norm P (x ++ y) :=
  hx.cat hy (hi.imp fun _ _ ij => (lo.mono ij).under)

theorem norm_cat (h : Norm P (x ++ y)) : Norm P x ∧ Norm P y := by
  induction x with
  | nil => exact ⟨trivial,h⟩
  | node i a t _ ih =>
    rw [node_cat] at h
    obtain ⟨ht,hy⟩ := ih h.rest
    exact ⟨⟨h.hd,h.args,(all_cat.mp h.under).1,ht⟩,hy⟩

theorem Norm.split (h : Norm P x) (i : Idx) : Norm P (high i x) ∧ Norm P (low i x) :=
  norm_cat (by simpa only [high_low] using h : Norm P (high i x ++ low i x))

theorem Norm.high (h : Norm P x) (i : Idx) : Norm P (F.high i x) := (h.split i).1
theorem Norm.low (h : Norm P x) (i : Idx) : Norm P (F.low i x) := (h.split i).2

theorem Norm.lo_low (h : Norm P x) (i : Idx) : Lo i (F.low i x) := by
  induction x with
  | nil => trivial
  | node j a t _ ih =>
    rcases lt_or_ge j i with l|l
    · rw [low_of_lt l]
      exact h.atMost.lo l
    rw [low_of_le l]
    exact ih h.rest

theorem Norm.under_of_le (h : Norm P x) (l : x ≤ node i a t) : Under (one i a) x := by
  cases x with
  | nil => trivial
  | node j b u =>
    have e : one j b ≤ one i a := by
      rcases (idx_le l).lt_or_eq with q|rfl
      · exact (lt_idx q).le
      exact one_le_one.mpr (arg_le l)
    exact ⟨e,h.under.mono e⟩

theorem Norm.lo_of_lt (h : Norm P x) (l : x < one i nil) : Lo i x := by
  cases x with
  | nil => trivial
  | node j b u =>
    have ji := idx_le l.le
    rcases ji.lt_or_eq with q|rfl
    · exact h.atMost.lo q
    simp [one] at l

/-- Hit i a b means b ∈ Gᵢ(a). -/
inductive Hit (i : Idx) : F → F → Prop
  | root {j : Idx} {a t : F} : i ≤ j → Hit i (node j a t) a
  | down {j : Idx} {a t b : F} : i ≤ j → Hit i a b → Hit i (node j a t) b
  | next {j : Idx} {a t b : F} : Hit i t b → Hit i (node j a t) b

@[simp] theorem not_hit_nil : ¬ Hit i nil a := by intro h; cases h

theorem hit_node : Hit i (node j a t) b ↔
    i ≤ j ∧ (b = a ∨ Hit i a b) ∨ Hit i t b := by
  constructor
  · intro h
    cases h with
    | root l => exact .inl ⟨l,.inl rfl⟩
    | down l h => exact .inl ⟨l,.inr h⟩
    | next h => exact .inr h
  · rintro (⟨l,rfl|h⟩|h)
    · exact .root l
    · exact .down l h
    · exact .next h

@[simp] theorem hit_cat : Hit i (x ++ y) b ↔ Hit i x b ∨ Hit i y b := by
  induction x with
  | nil => simp
  | node j a t _ ih => simp only [node_cat, hit_node, ih, or_assoc]

theorem Hit.mono (h : Hit j x y) (l : i ≤ j) : Hit i x y := by
  induction h with
  | root m => exact .root (l.trans m)
  | down m _ ih => exact .down (l.trans m) ih
  | next _ ih => exact .next ih

theorem Hit.count_lt (h : Hit i x y) : y.count < x.count := by
  induction h <;> simp only [count_node] <;> omega

theorem Hit.full (h : Hit i (high j x) y) : Hit i x y := by
  have e := (hit_cat (y := low j x)).mpr (.inl h)
  rwa [high_low] at e

theorem Hit.full' (h : Hit i (low j x) y) : Hit i x y := by
  have e := (hit_cat (x := high j x)).mpr (.inr h)
  rwa [high_low] at e

theorem Hit.norm (h : Hit i x y) (n : Norm P x) : Norm P y := by
  induction h with
  | root => exact n.args
  | down _ _ ih => exact ih n.args
  | next _ ih => exact ih n.rest

theorem Hit.not_lo (h : Hit i x y) (l : Lo i x) : False := by
  induction h with
  | root k | down k => exact k.not_gt l.1
  | next _ ih => exact ih l.2

def Clear (i : Idx) (x : F) := ∀ ⦃y⦄, Hit i x y → y < x

abbrev OT := Norm Clear

@[simp] theorem clear_nil : Clear i nil := by intro y h; cases h
theorem Lo.clear (h : Lo i x) : Clear i x := fun _ g => (g.not_lo h).elim
theorem Clear.mono (h : Clear i x) (l : i ≤ j) : Clear j x := fun _ g => h (g.mono l)
theorem Clear.left (h : Clear i (x ++ y)) : Clear i x := by
  intro z g
  exact lt_cat_of_count (h (hit_cat.mpr (.inl g))) g.count_lt

theorem Clear.high (h : Clear i x) (j : Idx) : Clear i (F.high j x) :=
  (show Clear i (F.high j x ++ low j x) by rwa [high_low]).left

abbrev leaf (p : ℕ) := one (↑p) nil
abbrev crown (p : ℕ) := one ⊤ (leaf p)
abbrev S := crown 3
abbrev R := S ++ one ⊤ nil
abbrev E := one (↑(0 : ℕ)) R

def Segment := { a : F // OT a ∧ a < E }

theorem ot_leaf (p : ℕ) : OT (leaf p) :=
  norm_one.mpr ⟨clear_nil,norm_nil⟩
theorem ot_crown (p : ℕ) : OT (crown p) :=
  norm_one.mpr ⟨Lo.clear (i := ⊤) (all_one.mpr (WithTop.coe_lt_top p)), ot_leaf p⟩

theorem ot_R : OT R := by
  apply (ot_crown 3).cat (norm_one.mpr ⟨clear_nil,norm_nil⟩)
  exact all_one.mpr (all_one.mpr (one_le_one.mpr nil_le))

theorem ot_E : OT E := by
  refine norm_one.mpr ⟨?_,ot_R⟩
  intro b h
  simp only [R, S, crown, leaf, one, node_cat, nil_cat, hit_node, not_hit_nil, or_false] at h
  rcases h with ⟨_,rfl|⟨_,rfl⟩⟩|⟨_,rfl⟩
  · exact lt_idx (WithTop.coe_lt_top 3)
  · exact nil_lt_node
  · exact nil_lt_node

theorem lt_R_of_head_le (h : high ⊤ a ≤ S) : a < R :=
  lt_of_high_lt (i := ⊤) (h.trans_lt (by
    unfold R
    rw [Hi.high_eq (show Hi ⊤ (S ++ one ⊤ nil) from
      all_cat.mpr ⟨all_one.mpr le_rfl,all_one.mpr le_rfl⟩)]
    exact lt_cat.mpr (by simp [one])))

theorem Hi.le_S_of_lt_R (hi : Hi ⊤ a) (lt : a < R) : a ≤ S := by
  cases a with
  | nil => exact nil_le
  | node i x t =>
    have e := top_le_iff.mp hi.1
    subst i
    change node ⊤ x t < node ⊤ (leaf 3) (one ⊤ nil) at lt
    rw [node_lt_node] at lt
    rcases lt with l|⟨rfl,l⟩
    · exact (lt_arg l).le
    cases t with
    | nil => exact le_rfl
    | node j b u =>
      have e := top_le_iff.mp hi.2.1
      subst j
      simp [one] at l

theorem head_le_of_lt_R (h : a < R) : high ⊤ a ≤ S :=
  (hi_high ⊤ a).le_S_of_lt_R ((high_le ⊤ a).trans_lt h)

theorem no_top_under_leaf {p : ℕ} (ot : OT a) (h : a ≤ leaf p) : Lo ⊤ a :=
  (show AtMost (↑p) a from (ot.under_of_le h).atMost).lo (WithTop.coe_lt_top _)

#print axioms ot_E

end SCG.F
