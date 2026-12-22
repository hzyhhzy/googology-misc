import SCGForest

namespace SCG.F

variable {i j k : Idx} {a b c t u v x y z : F}
  {P Q : Idx → F → Prop}

def All (P : Idx → F → Prop) : F → Prop
  | nil => True
  | node i a t => P i a ∧ All P t

@[simp] theorem all_nil : nil.All P := trivial
@[simp] theorem all_node : (node i a t).All P ↔ P i a ∧ t.All P := Iff.rfl
@[simp] theorem all_one : (one i a).All P ↔ P i a := by simp [one]
@[simp] theorem all_cat : (x ++ y).All P ↔ x.All P ∧ y.All P := by
  induction x <;> simp_all [and_assoc]

theorem All.imp (h : x.All P) (f : ∀ i a, P i a → Q i a) : x.All Q := by
  induction x with
  | nil => trivial
  | node i a t _ ih => exact ⟨f i a h.1, ih h.2⟩

theorem All.imp' (h : x.All P) (f : ∀ i a, a.count < x.count → P i a → Q i a) : x.All Q := by
  induction x with
  | nil => trivial
  | node i a t _ ih =>
    simp only [count_node] at f
    exact ⟨f i a (by omega) h.1, ih h.2 (fun j b hb => f j b (by omega))⟩

theorem all_and : (x.All fun i a => P i a ∧ Q i a) ↔ x.All P ∧ x.All Q := by
  induction x <;> simp_all [and_assoc, and_left_comm]

abbrev Hi (i : Idx) := All (fun j _ => i ≤ j)
abbrev Lo (i : Idx) := All (fun j _ => j < i)
abbrev AtMost (i : Idx) := All (fun j _ => j ≤ i)
abbrev Under (v : F) := All (fun j b => one j b ≤ v)

theorem Lo.mono (h : Lo i x) (ij : i ≤ j) : Lo j x :=
  h.imp fun _ _ l => lt_of_lt_of_le l ij

theorem Hi.mono (h : Hi i x) (ji : j ≤ i) : Hi j x :=
  h.imp fun _ _ l => le_trans ji l

theorem AtMost.mono (h : AtMost i x) (ij : i ≤ j) : AtMost j x :=
  h.imp fun _ _ l => le_trans l ij

theorem Under.mono (h : Under x t) (xy : x ≤ y) : Under y t :=
  h.imp fun _ _ l => le_trans l xy

theorem Under.atMost (h : Under (one i a) t) : AtMost i t :=
  h.imp fun _ _ l => idx_le l

theorem AtMost.lo (h : AtMost i t) (ij : i < j) : Lo j t :=
  h.imp fun _ _ l => lt_of_le_of_lt l ij

theorem Lo.under (h : Lo i t) : Under (one i a) t :=
  h.imp fun _ _ l => (lt_idx l).le

theorem Lo.lt_hi (l : Lo i x) (r : Hi i y) (n : y ≠ nil) : x < y := by
  cases y with
  | nil => contradiction
  | node j b u =>
    cases x with
    | nil => exact nil_lt_node
    | node k c v => exact lt_idx (lt_of_lt_of_le l.1 r.1)

/-- Cut immediately before the first root with index below i. -/
def high (i : Idx) : F → F
  | nil => nil
  | node j a t => if i ≤ j then node j a (high i t) else nil

def low (i : Idx) : F → F
  | nil => nil
  | node j a t => if i ≤ j then low i t else node j a t

@[simp] theorem high_nil : high i nil = nil := rfl
@[simp] theorem low_nil : low i nil = nil := rfl
@[simp] theorem high_of_le (h : i ≤ j) : high i (node j a t) = node j a (high i t) := if_pos h
@[simp] theorem high_of_lt (h : j < i) : high i (node j a t) = nil := if_neg h.not_ge
@[simp] theorem low_of_le (h : i ≤ j) : low i (node j a t) = low i t := if_pos h
@[simp] theorem low_of_lt (h : j < i) : low i (node j a t) = node j a t := if_neg h.not_ge

theorem hi_high (i : Idx) (x : F) : Hi i (high i x) := by
  induction x with
  | nil => trivial
  | node j a t _ ih =>
    rw [high]
    split
    · exact ⟨by assumption, ih⟩
    · trivial

@[simp] theorem high_low (i : Idx) (x : F) : high i x ++ low i x = x := by
  induction x with
  | nil => rfl
  | node j a t _ ih =>
    by_cases h : i ≤ j <;> simp [high, low, h, ih]

theorem Hi.high_eq (h : Hi i x) : high i x = x := by
  induction x with
  | nil => rfl
  | node j a t _ ih => rw [high_of_le h.1, ih h.2]

theorem Lo.high_eq (h : Lo i x) : high i x = nil := by
  cases x with
  | nil => rfl
  | node j a t => exact high_of_lt h.1

theorem Lo.low_eq (h : Lo i x) : low i x = x := by
  simpa only [h.high_eq, nil_cat] using high_low i x

theorem Hi.high_cat (h : Hi i x) : high i (x ++ y) = x ++ high i y := by
  induction x with
  | nil => rfl
  | node j a t _ ih => rw [node_cat, high_of_le h.1, ih h.2, node_cat]

theorem Hi.low_cat (h : Hi i x) : low i (x ++ y) = low i y := by
  induction x with
  | nil => rfl
  | node j a t _ ih => rw [node_cat, low_of_le h.1, ih h.2]

theorem high_le (i : Idx) (x : F) : high i x ≤ x := by
  simpa only [high_low] using (le_cat (x := high i x) (y := low i x))

theorem count_split (i : Idx) (x : F) : (high i x).count + (low i x).count = x.count := by
  rw [← count_cat, high_low]

theorem high_count (i : Idx) (x : F) : (high i x).count ≤ x.count := by
  have := count_split i x
  omega

theorem low_count (i : Idx) (x : F) : (low i x).count ≤ x.count := by
  have := count_split i x
  omega

theorem high_mono (i : Idx) : Monotone (high i) := by
  intro x
  induction x with
  | nil => exact fun _ _ => nil_le
  | node j a t _ ih =>
    intro y h
    cases y with
    | nil => simp at h
    | node k b u =>
      rcases lt_or_ge j i with l|l
      · rw [high_of_lt l]
        exact nil_le
      have jk := idx_le h
      rw [high_of_le l, high_of_le (l.trans jk)]
      rcases jk.lt_or_eq with r | rfl
      · exact (lt_idx r).le
      rw [node_le_node] at h ⊢
      exact h.imp_right fun w => ⟨w.1, ih w.2⟩

theorem high_high (h : i ≤ j) : high j (high i x) = high j x := by
  induction x with
  | nil => rfl
  | node k a t _ ih =>
    by_cases l : j ≤ k
    · rw [high_of_le (h.trans l), high_of_le l, high_of_le l, ih]
    have hk := lt_of_not_ge l
    rcases lt_or_ge k i with r|r
    · rw [high_of_lt r, high_nil, high_of_lt hk]
    · rw [high_of_le r, high_of_lt hk, high_of_lt hk]

theorem cat_lt_of_cut (hl : Hi i x) (hr : Hi i y) (h : x < y)
    (lo : Lo i t) : x ++ t < y ++ u := by
  have l : high i (x ++ t) = x := by rw [hl.high_cat, lo.high_eq, cat_nil]
  have r : y ≤ high i (y ++ u) := by rw [hr.high_cat]; exact le_cat
  exact lt_of_not_ge fun g => h.not_ge (r.trans ((high_mono i g).trans_eq l))

theorem lt_of_high_lt (h : high i x < high i y) : x < y :=
  lt_of_not_ge fun l => h.not_ge (high_mono i l)

theorem eq_or_cat_lt (hi : Hi i x) (lo : Lo i y) :
    high i (x ++ y) = x ∧ low i (x ++ y) = y :=
  ⟨by rw [hi.high_cat, lo.high_eq, cat_nil], by rw [hi.low_cat, lo.low_eq]⟩

theorem lt_cat_of_count (h : x < y ++ t) (c : x.count < y.count) : x < y := by
  induction y generalizing x with
  | nil => simp at c
  | node j b u _ ih =>
    cases x with
    | nil => exact nil_lt_node
    | node i a v =>
      rw [node_cat, node_lt_iff] at h
      rw [node_lt_iff]
      refine h.imp_right fun ⟨e,f⟩ => ⟨e, f.imp_right ?_⟩
      rintro ⟨rfl,g⟩
      simp only [count_node] at c
      exact ⟨rfl, ih g (by omega)⟩

end SCG.F
