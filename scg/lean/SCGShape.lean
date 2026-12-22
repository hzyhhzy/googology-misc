import SCGOT

namespace SCG.F

variable {i j k m : Idx} {p q : ℕ} {a b c t u v x y z : F}
  {P Q : Idx → F → Prop}

/-- A root j with forest of children b accessible from x without
entering a node of index below i. Sibling edges are unrestricted. -/
inductive Walk (i : Idx) : F → Idx → F → Prop
  | root {j : Idx} {a t : F} : i ≤ j → Walk i (node j a t) j a
  | down {j k : Idx} {a t b : F} : i ≤ j → Walk i a k b → Walk i (node j a t) k b
  | next {j k : Idx} {a t b : F} : Walk i t k b → Walk i (node j a t) k b

@[simp] theorem not_walk_nil : ¬ Walk i nil j a := by intro h; cases h

theorem walk_node : Walk i (node j a t) k b ↔
    i ≤ j ∧ (k = j ∧ b = a ∨ Walk i a k b) ∨ Walk i t k b := by
  constructor
  · intro h
    cases h with
    | root l => exact .inl ⟨l,.inl ⟨rfl,rfl⟩⟩
    | down l h => exact .inl ⟨l,.inr h⟩
    | next h => exact .inr h
  · rintro (⟨l,⟨rfl,rfl⟩|h⟩|h)
    · exact .root l
    · exact .down l h
    · exact .next h

@[simp] theorem walk_cat : Walk i (x ++ y) j b ↔ Walk i x j b ∨ Walk i y j b := by
  induction x with
  | nil => simp
  | node k a t _ ih => simp only [node_cat, walk_node, ih, or_assoc]

theorem Walk.mono (h : Walk j x k y) (l : i ≤ j) : Walk i x k y := by
  induction h with
  | root m => exact .root (l.trans m)
  | down m _ ih => exact .down (l.trans m) ih
  | next _ ih => exact .next ih

theorem Walk.trans (h : Walk i x j y) (g : Walk i y k z) : Walk i x k z := by
  induction h with
  | root m => exact .down m g
  | down m _ ih => exact .down m (ih g)
  | next _ ih => exact .next (ih g)

theorem Walk.hit (h : Walk i x j y) : Hit i x y := by
  induction h with
  | root m => exact .root m
  | down m _ ih => exact .down m ih
  | next _ ih => exact .next ih

theorem Walk.le (h : Walk i x j y) : i ≤ j := by
  induction h with
  | root m => exact m
  | down _ _ ih | next _ ih => exact ih

theorem Walk.data (h : Walk i x j y) (n : Norm P x) : P j y := by
  induction h with
  | root => exact n.hd
  | down _ _ ih => exact ih n.args
  | next _ ih => exact ih n.rest

theorem Walk.first (h : Walk i x j y) (n : Norm P x) : Norm P (one j y) :=
  norm_one.mpr ⟨h.data n,h.hit.norm n⟩

theorem Walk.exists_root (h : Walk i x j y) (all : x.All P) :
    ∃ k b, i ≤ k ∧ P k b ∧ (j = k ∧ y = b ∨ Walk i b j y) := by
  induction h with
  | root l => exact ⟨_,_,l,all.1,.inl ⟨rfl,rfl⟩⟩
  | down l g => exact ⟨_,_,l,all.1,.inr g⟩
  | next _ ih => exact ih all.2

theorem Walk.full (h : Walk i (high k x) j y) : Walk i x j y := by
  have e := (walk_cat (y := low k x)).mpr (.inl h)
  rwa [high_low] at e

theorem Walk.full' (h : Walk i (low k x) j y) : Walk i x j y := by
  have e := (walk_cat (x := high k x)).mpr (.inr h)
  rwa [high_low] at e

theorem Walk.split (h : Walk i x j y) (k : Idx) :
    Walk i (high k x) j y ∨ Walk i (low k x) j y :=
  walk_cat.mp (by simpa only [high_low] using h : Walk i (high k x ++ low k x) j y)

theorem succ_le_idx_iff : (↑(p+1) : Idx) ≤ i ↔ (↑p : Idx) < i := by
  cases i using WithTop.recTopCoe with
  | top => simp
  | coe _ => simp [Nat.succ_le_iff]

theorem idx_lt_succ_iff : i < (↑(p+1) : Idx) ↔ i ≤ (↑p : Idx) := by
  rw [← not_le, succ_le_idx_iff, not_lt]

theorem Walk.split_level (h : Walk ↑p x j y) :
    Walk ↑(p+1) x j y ∨ j = ↑p ∨ ∃ b, Walk ↑p x ↑p b ∧ Walk ↑p b j y := by
  induction h with
  | @root m a t l =>
    rcases l.lt_or_eq with lt|e
    · exact .inl (.root (succ_le_idx_iff.mpr lt))
    · exact .inr (.inl e.symm)
  | @down m k a t b l g ih =>
    rcases l.lt_or_eq with lt|e
    · rcases ih with w|rfl|⟨c,u,v⟩
      · exact .inl (.down (succ_le_idx_iff.mpr lt) w)
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨c,.down l u,v⟩)
    · subst m
      exact .inr (.inr ⟨a,.root le_rfl,g⟩)
  | next _ ih =>
    rcases ih with w|rfl|⟨c,u,v⟩
    · exact .inl (.next w)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨c,.next u,v⟩)

abbrev hdTop (a : F) := high ⊤ a
abbrev kids (a : F) := low ⊤ a

structure Box (p : ℕ) (a : F) : Prop where
  cap : a.hdTop ≤ S
  limit : a.hdTop ≤ crown (p+1)
  child : AtMost ↑(p+1) a.kids
  lift : a.hdTop < crown (p+1) →
    a.kids.All (fun j b => j = ↑(p+1) → b.hdTop ≤ a.hdTop)
  smaller : ∀ ⦃b⦄, Walk ↑p a ↑p b → b < a

def Shape (i : Idx) (a : F) : Prop :=
  WithTop.recTopCoe (C := fun _ => Prop) (Lo ⊤ a) (fun p => Box p a) i

@[simp] theorem shape_coe : Shape ↑p a ↔ Box p a := Iff.rfl
@[simp] theorem shape_top : Shape ⊤ a ↔ Lo ⊤ a := Iff.rfl

abbrev Physical := Norm Shape
abbrev Rooted (a : F) := Physical a ∧ AtMost (↑(0 : ℕ)) a

@[simp] theorem box_nil (p : ℕ) : Box p nil := by
  exact ⟨nil_le,nil_le,all_nil,fun _ => all_nil,fun _ w => (not_walk_nil w).elim⟩

theorem physical_leaf (p : ℕ) : Physical (leaf p) :=
  norm_one.mpr ⟨box_nil p,norm_nil⟩

theorem physical_crown (p : ℕ) : Physical (crown p) :=
  norm_one.mpr ⟨Lo.mono (i := ⊤) (all_one.mpr (WithTop.coe_lt_top p)) le_rfl,physical_leaf p⟩

theorem Norm.box (h : Physical (node ↑p a t)) : Box p a := h.hd

theorem hi_top_all (h : Hi ⊤ x) (n : Norm P x) (l : x ≤ crown p) :
    x.All fun j a => j = ⊤ ∧ a ≤ leaf p ∧ Norm P a := by
  have hu := n.under_of_le l
  have hn := n.all
  have e := (all_and.mpr ⟨h,all_and.mpr ⟨hu,hn⟩⟩)
  apply e.imp
  rintro j a ⟨t,b,_,g⟩
  obtain rfl : j = ⊤ := top_le_iff.mp t
  exact ⟨rfl,one_le_one.mp b,g⟩

theorem hi_top_strict (h : Hi ⊤ x) (n : Norm P x) (l : x < crown p) :
    x.All fun j a => j = ⊤ ∧ a < leaf p ∧ Norm P a := by
  cases x with
  | nil => exact all_nil
  | node i a t =>
    obtain rfl : i = ⊤ := top_le_iff.mp h.1
    have al : a < leaf p := by
      rcases node_lt_node.mp l with e | ⟨_,e⟩
      · exact e
      · exact (not_lt_nil e).elim
    refine ⟨⟨rfl,al,n.args⟩,?_⟩
    have h' := all_and.mpr ⟨h.2,all_and.mpr ⟨n.under,n.rest.all⟩⟩
    apply h'.imp
    rintro j b ⟨t,l,_,g⟩
    obtain rfl : j = ⊤ := top_le_iff.mp t
    exact ⟨rfl,(one_le_one.mp l).trans_lt al,g⟩

end SCG.F
