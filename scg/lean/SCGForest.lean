import Mathlib.SetTheory.Ordinal.Basic

/-! Finite forests in first-child / next-sibling representation.
The index ⊤ means ω in Buchholz syntax and a height-three marker in BM4.
No order or well-foundedness assumption is imposed on the trees. -/
namespace SCG

abbrev Idx := WithTop ℕ

inductive F where
  | nil
  | node (i : Idx) (a t : F)
  deriving DecidableEq, Repr

namespace F

def before : F → F → Prop
  | nil, nil => False
  | nil, node _ _ _ => True
  | node _ _ _, nil => False
  | node i a t, node j b u => i < j ∨ i = j ∧ (before a b ∨ a = b ∧ before t u)

instance beforeDec : DecidableRel before
  | nil, nil => isFalse id
  | nil, node _ _ _ => isTrue trivial
  | node _ _ _, nil => isFalse id
  | node i a t, node j b u =>
    let _ := beforeDec a b
    let _ := beforeDec t u
    inferInstanceAs (Decidable (i < j ∨ i = j ∧ (before a b ∨ a = b ∧ before t u)))

instance : IsStrictTotalOrder F before where
  irrefl a := by
    induction a <;> simp_all [before]
  trichotomous a b := by
    induction a generalizing b with
    | nil => cases b <;> simp [before]
    | node i a t ia it =>
      cases b with
      | nil => simp [before]
      | node j b u =>
        simp only [before]
        intro h g
        have e := le_antisymm (le_of_not_gt (fun l => g (.inl l)))
          (le_of_not_gt (fun l => h (.inl l)))
        subst j
        specialize ia b (fun l => h (.inr ⟨rfl, .inl l⟩)) (fun l => g (.inr ⟨rfl, .inl l⟩))
        subst b
        specialize it u (fun l => h (.inr ⟨rfl, .inr ⟨rfl, l⟩⟩))
          (fun l => g (.inr ⟨rfl, .inr ⟨rfl, l⟩⟩))
        rw [it]
  trans a b c := by
    induction b generalizing a c with
    | nil => cases a <;> simp [before]
    | node j b u ib iu =>
      cases a with
      | nil => cases c <;> simp [before]
      | node i a t =>
        cases c with
        | nil => simp [before]
        | node k c v =>
          simp only [before]
          rintro (l|⟨rfl, l⟩) (r|⟨rfl, r⟩)
          · exact .inl (l.trans r)
          · exact .inl l
          · exact .inl r
          refine .inr ⟨rfl, ?_⟩
          rcases l with l|⟨rfl,l⟩ <;> rcases r with r|⟨rfl,r⟩
          · exact .inl (ib a c l r)
          · exact .inl l
          · exact .inl r
          · exact .inr ⟨rfl,iu t v l r⟩

instance : LinearOrder F := linearOrderOfSTO before

variable {i j k : Idx} {a b c t u v x y z : F}

@[simp] theorem nil_lt_node : nil < node i a t := by exact trivial
@[simp] theorem not_lt_nil : ¬ a < nil := by cases a <;> exact id
@[simp] theorem nil_le : nil ≤ a := le_of_not_gt not_lt_nil
@[simp] theorem le_nil_iff : a ≤ nil ↔ a = nil :=
  ⟨fun h => le_antisymm h nil_le, fun h => h.le⟩
@[simp] theorem nil_lt_iff : nil < a ↔ a ≠ nil :=
  ⟨ne_of_gt, fun h => lt_of_le_of_ne nil_le (Ne.symm h)⟩

theorem node_lt_iff :
    node i a t < node j b u ↔ i < j ∨ i = j ∧ (a < b ∨ a = b ∧ t < u) := Iff.rfl

@[simp] theorem node_lt_node :
    node i a t < node i b u ↔ a < b ∨ a = b ∧ t < u := by simp [node_lt_iff]

@[simp] theorem node_lt_node_same :
    node i a t < node i a u ↔ t < u := by simp

@[simp] theorem node_le_node :
    node i a t ≤ node i b u ↔ a < b ∨ a = b ∧ t ≤ u := by
  rw [le_iff_lt_or_eq, node_lt_node, node.injEq, le_iff_lt_or_eq]
  tauto

@[simp] theorem node_le_node_same :
    node i a t ≤ node i a u ↔ t ≤ u := by simp

theorem lt_idx (h : i < j) : node i a t < node j b u := node_lt_iff.mpr (.inl h)
theorem lt_arg (h : a < b) : node i a t < node i b u := node_lt_node.mpr (.inl h)
theorem idx_le (h : node i a t ≤ node j b u) : i ≤ j := le_of_not_gt (fun l => h.not_gt (lt_idx l))
theorem arg_le (h : node i a t ≤ node i b u) : a ≤ b := le_of_not_gt (fun l => h.not_gt (lt_arg l))

abbrev one (i : Idx) (a : F) := node i a nil

@[simp] theorem one_lt_one : one i a < one i b ↔ a < b := by simp [one]
@[simp] theorem one_le_one : one i a ≤ one i b ↔ a ≤ b := by
  simp [one, le_iff_lt_or_eq]

def count : F → ℕ
  | nil => 0
  | node _ a t => a.count + t.count + 1

@[simp] theorem count_nil : nil.count = 0 := rfl
@[simp] theorem count_node : (node i a t).count = a.count + t.count + 1 := rfl
@[simp] theorem count_one : (one i a).count = a.count + 1 := by simp [one]

def cat : F → F → F
  | nil, y => y
  | node i a t, y => node i a (cat t y)

instance : Append F := ⟨cat⟩

@[simp] theorem nil_cat : nil ++ y = y := rfl
@[simp] theorem node_cat : node i a t ++ y = node i a (t ++ y) := rfl
@[simp] theorem one_cat : one i a ++ y = node i a y := rfl
@[simp] theorem cat_nil : x ++ nil = x := by induction x <;> simp_all
@[simp] theorem cat_assoc : (x ++ y) ++ z = x ++ (y ++ z) := by induction x <;> simp_all
@[simp] theorem count_cat : (x ++ y).count = x.count + y.count := by
  induction x <;> simp_all
  omega
@[simp] theorem cat_lt_cat : x ++ y < x ++ z ↔ y < z := by induction x <;> simp_all
@[simp] theorem cat_le_cat : x ++ y ≤ x ++ z ↔ y ≤ z := by induction x <;> simp_all
@[simp] theorem le_cat : x ≤ x ++ y := by simpa only [cat_nil] using (cat_le_cat (x := x)).mpr (nil_le (a := y))
@[simp] theorem lt_cat : x < x ++ y ↔ y ≠ nil := by
  simpa only [cat_nil, nil_lt_iff] using (cat_lt_cat (x := x) (y := nil) (z := y))

end F
end SCG
