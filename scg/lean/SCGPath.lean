import SCGShape

/-! A rightmost position of a preorder traversal. 'skip' passes a complete
tree and 'enter' continues inside its only remaining sibling. -/
namespace SCG.F

inductive Path where
  | hole
  | skip (i : Idx) (a : F) (p : Path)
  | enter (i : Idx) (p : Path)
  deriving Repr

namespace Path
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F} {P Q : Path}

def run : Path → F → F
  | hole, x => x
  | skip i a P, x => node i a (run P x)
  | enter i P, x => one i (run P x)

def thenAt : Path → Path → Path
  | hole, Q => Q
  | skip i a P, Q => skip i a (thenAt P Q)
  | enter i P, Q => enter i (thenAt P Q)

def before : F → Path
  | nil => hole
  | node i a t => skip i a (before t)

def live (i : Idx) : Path → Prop
  | hole => True
  | skip _ _ P => live i P
  | enter j P => i ≤ j ∧ live i P

def depth : Path → ℕ
  | hole => 0
  | skip _ _ P => P.depth
  | enter _ P => P.depth + 1

@[simp] theorem run_hole : hole.run a = a := rfl
@[simp] theorem run_skip : (skip i a P).run t = node i a (P.run t) := rfl
@[simp] theorem run_enter : (enter i P).run t = one i (P.run t) := rfl
@[simp] theorem run_thenAt : (P.thenAt Q).run a = P.run (Q.run a) := by
  induction P <;> simp_all [thenAt]
@[simp] theorem run_before : (before t).run a = t ++ a := by
  induction t <;> simp_all [before]

@[simp] theorem live_before (i : Idx) (t : F) : live i (before t) := by
  induction t <;> simp_all [before,live]

@[simp] theorem depth_thenAt : (P.thenAt Q).depth = P.depth + Q.depth := by
  induction P <;> simp_all [thenAt,depth]
  omega

theorem count_run : (P.run a).count = (P.run nil).count + a.count := by
  induction P with
  | hole => simp
  | skip i b P ih =>
    rw [run_skip,run_skip,count_node,count_node,ih]
    omega
  | enter i P ih =>
    rw [run_enter,run_enter,count_one,count_one,ih]
    omega

theorem count_le (P : Path) (a : F) : a.count ≤ (P.run a).count := by
  rw [count_run]
  omega

@[simp] theorem run_lt : P.run a < P.run b ↔ a < b := by
  induction P <;> simp_all

@[simp] theorem run_le : P.run a ≤ P.run b ↔ a ≤ b := by
  rw [← not_lt,run_lt,not_lt]

theorem mono (P : Path) : Monotone P.run := fun _ _ h => run_le.mpr h
theorem strictMono (P : Path) : StrictMono P.run := fun _ _ h => run_lt.mpr h

theorem run_nil_le (P : Path) (a : F) : P.run nil ≤ P.run a := P.mono nil_le

theorem walk (l : live i P) (w : Walk i x j y) : Walk i (P.run x) j y := by
  induction P with
  | hole => exact w
  | skip k a P ih => exact .next (ih l)
  | enter k P ih => exact .down l.1 (ih l.2)

/-- A complete earlier branch cannot overtake the rightmost prefix
when the last slot is shortened. -/
theorem stable_prefix (h : b < P.run x) (l : b.count < (P.run nil).count) :
    b < P.run nil := by
  induction P generalizing b with
  | hole => simp at l
  | skip i a P ih =>
    cases b with
    | nil => exact nil_lt_node
    | node j c t =>
      rw [run_skip,node_lt_iff] at h ⊢
      refine h.imp_right fun ⟨e,g⟩ => ⟨e,g.imp_right ?_⟩
      rintro ⟨rfl,w⟩
      rw [run_skip,count_node,count_node] at l
      exact ⟨rfl,ih w (by omega)⟩
  | enter i P ih =>
    cases b with
    | nil => exact nil_lt_node
    | node j c t =>
      rw [run_enter,node_lt_iff] at h ⊢
      rcases h with g|⟨rfl,g|⟨_,g⟩⟩
      · exact .inl g
      · rw [run_enter,count_one,count_node] at l
        exact .inr ⟨rfl,.inl (ih g (by omega))⟩
      exact (not_lt_nil g).elim

/-- In the interval between two substitutions the first undecided forest
can be read back, even in the presence of extra siblings on the right. -/
theorem inside (l : P.run x ≤ b) (u : b < P.run y) :
    ∃ z, x ≤ z ∧ z < y ∧ P.run z ≤ b ∧ (P.run nil).count + z.count ≤ b.count ∧
      (∀ w, z < w → b < P.run w) ∧
      (∀ ⦃i j a⦄, live i P → Walk i z j a → Walk i b j a) := by
  induction P generalizing b with
  | hole =>
    exact ⟨b,l,u,le_rfl,by simp,fun _ h => h,fun _ _ _ _ w => w⟩
  | skip i a P ih =>
    cases b with
    | nil => simp [run_skip] at l
    | node j c t =>
      rw [run_skip] at l u
      have ji := le_antisymm (idx_le u.le) (idx_le l)
      subst j
      have e := le_antisymm (arg_le u.le) (arg_le l)
      subst c
      obtain ⟨z,h,g,f,m,e,v⟩ := ih (node_le_node_same.mp l) (node_lt_node_same.mp u)
      refine ⟨z,h,g,node_le_node_same.mpr f,?_,fun _ w => node_lt_node_same.mpr (e _ w),?_⟩
      · rw [run_skip,count_node,count_node]
        omega
      intro i' j' a' li r
      exact .next (v li r)
  | enter i P ih =>
    cases b with
    | nil => simp [one] at l
    | node j c t =>
      rw [run_enter] at l u
      have ji := le_antisymm (idx_le u.le) (idx_le l)
      subst j
      have cu : c < P.run y := by
        rcases node_lt_node.mp u with h|⟨_,h⟩
        · exact h
        exact (not_lt_nil h).elim
      obtain ⟨z,h,g,f,m,e,v⟩ := ih (arg_le l) cu
      refine ⟨z,h,g,(one_le_one.mpr f).trans ?_,?_,fun _ w => lt_arg (e _ w),?_⟩
      · exact node_le_node_same.mpr nil_le
      · rw [run_enter,count_one,count_node]
        omega
      intro i' j' a' li r
      exact .down li.1 (v li.2 r)

/-- Overlap lemma for a duplicated ancestor. -/
theorem overlap {b : F} (h : x < P.run x) (l : b ≤ x) : b < P.run b := by
  by_contra! g
  obtain ⟨z,hz,uz,r,c,_,_⟩ := inside g (l.trans_lt h)
  have k : 0 < (P.run nil).count := by
    cases P with
    | hole => exact (lt_irrefl _ h).elim
    | skip => rw [run_skip,count_node]; omega
    | enter => rw [run_enter,count_one]; omega
  exact (overlap h uz.le).not_ge (r.trans hz)
termination_by b.count
decreasing_by omega

end Path
end SCG.F
