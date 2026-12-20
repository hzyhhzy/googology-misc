import BMSeparateRank
/-!
Finite ancestor queries and first-row tree boundaries.
-/
namespace BM
set_option autoImplicit false

def lastHit (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else lastHit f n

namespace lastHit
variable {f : Nat → Bool} {n i : Nat}

theorem spec (f : Nat → Bool) (n : Nat) :
    lastHit f n ≤ n ∧ (0 < lastHit f n → f (lastHit f n) = true) ∧
    ∀ i, 0 < i → i ≤ n → f i = true → i ≤ lastHit f n := by
  induction n with
  | zero => simp [lastHit];omega
  | succ n ih =>
    rw [lastHit]
    split
    · exact ⟨Nat.le_refl _,fun _ => by assumption,fun _ _ hi _ => hi⟩
    rename_i e
    refine ⟨by omega,ih.2.1,fun i h h' hi => ?_⟩
    by_cases he : i = n+1
    · subst i;contradiction
    exact ih.2.2 i h (by omega) hi

theorem le (f : Nat → Bool) (n : Nat) : lastHit f n ≤ n := (spec f n).1

theorem hit (hi : 0 < lastHit f n) : f (lastHit f n) = true := (spec f n).2.1 hi

theorem maximal (hi : 0 < i) (hi' : i ≤ n) (he : f i = true) :
    i ≤ lastHit f n := (spec f n).2.2 _ hi hi' he

end lastHit
namespace Table
variable {h i j k l a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

def walk (P : Table h) (r y x : Nat) : Bool :=
  if x = y then true else if _h : x = 0 then false else walk P r y (P.p x r)
termination_by x
decreasing_by exact P.lt (by omega) _

@[simp] theorem walk_iff : P.walk r y x = true ↔ Chain P r x y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [walk]
    by_cases e : x = y
    · rw [if_pos e]
      exact ⟨fun _ => e ▸ Chain.refl _,fun _ => rfl⟩
    rw [if_neg e]
    by_cases e0 : x = 0
    · rw [dif_pos e0]
      exact ⟨fun e => False.elim (Bool.false_ne_true e),fun c => by have := c.le;omega⟩
    rw [dif_neg e0,ih _ (P.lt (by omega) _)]
    exact ⟨Chain.step,fun c => c.next e⟩

instance : Decidable (Chain P r x y) := decidable_of_iff _ walk_iff

def treeEnd (P : Table h) (a : Nat) := lastHit (P.walk 1 a) P.n

theorem treeEnd_le (P : Table h) (a : Nat) : P.treeEnd a ≤ P.n := lastHit.le _ _

theorem Chain.end_le (c : Chain P 1 x a) (hx : x ≤ P.n) : x ≤ P.treeEnd a := by
  by_cases e : x = 0
  · omega
  exact lastHit.maximal (by omega) hx (walk_iff.mpr c)

theorem treeEnd_path (ha : a ≤ P.n) : Chain P 1 (P.treeEnd a) a := by
  by_cases e : a = 0
  · rw [e];exact .zero _ _ _
  have hl := (Chain.refl _).end_le (show a ≤ P.n from ha)
  exact walk_iff.mp (lastHit.hit (by omega : 0 < P.treeEnd a))

theorem Ordinary.tree_iff (o : P.Ordinary) (ha : a ≤ x) (hx : x ≤ P.n) :
    Chain P 1 x a ↔ x ≤ P.treeEnd a :=
  ⟨fun c => c.end_le hx,fun h =>
    o.forest (P.treeEnd_le _) (treeEnd_path (Nat.le_trans ha hx)) ha h⟩

def child (P : Table h) (a x : Nat) : Nat :=
  if _e : a < P.p x 1 then child P a (P.p x 1) else x
termination_by x
decreasing_by exact P.lt_of_ne (by omega)

structure Branch (P : Table h) (a x b : Nat) : Prop where
  gt : a < b
  edge : P.p b 1 = a
  path : Chain P 1 x b

theorem Chain.branch (c : Chain P 1 x a) (ha : a < x) :
    Branch P a x (P.child a x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [child]
    have q := c.next (Nat.ne_of_gt ha)
    split
    · rename_i he
      have d := ih _ (P.lt (by omega) 1) q he
      exact ⟨d.gt,d.edge,.step d.path⟩
    exact ⟨ha,by have := q.le;omega,.refl _⟩

theorem Branch.ancestor (d : Branch P a x b) : Chain P 1 x a :=
  d.path.trans (by rw [←d.edge];exact .one _ _ _)

theorem Branch.low (d : Branch P a x b) (c : Chain P 1 x y) (h : a < y) : b ≤ y := by
  by_cases e : y < b
  · have w := ((c.squeeze d.path (Nat.le_of_lt e)).next (Nat.ne_of_gt e)).le
    rw [d.edge] at w;omega
  omega

theorem Branch.unique (u : Branch P a x b) (v : Branch P a x y) : b = y :=
  Nat.le_antisymm (u.low v.path v.gt) (v.low u.path u.gt)

theorem Branch.child_eq (u : Branch P a x b) : P.child a x = b :=
  (u.ancestor.branch (Nat.lt_of_lt_of_le u.gt u.path.le)).unique u

end Table
end BM
