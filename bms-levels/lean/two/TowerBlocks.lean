import TowerStar
import TowerRank
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- Prepending a tree repeatedly, with a final closing leaf. -/
def blocks (P : Table 2) : Nat → Table 2
  | 0 => leaf
  | k+1 => glue P (blocks P k) 1

/-- Closing leaf followed by k outer low attachments in the input. -/
def raw (P : Table 2) : Nat → Table 2
  | 0 => glue P leaf 1
  | k+1 => glue leaf (raw P k) 1

theorem blocks_n (P : Table 2) (k : Nat) : (blocks P k).n=k*P.n+1 := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => rw [blocks,glue_n,ih,Nat.succ_mul];omega

theorem raw_n (P : Table 2) (k : Nat) : (raw P k).n=P.n+1+k := by
  induction k with
  | zero => simp [raw]
  | succ k ih => rw [raw,glue_n,leaf_n,ih];omega

theorem blocks_tree (p : Tree P) (k : Nat) : Tree (blocks P k) := by
  induction k with
  | zero => exact leaf_tree
  | succ k ih => exact tree p ih p.last Nat.one_pos

theorem raw_tree (p : Tree P) (k : Nat) : Tree (raw P k) := by
  induction k with
  | zero => exact tree p leaf_tree p.last Nat.one_pos
  | succ k ih => exact tree leaf_tree ih leaf_tree.last Nat.one_pos

theorem blocks_pre (p : Tree P) (k : Nat) : Pre (blocks P k) (blocks P (k+1)) := by
  induction k with
  | zero => exact first_pre _ (blocks_tree p 1).pos
  | succ k ih => exact pre P p.pos ih

theorem blocks_good (c : Crown P) (k : Nat) : (blocks P k).Good := by
  induction k with
  | zero => exact diag_good 2 1
  | succ k ih =>
    exact good_repeat c.good c.tree c.front (blocks_tree c.tree k) ih
      (blocks_pre c.tree k)

theorem blocks_three (c : Crown P) (k : Nat) : Three (blocks P (k+1)) :=
  three_tail c.third c.wide (blocks_tree c.tree k)

theorem same_blocks [R : Rank 2] (p : Tree P) (q : Tree Q) (f : Same P Q) (k : Nat) :
    Same (raw P k) (blocks Q (k+1)) := by
  induction k with
  | zero => exact same_end p q f
  | succ k ih =>
    refine (same_graft leaf_tree leaf_tree.last Nat.one_pos ih).trans
      (copy q (blocks_tree q (k+1)) (before Q (blocks Q k) 1) ?_)
    rw [blocks,glue_n]
    have := (blocks_tree q k).pos
    omega

end BM.Table.Tower
