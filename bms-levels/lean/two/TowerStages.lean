import TowerBlocks
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

/-- Complete stages have an initial high edge followed by a low edge. -/
def src (b : Nat) : Nat → Table 2
  | 0 => star b
  | k+1 => glue pair (raw (src b k) 3) 2

def dst (b : Nat) : Nat → Table 2
  | 0 => star b
  | k+1 => glue pair (blocks (dst b k) 4) 2

theorem src_tree (l : 2≤b) (k : Nat) : Tree (src b k) := by
  induction k with
  | zero => exact star_tree l
  | succ k ih => exact tree pair_tree (raw_tree ih 3) (.refl _) (by decide)

theorem dst_crown (l : 2≤b) (k : Nat) : Crown (dst b k) := by
  induction k with
  | zero => exact base_crown l
  | succ k ih =>
    exact next_crown (blocks_tree ih.tree 4) (blocks_good ih 4) (blocks_three ih 3)

theorem stages_same [R : Rank 2] (l : 2≤b) (k : Nat) : Same (src b k) (dst b k) := by
  induction k with
  | zero => exact Same.refl _
  | succ k ih =>
    exact same_graft pair_tree (.refl _) (by decide : 0<2)
      (same_blocks (src_tree l k) (dst_crown l k).tree ih 3)

theorem src_n (b k : Nat) : (src b k).n=b+6*k := by
  induction k with
  | zero => simp [src]
  | succ k ih => rw [src,glue_n,pair_n,raw_n,ih];omega

theorem dst_n (b k : Nat) : (dst b k).n+1=(b+1)*4^k := by
  induction k with
  | zero => simp [dst]
  | succ k ih =>
    rw [dst,glue_n,pair_n,blocks_n,Nat.pow_succ,←Nat.mul_assoc,←ih]
    omega

end BM.Table.Tower
