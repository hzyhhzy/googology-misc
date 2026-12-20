import TowerView
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

def anchor (off a b t : Nat) : Nat :=
  if t=0 then a else off+(t-1)*b+1

theorem anchor_succ (off a b t : Nat) :
    anchor (off+b) (off+1) b t = anchor off a b (t+1) := by
  cases t with
  | zero => simp [anchor]
  | succ t => simp only [anchor,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.succ_mul];omega

/-- The final closing leaf has the same data as a root at the beginning of
a (fictitious) next block. This also handles the very last output column. -/
theorem segment (p : Tree P) (ht : t≤k) (hj : 0<j) (le : j≤P.n) (bound : t=k → j=1)
    (off a d : Nat) :
    view (blocks P k) off a d (t*P.n+j) =
    view P (off+t*P.n) (anchor off a P.n t) (d+t) j := by
  induction t generalizing k off a d with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    cases k with
    | zero => rw [bound rfl,root,root];simp [anchor]
    | succ k => rw [blocks,left _ _ _ _ le];simp [anchor]
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      have len : t*P.n+j≤(blocks P k).n := by
        rw [blocks_n]
        by_cases eq : t=k
        · rw [eq,bound (by omega)];exact Nat.le_refl _
        have u := Nat.mul_le_mul_right P.n (show t+1≤k by omega)
        rw [Nat.succ_mul] at u
        omega
      rw [blocks,Nat.succ_mul,Nat.add_comm (t*P.n) P.n,Nat.add_assoc,
        right (blocks_tree p k) Nat.one_pos p.pos (by omega) len,
        depth_zero (lone P 1),Nat.add_zero,
        ih (by omega) (by intro h;apply bound;omega),anchor_succ]
      rw [show off+P.n+t*P.n=off+(P.n+t*P.n) by omega,
        show d+1+t=d+(t+1) by omega]

theorem partition (hw : 0<b) (hi : 0<i) (le : i≤k*b+1) :
    let t := (i-1)/b
    t≤k ∧ 0<i-t*b ∧ i-t*b≤b ∧ (t=k → i-t*b=1) ∧ i=t*b+(i-t*b) := by
  let t := (i-1)/b
  have m := Nat.div_add_mod (i-1) b
  rw [Nat.mul_comm] at m
  have bound := Nat.mod_lt (i-1) hw
  have h : t ≤ k := by
    apply Classical.byContradiction
    intro neg
    have z := Nat.mul_lt_mul_of_pos_right (show k<t by omega) hw
    unfold t at z
    omega
  exact ⟨h,by omega,by omega,by intro e;rw [e] at m ⊢;omega,by omega⟩

theorem lookup (p : Tree P) (hi : 0<i) (le : i≤(blocks P k).n)
    (off a d : Nat) :
    let t := (i-1)/P.n
    view (blocks P k) off a d i =
      if t=k then low (anchor off a P.n t) (d+t)
      else view P (off+t*P.n) (anchor off a P.n t) (d+t) (i-t*P.n) := by
  rw [blocks_n] at le
  obtain ⟨ht,hj,hj',bound,eq⟩ := partition p.pos hi le
  have f := segment p ht hj hj' bound off a d
  rw [←eq] at f
  dsimp only
  rw [f]
  split
  · rename_i he
    rw [bound he,root]
  rfl

end BM.Table.Tower
