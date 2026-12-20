import BMNoCollision
/-!
Counting the possible subsets. For a home column x the bits live
strictly between its first-row root and x. Both endpoints are fixed.
-/
namespace BM.Table
set_option autoImplicit false
variable {h a b i j x y z r s t k d m u v p q n : Nat}
  {P Q U V A B C G X Y Z O : Table h}
  {c : Nat → Nat} {F H J : Nat → Prop} {L : Nat → Nat → Prop}


open Classical in
noncomputable def bits (O : Table h) (F : Nat → Prop) (x : Nat) : Nat :=
  if _z : O.p x 1 = 0 then 0
  else O.bits F (O.p x 1) * 2 + if F x then 1 else 0
termination_by x
decreasing_by exact O.lt_of_ne _z

theorem bits_lt (O : Table h) (F : Nat → Prop) (x : Nat) :
    O.bits F x < 2^(O.depth x 1) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [bits]
    split
    · rename_i e;rw [depth_zero e];omega
    rename_i e
    have b := ih _ (O.lt_of_ne e)
    rw [depth_next e,Nat.pow_succ]
    split <;> omega

theorem bits_same (eq : O.bits F x = O.bits H x) (c : Chain O 1 x t)
    (nz : O.p t 1 ≠ 0) (hit : F t) : H t := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have lo := O.lt_of_ne nz
    have h : O.p x 1 ≠ 0 := by
      intro e
      by_cases et : x=t
      · exact nz (by rw [←et,e])
      have z := (c.next et).le;omega
    rw [bits,dif_neg h] at eq
    conv at eq => rhs;rw [bits,dif_neg h]
    by_cases et : x=t
    · subst x
      by_cases g : H t
      · exact g
      rw [if_pos hit,if_neg g] at eq
      omega
    apply ih _ (O.lt_of_ne h) _ (c.next et)
    split at eq <;> split at eq <;> omega

theorem Label.equal (l : Label O x F) (r : Label O x H) (hx : 0 < x)
    (eq : O.bits F (O.p x 1) = O.bits H (O.p x 1)) : Sub F H := by
  intro t b
  obtain ⟨ht,c⟩ := l.member b
  by_cases e : x=t
  · subst t;exact r.last hx
  by_cases root : O.p t 1 = 0
  · exact r.first ht c root
  exact bits_same eq (c.next e) root b

def widthSum (O : Table h) : Nat → Nat
  | 0 => 0
  | x+1 => O.widthSum x + 2^(O.depth (x+1) 1 - 1)

def widthBound (O : Table h) := O.widthSum O.n

noncomputable def serial (O : Table h) (x : Nat) (F : Nat → Prop) :=
  O.widthSum (x-1) + O.bits F (O.p x 1)

theorem depth_pred (O : Table h) (x : Nat) :
    O.depth (O.p x 1) 1 = O.depth x 1 - 1 := by
  by_cases eq : O.p x 1 = 0
  · rw [depth_zero eq,eq,depth_base]
  rw [depth_next eq];omega

theorem serial_lt (hx : 0 < x) (O : Table h) (F : Nat → Prop) :
    O.serial x F < O.widthSum x := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  rw [serial,widthSum,Nat.succ_sub_one,←depth_pred]
  exact Nat.add_lt_add_left (bits_lt _ _ _) _

end BM.Table
