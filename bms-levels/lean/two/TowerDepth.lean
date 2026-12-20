import TowerPlan
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

theorem glue_depth (p : Tree P) (ha : 0<a) (le : a≤D.n) (hi : 0<i) (hi' : i≤P.n)
    (hr : 0<r) :
    (glue D P a).depth (D.n+i) r = P.depth i r + if r=1 then D.depth a 1+1 else 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases one : i=1
    · subst i
      rw [depth_zero (lone P r),Nat.zero_add]
      have s := start le p.pos hr
      by_cases e : r=1
      · subst r
        rw [if_pos rfl] at s ⊢
        rw [depth_next (show (glue D P a).p (D.n+1) 1 ≠ 0 from by omega),s,
          ←(before D P a).depth le]
      rw [if_neg e] at s ⊢
      exact depth_zero s
    have j : 1<i := by omega
    have f := part D P a j hi' r
    by_cases z : P.p i r=0
    · have e : r≠1 := by
        intro e
        subst r
        have := p.low j hi'
        omega
      rw [z,move_zero] at f
      rw [depth_zero f,depth_zero z,if_neg e]
    have lt := P.lt_of_ne z
    have hp : 0<P.p i r := by omega
    rw [move_ge hp,Nat.add_comm (P.p i r)] at f
    have nz : (glue D P a).p (D.n+i) r ≠ 0 := by omega
    rw [depth_next nz,f,ih _ lt hp (by omega),depth_next z]
    omega

end BM.Table.Tower
