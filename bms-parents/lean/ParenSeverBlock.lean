import ParenSevered
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Severed
variable (w : Severed P A b z s)
include w


theorem tree (bd : b<d) (dz : d≤z) (line : ∀ ⦃j⦄, d<j → j≤z → d≤P.p j 1) :
    LocalBlock A d z := by
  have a := w.length
  have o := w.ord
  refine ⟨by omega,dz,by omega,?_,fun _ _ h => o.nearby (by omega) (Nat.succ_pos 0),?_,w.endScreen bd⟩
  · intro y l r
    rw [w.first r];exact line l r
  intro y j r ij jy h hr by0 e
  have c : Chain A (r-1+1) y (A.p y r) := by rw [Nat.sub_add_cancel (by omega : 0<r)];exact .one _ _ _
  have t := o.interval (by omega) c e (Nat.le_of_lt by0)
  rw [Nat.sub_add_cancel (by omega : 0<r)] at t
  exact (t.next (Nat.ne_of_gt by0)).le

theorem extOld (yz : y≤z) (lo : 0<A.p y r) (lt : A.p y r<b) : A.p y r=P.p y r := by
  rcases Nat.eq_or_lt_of_le yz with e|e
  · subst y
    rcases Nat.lt_trichotomy r s with k|k|k
    · exact w.below k
    · rw [k,w.hit] at lt;omega
    rw [w.above k] at lo;omega
  exact w.early e _

end Severed
end BM.Table
