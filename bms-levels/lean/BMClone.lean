import BMRejoin
/-!
Inserting a high-row image of an anchor. Its first t rows point back
to the anchor and the rest of the new column is inherited.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

structure Clone (P Q : Table h) (a t : Nat) : Prop where
  pos : 0 < a
  le : a ≤ P.n
  len : Q.n = P.n+1
  old : ∀ {i}, i ≤ a → ∀ r, Q.p i r = P.p i r
  tip : ∀ r, 0 < r → Q.p (a+1) r = if r ≤ t then a else P.p a r
  copy : ∀ {i}, a < i → i ≤ P.n → ∀ r, 0 < r → Q.p (i+1) r = move a 1 (P.p i r)

namespace Clone

theorem lo (c : Clone P Q a t) (hr : 0 < r) (ht : r ≤ t) : Q.p (a+1) r = a := by
  rw [c.tip r hr,if_pos ht]

theorem hi (c : Clone P Q a t) (ht : t < r) : Q.p (a+1) r = P.p a r := by
  rw [c.tip r (by omega),if_neg (by omega : ¬r ≤ t)]

theorem bg (c : Clone P Q a t) : Q.take a = P.take a :=
  take_same _ (by have := c.le;rw [c.len];omega) c.le (fun _ hi => c.old hi)

theorem slide (c : Clone P Q a t) : Slide P Q a 1 (t+1) := by
  refine ⟨c.pos,c.le,c.len,fun h => c.old (by omega) _,fun hr => c.hi hr,?_,?_⟩
  · intro r hr
    by_cases e : r = 0
    · subst r;exact .base _ (by omega)
    apply Chain.step
    rw [c.lo (by omega : 0 < r) (by omega)]
    exact .refl _
  intro i hi hi' r
  by_cases e : r = 0
  · subst r
    rw [base,base,move_ge (by omega)]
    omega
  exact c.copy hi hi' _ (by omega)

theorem rebase (c : Clone P Q a t) : Rebase P Q a (a+1) (move a 1) :=
  (Rebase.id _ c.le).slide c.slide (Nat.le_refl _)

theorem marked (c : Clone P Q a t) (mp : P.Marked) : Q.Marked := by
  apply c.slide.marked mp
  intro i hi r
  by_cases e : i ≤ a
  · rw [c.old e,c.old e]
    exact (mp i (Nat.le_trans e c.le) _).same fun j _ hj =>
      c.old (Nat.le_trans (P.le _ _ |> Nat.le_trans hj) e) _
  rw [show i=a+1 by omega]
  by_cases hr : r = 0
  · subst r;apply Chain.base
    rw [base]
    exact Nat.le_sub_one_of_lt (Q.lt (by omega) _)
  by_cases hx : t < r
  · exact c.slide.head mp hx
  rw [c.lo (by omega : 0 < r) (by omega),c.tip _ (by omega : 0 < r+1)]
  split
  · exact .refl _
  apply Chain.step
  rw [c.old (Nat.le_refl _)]
  exact mp _ c.le r |>.same fun j _ hj => c.old (Nat.le_trans hj (P.le _ _)) _

theorem cut (c : Clone P Q a t) (ha : a ≤ i) (hi : i ≤ P.n) :
    Clone (P.take i) (Q.take (i+1)) a t := by
  have := c.len
  refine ⟨c.pos,by rw [take_n];omega,by rw [take_n,take_n];omega,?_,?_,?_⟩
  · intro j hj r
    rw [Q.take_p (by omega : j ≤ i+1),P.take_p (by omega : j ≤ i),c.old hj]
  · intro r hr
    rw [Q.take_p (by omega : a+1 ≤ i+1),P.take_p ha,c.tip r hr]
  intro j hj hj' r hr
  rw [take_n] at hj'
  rw [Q.take_p (by omega : j+1 ≤ i+1),P.take_p (by omega : j ≤ i),c.copy hj (by omega) r hr]

theorem cap (c : Clone P Q a t) (ha : a ≤ i) (hi : i ≤ P.n) (hs : s ≤ h) :
    Clone (P.cap i s) (Q.cap (i+1) s) a t := by
  have hq : i+1 ≤ Q.n := by rw [c.len];omega
  refine ⟨c.pos,by rw [cap_n hi];omega,by rw [cap_n hi,cap_n hq],?_,?_,?_⟩
  · intro j hj r
    rw [cap_old (by omega : j ≤ i+1) hq,cap_old (by omega : j ≤ i) hi,c.old hj]
  · intro r hr
    rw [cap_old (by omega : a+1 ≤ i+1) hq,cap_old ha hi,c.tip r hr]
  intro j hj hj' r hr
  rw [cap_n hi] at hj'
  by_cases e : j ≤ i
  · rw [cap_old (by omega : j+1 ≤ i+1) hq,cap_old e hi,c.copy hj (by omega) r hr]
  rw [show j=i+1 by omega,cap_last hq hs hr,cap_last hi hs hr]
  split
  · rw [move_ge ha]
  rw [move_lt c.pos]

end Clone
end BM.Table
