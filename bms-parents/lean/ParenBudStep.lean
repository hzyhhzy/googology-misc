import ParenDetachedTurn
/-!
A new constant column can be obtained by truncating a
stronger one. In a forest power the first column of the
next copy supplies exactly the required low rows.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem bud_drop (P : Table h) (u m : Nat) : (P.bud u m).drop=P := by
  rw [drop,bud_n,Nat.add_sub_cancel,(P.bud_pre _ _).take_eq]

theorem bud_ctrl (ha : a≤P.n) (hp : 0<a) (hm : 0<m) (hh : m≤h) :
    (P.bud a m).top=m := by
  apply control_unique
  · right;rw [bud_n,bud_at ha hh hm,if_pos (Nat.le_refl _)]
    exact Nat.ne_of_gt hp
  intro r hr;rw [bud_n,bud_at ha hh (by omega : 0<r),if_neg (by omega)]

theorem bud_root (ha : a≤P.n) (hp : 0<a) (hm : 0<m) (hh : m≤h) :
    (P.bud a m).root=a := by
  have t := bud_ctrl ha hp hm hh
  have l : (P.bud a m).Live := by unfold Live;rw [t];exact hm
  rw [l.root_eq,t,bud_n,bud_at ha hh hm,if_pos (Nat.le_refl _)]

theorem Detached.bud (w : Detached P a m p) (hh : m≤h) :
    Detached (P.bud a m) a m p := by
  have l := w.le
  have b := w.base
  refine ⟨b,by rw [bud_n];omega,?_⟩
  intro i r pi ix hr
  rw [bud_n] at ix
  rcases Nat.eq_or_lt_of_le ix with e|g
  · subst i
    rw [bud_at (Nat.le_trans b l) hh hr]
    split
    · exact fun _ => .of_le (Nat.le_refl _) (by omega)
    exact fun _ => .zero _ _ _
  rw [←(P.bud_pre a m).eq (by omega : i≤P.n)]
  exact w.safe pi (by omega) hr

variable [R : Rank h]
theorem Pre.bud_desc (p : Pre P Q) (lt : P.n<Q.n) (ap : a≤P.n) (hh : m≤h)
    (col : ∀ r, 0<r → r≤m → Q.p (P.n+1) r=a) : Desc Q (P.bud a m) := by
  let A := Q.take (P.n+1)
  have n : A.n=P.n+1 := Nat.min_eq_left lt
  have eq : A.erase (m+1)=P.bud a m := by
    refine Table.ext n ?_
    intro i hi hu r hr hh'
    rw [erase_n,n] at hu
    have read : A.p i r=Q.p i r := Q.take_p hu _
    rcases Nat.eq_or_lt_of_le hu with e|g
    · subst i
      by_cases le : r≤m
      · rw [A.erase_below (by omega : P.n+1≤A.n) (.inr (by omega)),read,col _ hr le,
          bud_at ap hh hr,if_pos le]
      have f := A.erase_above (by omega : 0<m+1) (by omega : m+1≤r)
      rw [n] at f
      rw [f,bud_at ap hh hr,if_neg le]
    have e : i≤P.n := by omega
    rw [A.erase_below (by omega : i≤A.n) (.inl (by omega)),read,←p.eq e,(P.bud_pre a m).eq e]
  rw [←eq]
  exact (desc_take Q (P.n+1)).trans (fall_erase A (Nat.succ_pos m)).desc

theorem Trunk.powerStep (w : Trunk X n u m) (hh : m≤h)
    (pow : X.top=1 ∧ X.root=n) (head : ∀ r, 0<r → r≤m → X.p n r=u) (k : Nat) :
    Desc (X.expand (k+1)) ((X.expand k).bud u m) := by
  have l := w.live
  have a := w.lt
  have z := w.start
  have e := l.wpos
  apply (X.expand_pre (Nat.le_succ k)).bud_desc _
    (by rw [l.expand_n];omega) hh
  · intro r hr rh
    rw [l.expand_n,show X.n-1+k*X.w+1=X.n+k*X.w by omega,
      l.seam_high (Nat.le_refl _) (by have := pow.1;omega),pow.2,head r hr rh]
  rw [l.expand_n,l.expand_n,Nat.succ_mul];omega

end BM.Table
