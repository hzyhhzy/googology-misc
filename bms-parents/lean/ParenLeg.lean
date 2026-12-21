import ParenRoute
/-!
Consecutive stations and the child on the first-row path.
The interval before this child is not used in its subtree.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def prevStation (P : Table h) (m u j : Nat) :=
  lastHit (fun i => decide (P.Station m u i)) (j-1)

structure Crossing (P : Table h) (m t u i j d : Nat) : Prop extends Route P m t u where
  src : P.Station m u i
  dst : P.Station m u j
  lt : i<j
  between : ∀ ⦃y⦄, i<y → y<j → ¬P.Station m u y
  arm : Branch P i P.n d

theorem Route.previous (w : Route P m t u) (c : P.Station m u j) (lt : u<j) :
    Crossing P m t u (P.prevStation m u j) j (P.child (P.prevStation m u j) P.n) := by
  have p : u≤P.prevStation m u j := lastHit.maximal w.up (by omega) (decide_eq_true w.first)
  have f : P.Station m u (P.prevStation m u j) :=
    of_decide_eq_true (lastHit.hit (by have := w.up;omega : 0<P.prevStation m u j))
  have g : P.prevStation m u j≤j-1 := lastHit.le _ _
  have r := w.mp.mono (Nat.le_refl _) f.2.1 (by have := w.high;omega : 1≤m-1)
  refine ⟨w,f,c,by omega,?_,r.branch (by have := c.2.1.le;omega)⟩
  intro y hy hy' e
  have no : y≤P.prevStation m u j := lastHit.maximal (by omega) (by omega) (decide_eq_true e)
  omega

namespace Crossing
theorem ui (w : Crossing P m t u i j d) : u≤i := w.src.1
theorem ip (w : Crossing P m t u i j d) : 0<i := Nat.lt_of_lt_of_le w.up w.ui
theorem jn (w : Crossing P m t u i j d) : j≤P.n := w.dst.2.1.le
theorem uj (w : Crossing P m t u i j d) : u<j := Nat.lt_of_le_of_lt w.ui w.lt
theorem dj (w : Crossing P m t u i j d) : d≤j :=
  w.arm.low (w.mp.mono (Nat.le_refl _) w.dst.2.1 (by have := w.high;omega)) w.lt
theorem dn (w : Crossing P m t u i j d) : d≤P.n := w.arm.path.le
theorem vd (w : Crossing P m t u i j d) : P.child u P.n≤d :=
  w.child.low w.arm.path (Nat.lt_of_le_of_lt w.ui w.arm.gt)
theorem stem (w : Crossing P m t u i j d) (dx : d≤x) (xn : x≤P.n) :
    Chain P 1 x d := w.ord.forest (Nat.le_refl _) w.arm.path dx xn
theorem tree (w : Crossing P m t u i j d) (dx : d<x) (xn : x≤P.n) :
    d≤P.p x 1 := w.ord.inside (Nat.le_refl _) w.arm.path dx xn
theorem safe (w : Crossing P m t u i j d) (dx : d≤x) (xn : x≤P.n) (hr : 0<r) :
    Clean i i d (P.p x r) := by
  have f := w.mp.first xn hr
  by_cases lt : P.p x r<i
  · exact .inl lt
  right
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt lt) with e|e
  · exact .inl e.symm
  exact .inr ((show Branch P i x d from ⟨w.arm.gt,w.arm.edge,w.stem dx xn⟩).low f e)
theorem ji (w : Crossing P m t u i j d) : Chain P (m-1) j i :=
  w.src.2.1.squeeze w.dst.2.1 (Nat.le_of_lt w.lt)
theorem rejoin (w : Crossing P m t u i j d) : Chain P m (P.p j (m-1)) i := by
  by_cases c : Chain P m (P.p j (m-1)) i
  · exact c
  obtain ⟨y,f,l,a⟩ := w.mp.find_jump w.row w.jn (.one _ _ _)
    (w.ji.next (Nat.ne_of_gt w.lt)) c
  have v := w.dst.2.1.trans (.step f)
  have b := w.ui
  have g := (w.src.2.1.squeeze v (Nat.le_of_lt l))
  have q := w.ord.route w.row v.le (.one P m y) g (Nat.le_of_lt a)
  have sm := (q.next (Nat.ne_of_gt a)).le
  have := w.src.2.2
  exact False.elim (w.between l (Nat.lt_of_le_of_lt f.le (P.lt (by have := w.lt;omega : 0<j) _))
    ⟨by omega,v,by omega⟩)

theorem endTie (w : Crossing P m t u i j d) : P.Tie (m-1) t j := w.same w.dst w.uj

theorem middle (w : Crossing P m t u i j d) (gt : u<i) : P.Tie (m-1) i j :=
  fun y hy => (w.endTie y hy).trans (w.same w.src gt y hy).symm

end Crossing

structure Leg (P : Table h) (m t u i j d : Nat) : Prop extends Crossing P m t u i j d where
  ceiling : ∀ ⦃x r⦄, d≤x → x<j → 0<r → P.p x r=i → r≤m

end BM.Table
