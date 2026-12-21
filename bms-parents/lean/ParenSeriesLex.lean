import ParenTrim
/-!
A partial deletion increases the lexicographic order. The
first disagreement lies in the final tree of the shorter table,
possibly at the first column after the compared copy.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat}

theorem Series.copy (w : Series X A Y a m k) (hj : j < k)
    (hi : a < i) (ht : i ≤ a+m) (hr : 0 < r) :
    X.p (i+j*m) r=move (a+1) (j*m) (X.p i r) := by
  have t : i ≤ A.n := by rw [w.strip.width];omega
  have q := w.strip.copy hj
  have e := q.shift hi t hr
  rw [X.take_p (by rw [Nat.succ_mul];omega : i+j*m ≤ a+(j+1)*m)] at e
  have u := (w.strip.copy (by omega : 0 < k)).shift hi t hr
  rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero,Nat.one_mul,X.take_p ht,move_zero] at u
  rw [e,u]

theorem Series.edge (w : Series X A Y a m k) (hj : j ≤ k) (hy : a < Y.n)
    (hm : 0 < m) : X.p (a+j*m+1) 1 ≤ a := by
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · subst j
    rw [←w.cut.first (by have := w.cut.size;omega)]
    exact Nat.le_of_lt_succ (Y.lt (Nat.succ_pos _) _)
  have q := w.strip.copy lt
  have le : a+j*m < (X.take (a+(j+1)*m)).n := by
    have f := q.size
    rw [take_n,Nat.succ_mul,w.strip.width] at f
    rw [take_n,Nat.succ_mul];omega
  have g := q.first le
  rw [X.take_p (by rw [Nat.succ_mul];omega : a+j*m+1 ≤ a+(j+1)*m)] at g
  rw [←g];exact Nat.le_of_lt_succ (A.lt (Nat.succ_pos _) _)

theorem Series.rise (w : Series X A Y a m k) (v : Series Z A Y a m l)
    (y : Sibling A Y a) (lt : l<k) (short : Y.n ≤ A.n+1)
    (e : Diff X Y Y.n r) : X ≺ₗ Z := by
  have a1 := y.y.pos
  have a2 := y.x.pos
  have n := w.strip.width
  have len : Z.n=Y.n+l*m := by have := v.cut.size;omega
  have lx := w.cut.size
  have bound : l*m ≤ k*m := Nat.mul_le_mul_right _ (Nat.le_of_lt lt)
  have old : X.take (a+l*m)=Z.take (a+l*m) := by
    by_cases hz : l=0
    · rw [hz,Nat.zero_mul,Nat.add_zero]
      exact w.cut.common.trans v.cut.common.symm
    exact w.strip.agree v.strip l (by omega) (Nat.le_refl _) (by omega)
  have past : ∀ i, i < Y.n+l*m → ∀ s, X.p i s=Z.p i s := by
    intro i hi s
    by_cases h : i ≤ a+l*m
    · exact common_initial old h _
    by_cases h0 : s=0
    · rw [h0,base,base]
    let j := i-l*m
    have ja : a < j := by unfold j;omega
    have jb : j < Y.n := by unfold j;omega
    rw [show i=j+l*m by unfold j;omega,w.copy lt ja (by omega) (by omega : 0<s),
      v.cut.shift ja (Nat.le_of_lt jb) (by omega : 0<s),e.cols j jb]
  by_cases h : Y.n ≤ a+m
  · refine (Diff.mk (by omega : 0 < Y.n+l*m) (by omega) (by omega) past ?_ ?_
      : Diff X Z (Y.n+l*m) r).lex
    · intro s hs
      by_cases hz : s=0
      · rw [hz,base,base]
      rw [w.copy lt a1 h (by omega : 0<s),v.cut.shift a1 (Nat.le_refl _) (by omega : 0<s),e.rows _ hs]
    rw [w.copy lt a1 h e.rpos,v.cut.shift a1 (Nat.le_refl _) e.rpos]
    exact move_mono e.lt
  refine (Diff.mk (by omega : 0 < Y.n+l*m) (by omega) (by omega) past ?_ ?_
      : Diff X Z (Y.n+l*m) 1).lex
  · intro s hs;rw [show s=0 by omega,base,base]
  have edge := w.edge (by omega : l+1 ≤ k) a1 (by omega)
  have c := (y.y.path.next (by omega)).le
  rw [Nat.succ_mul,show a+(l*m+m)+1=Y.n+l*m by omega] at edge
  rw [v.cut.shift a1 (Nat.le_refl _) (by omega : 0<1),move_ge c]
  omega

end BM.Table
