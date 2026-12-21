import ParenSealedRank
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/- On the weak replacement at x the earlier paths and the
low rows from x are exactly those of the input table. -/
namespace Skip
variable (w : Skip X x i m u)
include w

theorem lowPath (l : r<m) : Chain (X.inheritAt x m i) r x y ↔ Chain X r x y := by
  have eq : ∀ j, j≤x → (X.inheritAt x m i).p j r=X.p j r := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with e|a
    · subst j;exact w.lowerCrown.under l
    exact w.lowerCrown.old a _
  exact ⟨fun h => h.same fun _ _ hj => (eq _ hj).symm,fun h => h.same fun _ _ hj => eq _ hj⟩

theorem firstChild (c : Chain X 1 x a) (l : a<x) :
    (X.inheritAt x m i).child a x=X.child a x := by
  have v := c.branch l
  refine Branch.child_eq ⟨v.gt,?_,(w.lowPath w.row).mpr v.path⟩
  rcases Nat.eq_or_lt_of_le v.path.le with e|t
  · exact (by rw [e,w.lowerCrown.under w.row,←e,v.edge])
  rw [w.lowerCrown.old t,v.edge]

theorem routeChild : Branch X u x (X.child u x) :=
  (w.mp.mono w.le w.lastCrown.path (by have := w.row;omega : 1≤m-1)).branch w.lastCrown.lt

theorem childBefore : X.child u x≤i := w.routeChild.low w.firstPath w.ub

theorem weakChild : (X.inheritAt x m i).child u (X.inheritAt x m i).n=X.child u x := by
  rw [w.lowerCrown.size,w.firstChild w.routeChild.ancestor w.lastCrown.lt]

theorem station : (X.inheritAt x m i).Station m u i := by
  refine ⟨Nat.le_of_lt w.ub,by rw [w.lowerCrown.size];exact
    (w.lowPath (by have := w.row;omega)).mpr w.xb,?_⟩
  rw [w.lowerCrown.old w.bx];exact w.low

theorem previousAt : (X.inheritAt x m i).prevStation m u (X.inheritAt x m i).n=i := by
  rw [w.lowerCrown.size]
  let P := X.inheritAt x m i
  have a : i≤P.prevStation m u x :=
    lastHit.maximal (Nat.lt_trans w.ux w.ub) (by have := w.bx;omega) (decide_eq_true w.station)
  have e : P.Station m u (P.prevStation m u x) :=
    of_decide_eq_true (lastHit.hit (by have := w.ub;omega : 0<P.prevStation m u x))
  have b : P.prevStation m u x≤x-1 := lastHit.le _ _
  rcases Nat.eq_or_lt_of_le a with l|l
  · exact l.symm
  have y := e.2.1
  change Chain (X.inheritAt x m i) (m-1) (X.inheritAt x m i).n (P.prevStation m u x) at y
  rw [w.lowerCrown.size,w.lowPath (by have := w.row;omega)] at y
  have z := e.2.2
  unfold P at z b l
  rw [w.lowerCrown.old (by have := w.bx;omega : (X.inheritAt x m i).prevStation m u x<x)] at z
  exact False.elim (Nat.not_lt_of_ge (w.latest _ l (by omega) y) z)

theorem weakFront (h : (X.take x).top=m) :
    (X.inheritAt x m i).capAt (X.inheritAt x m i).n m u=X.take x := by
  have c := w.lastCrown
  have v := w.lowerCrown
  have j : Crown (X.inheritAt x m i) x m u :=
    ⟨v.tipMark,w.ux,c.lt,by rw [v.size];omega,c.row,c.hh,
      (w.lowPath (by have := w.row;omega)).mpr c.path⟩
  rw [v.size]
  refine Table.ext (j.n.trans w.len.symm) ?_
  intro y _ hy r _ _
  rw [j.n] at hy
  rw [X.take_p hy]
  rcases Nat.eq_or_lt_of_le hy with e|l
  · subst y
    rcases Nat.lt_trichotomy r m with a|a|a
    · rw [j.beforeRow a,v.under a]
    · rw [a,j.hit,w.edge]
    have b := top_zero (by omega : (X.take x).top<r)
    rw [w.len,X.take_p (Nat.le_refl x)] at b
    rw [j.above a,b]
  rw [j.prior l,v.old l]

end Skip

end BM.Table
