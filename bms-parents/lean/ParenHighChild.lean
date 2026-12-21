import ParenWeakRoute
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- In a standard prefix, a run of equal parent addresses at
the later end of a comparable pair propagates to the earlier end. -/
theorem Pair.repeatEdge (p : Pair P r i x) (g : P.Good)
    (l : r<s) (e : P.p i (r+1)=u) (q : P.p x s=u) : P.p i s=u := by
  have mp := g.ordinary.marked
  have y := Nat.le_trans (Nat.le_of_lt p.lt) p.le
  suffices P.p x s=P.p i s by rw [←this,q]
  induction s using Nat.strongRecOn with
  | ind s ih =>
    apply Nat.le_antisymm
    · exact (g.order (Nat.zero_le _) p).lead s l (fun j a b =>
        ih j b a (Nat.le_antisymm
          (by rw [←e,p.eq];exact mp.row_le p.le (by omega))
          (by rw [←q];exact mp.row_le p.le (by omega))))
    rw [q,←e];exact mp.row_le y l

theorem Good.highChild (g : P.Good) (hx : x≤P.n) (pos : 0<u)
    (hr : 0<r) (hit : P.p x r=u) (e : Branch P u x a) :
    P.p a r=u := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have o := g.ordinary
    have m := o.marked
    have un := e.gt
    have ax := e.path.le
    have hh : r≤h := by
      apply Nat.le_of_not_gt;intro f
      rw [P.above f] at hit;omega
    obtain ⟨k,⟨kp,ku⟩,first⟩ := firstWitness (F:=fun i => 0<i ∧ P.p x i=u) ⟨r,hr,hit⟩
    have kr : k≤r := Nat.le_of_not_gt fun l => first r l ⟨hr,hit⟩
    by_cases b : k=1
    · subst k
      have v : Branch P u x x := ⟨by omega,ku,.refl _⟩
      rw [e.unique v,hit]
    have near := o.nearby hx kp
    unfold Nearby at near;rw [ku] at near
    have l : u<P.p x (k-1) := by
      have := near.le
      exact Nat.lt_of_le_of_ne this (fun e => first (k-1) (by omega) ⟨by omega,e.symm⟩)
    obtain ⟨y,c,uy,hy⟩ := near.direct l
    have yx := Nat.lt_of_le_of_lt c.le (P.lt (by omega : 0<x) (k-1))
    have path : Chain P (k-1) x y :=
      .step (m.mono (Nat.le_trans (P.le _ _) hx) c (Nat.sub_le _ _))
    have pair : Pair P (k-1) y x :=
      ⟨by omega,by omega,yx,hx,path,by rw [Nat.sub_add_cancel kp,hy,ku]⟩
    have d := pair.repeatEdge g (by omega : k-1<r) (by rw [Nat.sub_add_cancel kp,hy]) hit
    have f := m.mono hx path (by omega : 1≤k-1)
    exact ih y yx (by omega) d ⟨e.gt,e.edge,e.path.squeeze f (e.low f uy)⟩

theorem Crossing.firstRoof (w : Crossing P m t u u j d)
    (h : P.p (P.child u P.n) (m+1)≠u) : Leg P m t u u j d := by
  refine ⟨w,?_⟩
  intro x r dx xj hr e
  have xn := Nat.le_trans (Nat.le_of_lt xj) w.jn
  have a := w.good.highChild xn w.up hr e ⟨w.arm.gt,w.arm.edge,w.stem dx xn⟩
  apply Nat.le_of_not_gt;intro gt;apply h
  rw [w.arm.child_eq]
  exact Nat.le_antisymm (by rw [←w.arm.edge];exact w.mp.row_le w.dn (by omega))
    (by rw [←a];exact w.mp.row_le w.dn (by omega))

end BM.Table
