import ParenSpare
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- In a good prefix a direct high edge is already present on
the first child of its target. -/
theorem Good.childEdge (w : P.Good) (ip : 0<i) (xn : x≤P.n)
    (b : Branch P i x d) (hr : 0<r) (hit : P.p x r=i) : P.p d r=i := by
  have o := w.ordinary
  have mp := o.marked
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have ix := Nat.lt_of_lt_of_le b.gt b.path.le
    have rh : r≤h := by
      apply Nat.le_of_not_gt;intro g
      rw [P.above g] at hit;omega
    let q := BM.first (fun v => decide (P.p x v=i)) r
    have q0 : 0<q := Nat.pos_of_ne_zero (fun e =>
      BM.first.none e hr (Nat.le_refl _) (decide_eq_true hit))
    have eq : 0<q ∧ P.p x q=i := ⟨q0,of_decide_eq_true (BM.first.hit (Nat.ne_of_gt q0))⟩
    have qr : q≤r := BM.first.le _ _
    by_cases one : q=1
    · have e : Branch P i x x := ⟨ix,by rw [←one];exact eq.2,.refl _⟩
      rw [b.unique e,hit]
    have path : Chain P (q-1) x i := by
      rw [←eq.2];exact mp.mono xn (.one _ _ _) (Nat.sub_le _ _)
    obtain ⟨y,c,iy,lt,g⟩ := path.crossed (Nat.lt_succ_self i) (by omega)
    have py : P.p y (q-1)=i := by have := g.le;omega
    have yx : y<x := by
      rcases Nat.eq_or_lt_of_le c.le with e|e
      · subst y
        exact False.elim (BM.first.earlier (by omega : 0<q-1) (by omega : q-1<q) (decide_eq_true py))
      exact e
    have yn := Nat.le_trans c.le xn
    have pq : P.p y q=i := by
      have a := o.route q0 xn (.one P q x) c (by rw [eq.2];omega)
      rw [eq.2] at a
      have := (a.next (by omega)).le
      have := mp.row_le yn (Nat.sub_le q 1)
      omega
    have f : Pair P (q-1) y x :=
      ⟨by omega,by omega,yx,xn,c,by rw [Nat.sub_add_cancel q0,pq,eq.2]⟩
    have all : ∀ s, q≤s → s≤r → P.p y s=i := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s rec =>
        intro lo hi
        have hi' := mp.row_le yn lo
        have le := (w.order (Nat.zero_le _) f).lead s (by omega) (by
          intro a ha h'
          rw [rec _ h' (by omega) (by omega)]
          have := mp.row_le xn (by omega : q≤a)
          have := mp.row_le xn (by omega : a≤r)
          have := eq.2;omega)
        have := mp.row_le xn hi
        omega
    have c1 := mp.mono xn c (by omega : 1≤q-1)
    exact ih y yx yn ⟨b.gt,b.edge,b.path.squeeze c1 (b.low c1 (by omega))⟩
      (all r qr (Nat.le_refl _))

theorem Leg.allRows (w : Leg P m t u i j d) (dx : d≤x) (xn : x≤P.n)
    (hr : 0<r) (hit : P.p x r=i) : r≤m := by
  have e := w.good.childEdge w.ip xn ⟨w.arm.gt,w.arm.edge,w.stem dx xn⟩ hr hit
  rcases Nat.eq_or_lt_of_le w.dj with g|g
  · subst d
    apply Nat.le_of_not_gt;intro h
    have := w.mp.row_le w.jn (Nat.le_of_lt h)
    have := w.dst.2.2;have := w.ui;omega
  exact w.ceiling (Nat.le_refl _) g hr e
end BM.Table
