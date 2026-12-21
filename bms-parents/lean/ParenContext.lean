import ParenHingePaste
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- X starts with the capped weak table and its remaining
columns can still point as far as the penultimate station i. -/
structure Context (P X : Table h) (m t u i : Nat) : Prop extends Route P m t u where
  pt : P.Station m u i
  ui : u<i
  lastLt : i<P.n
  front : Pre (P.capAt P.n m u) X
  mx : X.Marked
  det : Detached X i m P.n

namespace Context
variable (w : Context P X m t u i)
include w

theorem live : Crown P i m u := w.ground.crown w.pt w.ui

theorem eq (l : a<P.n) : X.p a r=P.p a r := by
  rw [←w.front.eq (by rw [w.endCap.n];omega : a≤(P.capAt P.n m u).n),w.endCap.prior l]

theorem same (o : Safe i (m-1) r a) : (P.capAt i m u).p a r=X.p a r := by
  have c := w.live
  have e := w.lastLt
  have f := o.le
  rw [w.eq (by omega : a<P.n)]
  rcases o with l|⟨rfl,g⟩
  · exact c.prior l _
  exact c.beforeRow (by have := w.ui;have := w.high;omega)

theorem shortHinge :
    Hinge (X.stitch (P.capAt i m u) P.n) X i m i P.n := by
  have c := w.live
  have a := w.det.hinge (Nat.le_of_eq c.n.symm) (fun {_ _} h => w.same h)
  rw [c.n] at a;exact a.flip

theorem shortMark {Y : Table h} (e : Hinge Y X i m i P.n) (b : Pre (P.capAt i m u) Y) :
    Y.Marked := by
  have c := w.live
  apply e.prolong _ w.mx b c.n c.mark
  have y := c.oldBack w.ord w.pt.2.2
  rw [c.n] at y
  rw [←b.eq (Nat.le_of_eq c.n.symm),w.eq w.lastLt]
  exact y.pre b (Nat.le_trans (Table.le _ _ _) (Nat.le_of_eq c.n.symm))

variable [R : Rank h]

theorem shortBound (e : Hinge Y X i m i P.n) (b : Pre (P.capAt i m u) Y) : Y ≼ʳ X := by
  have c := w.live
  have d := w.endCap
  have y := b.take_eq
  have x := w.front.take_eq
  rw [c.n] at y
  rw [d.n] at x
  have z : Hinge (P.capAt i m u) (P.capAt P.n m u) i m i (P.capAt P.n m u).n := by
    rw [d.n];have := e.keep 0;rw [Nat.add_zero,Nat.add_zero,y,x] at this;exact this
  have im := z.point (by have := w.ui;omega : 0<i) (by
    intro r hr
    rw [d.n]
    apply (w.mp.mono (Nat.le_refl _) w.pt.2.1 (by omega : r≤m-1)).same
    intro a _ h
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · exact d.beforeRow hr
    exact d.prior lt _) (by
    intro r hr hm
    rw [d.n]
    rcases Nat.eq_or_lt_of_le hm with e|l
    · subst r;rw [c.hit];exact .step (by rw [d.hit];exact .refl _)
    rw [c.above l];exact .zero _ _ _)
  exact e.image (w.shortMark e b) w.mx (by rw [y,x];exact im :
    Image (Y.take i) (X.take P.n) i m (move i ((P.capAt P.n m u).n-i)))

end Context

end BM.Table
