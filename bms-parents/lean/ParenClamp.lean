import ParenPinned
/-!
Data for one contraction at the actual addresses. The
shorter return is represented by its original columns,
including the last column, and offers the generator.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

structure Clamp (X Y G : Table h) (a d : Nat) : Prop where
  mx : X.Marked
  my : Y.Marked
  mg : G.Marked
  live : G.Live
  bound : a<G.root
  pos : 0<d
  right : Y.n<G.n
  view : Slide Y X G.root (d*G.w) G.top
  active : 1<Y.top
  top : X.top=Y.top
  parent : Y.root≤a
  root : X.root=Y.root
  order : Y.n=G.root → G.top<Y.top
  prior : ∀ ⦃i⦄, i<Y.n → ∀ r, Y.p i r=G.p i r
  terminal : ∀ ⦃r⦄, r<Y.top → Y.p Y.n r=G.p Y.n r
  prev : ∀ ⦃i⦄, i<X.n → ∀ r, X.p i r=(G.pump d).p i r
  low : ∀ ⦃r⦄, r<X.top → X.p X.n r=(G.pump d).p X.n r
  descend : Desc Y G

theorem Reel.clamp [R : Rank h] (w : Reel P G n t m i d) (q : Target P n t m u) :
    Clamp ((P.capAt P.n m t).repin n t u) ((P.capAt i m t).repin n t u)
      (G.repin n t u) (n-1) d := by
  have y := w.bloom.aimed q
  have x := w.aimed q
  have g := w.tg q
  have pr := w.pinPump q
  have ct := w.crown
  have cs := w.bloom.crown
  have f := w.log.fair.repin_diff w.bloom.band q.tu q.lt w.strict
  have s := w.bloom.atTop q
  have active := w.atTop q
  have ht := q.lt
  refine ⟨x.mark,y.mark,g.mark,g.live w.live,?_,w.positive,?_,?_,by rw [s];exact w.high,
    active.trans s.symm,by rw [w.bloom.atRoot q];omega,
    (w.atRoot q).trans (w.bloom.atRoot q).symm,?_,?_,?_,?_,?_,?_⟩
  · rw [w.tgRoot q];have := w.internal;omega
  · rw [repin_n,cs.n,repin_n];exact w.short
  · rw [w.tgRoot q,w.tgWidth q,g.top w.live]
    exact w.projection.pin y x w.internal w.live
  · rw [w.tgRoot q,repin_n,cs.n,s,g.top w.live]
    exact w.lastHead
  · rw [repin_n,cs.n];intro j hj r;exact (f.cols _ hj _).symm
  · rw [repin_n,cs.n,s];intro r hr;exact (f.rows _ hr).symm
  · rw [repin_n,ct.n]
    intro j hj r
    rw [←pr.eq (show j≤(P.repin n t u).n from Nat.le_of_lt hj)]
    exact repin_past _ w.pos ht (ct.prior hj _)
  · rw [repin_n,ct.n,active]
    intro r hr
    rw [←pr.eq (show P.n≤(P.repin n t u).n from Nat.le_refl _)]
    exact repin_past _ w.pos ht (ct.beforeRow hr)
  exact (w.descend.repin w.pos ht (Nat.le_trans (Nat.le_of_lt ht) w.startG) g.route).2.2

namespace Clamp
theorem left (w : Clamp X Y G a d) : G.root ≤ Y.n := w.view.le
theorem len (w : Clamp X Y G a d) : X.n=Y.n+d*G.w := w.view.len
theorem lty (w : Clamp X Y G a d) : a<Y.n := Nat.lt_of_lt_of_le w.bound w.left
theorem ltx (w : Clamp X Y G a d) : a<X.n := by have := w.lty;have := w.len;omega
theorem ltg (w : Clamp X Y G a d) : a<G.n := Nat.lt_trans w.bound w.live.lt

theorem xy (w : Clamp X Y G a d) : X.take a=Y.take a :=
  take_same _ (Nat.le_of_lt w.ltx) (Nat.le_of_lt w.lty)
    (fun _ hi _ => w.view.old (.inl (Nat.lt_of_le_of_lt hi w.bound)))

theorem yg (w : Clamp X Y G a d) : Y.take a=G.take a :=
  take_same _ (Nat.le_of_lt w.lty) (Nat.le_of_lt w.ltg)
    (fun _ hi => w.prior (Nat.lt_of_le_of_lt hi w.lty))

end Clamp
end BM.Table
