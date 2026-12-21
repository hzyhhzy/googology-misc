import ParenStandLink
/-!
Materials that may be inserted just before a detached
continuation. The mark condition uses a path only in row m.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

structure Spare (T A : Table h) (b m p : Nat) : Prop where
  target : T.Marked
  det : Detached T b m p
  base : b≤A.n
  ma : A.Marked
  same : ∀ ⦃x r⦄, Safe b (m-1) r x → A.p x r=T.p x r
  back : Chain A m (A.p b m) (T.p b m)
  rank : ∀ ⦃Z⦄, Hinge Z T b m A.n p → Pre A Z → Z.Marked → Z ≼ʳ T

namespace Spare
theorem use (s : Spare V A b m p) :
    Hinge (V.stitch A p) V b m A.n p ∧ (V.stitch A p).Marked ∧ V.stitch A p ≼ʳ V := by
  have y := (s.det.hinge s.base s.same).flip
  have x := V.stitch_pre A p
  have z : (V.stitch A p).Marked := by
    apply y.prolong _ s.target x rfl s.ma
    rw [←x.eq s.base]
    exact s.back.pre x (Nat.le_trans (A.le _ _) s.base)
  exact ⟨y,z,s.rank y x z⟩

theorem image (s : Stored V p B) (det : Detached V b m p) (mv : V.Marked)
    (ma : A.Marked) (same : ∀ ⦃x r⦄, Safe b (m-1) r x → A.p x r=V.p x r)
    (back : Chain A m (A.p b m) (V.p b m)) (im : Image A B b m f) : Spare V A b m p := by
  refine ⟨mv,det,im.anchor,ma,same,back,?_⟩
  intro Z e a mz
  apply s.image e mv mz (f:=f)
  rw [a.take_eq];exact im

theorem change (s : Spare V A b m p) (e : Renovate Q A b m)
    (eq : Q.take b=A.take b) (mq : Q.Marked) : Spare V Q b m p := by
  have r : Chain Q m (Q.p b m) (V.p b m) := by
    rw [common_initial eq (Nat.le_refl b)]
    exact s.back.same fun _ _ hi => common_initial eq (Nat.le_trans hi (A.le _ _)) _
  refine ⟨s.target,s.det,e.ax,mq,fun {_ _} h => (e.same h).trans (s.same h),r,?_⟩
  intro Z sl x mz
  obtain ⟨v,m,l⟩ := s.use
  exact (e.rank x (V.stitch_pre A p) (sl.trans v.flip) mz m).trans l
end Spare

theorem Stored.lower (l : X.Live) (mx : X.Marked) (hp : p<X.n)
    (c : Chain X 1 X.n (p+1)) : Stored X p X.lower := by
  apply (l.retained mx 1 hp c).desc mx (Nat.le_of_lt hp) (desc_take _ _)
  change Pre (X.take p) X.lower
  refine ⟨by rw [l.lower_n,take_n];omega,?_⟩
  intro i hi r;rw [take_n] at hi;rw [X.take_p (by omega : i≤p),lower_old (by omega : i<X.n)]

omit R in
theorem Ground.bridge (w : Ground P Q m t u k f)
    (pt : P.Station m u i) : Chain Q m (Q.p (f u) m) (Q.p (f i) m) := by
  rcases Nat.eq_or_lt_of_le pt.1 with eq|l
  · rw [eq];exact .refl _
  have g := w.gap pt l
  rw [w.chart.exact g pt.2.1.le _ w.row,w.atRow pt l]
  have c := w.chart.path (Nat.le_of_lt w.length) (w.link.trans (Chain.one P m t))
  exact c.next (Nat.ne_of_gt (w.chart.mono (Nat.lt_of_lt_of_le (P.lt w.pos m) w.tu)
    (Nat.le_of_lt w.length)))

omit R in
theorem Stand.bridge (v : Stand Q U V a b m) (same : U.p a m=Q.p a m)
    (c : Chain Q m (Q.p a m) (Q.p b m)) : Chain V m (V.p b m) (Q.p b m) := by
  rw [v.high (Nat.le_refl _),same]
  exact c.same fun _ _ hx =>
    v.atPoint (.inl (Nat.lt_of_le_of_lt hx (Nat.lt_of_lt_of_le (Q.lt v.pos _) v.le)))

end BM.Table
