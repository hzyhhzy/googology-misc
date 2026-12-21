import ParenHingeSlide
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Detached.pre (d : Detached X a m p) (e : Pre Y X) (l : p≤Y.n) :
    Detached Y a m p := by
  refine ⟨d.base,l,?_⟩
  intro x r hx hu hr hp
  rw [e.eq hu] at hp ⊢
  exact d.safe hx (Nat.le_trans hu e.le) hr hp

theorem RoundFrame.nextPath (w : RoundFrame P Q V m t u k α i j d l f)
    (hr : r<m) : Chain V r (l+k) (j+k) := by
  have a := w.leg.dst.2.1.squeeze w.stop.2.1 w.later
  by_cases e : r=0
  · subst r;exact .base _ (Nat.add_le_add_right w.later _)
  have y := w.follow (Nat.le_refl _) (by omega : 0<r) (fun _ => hr)
    (w.mp.mono w.stop.2.1.le a (by omega))
  rw [w.chart.shift w.al,w.chart.shift w.aj] at y
  exact y

variable [R : Rank h]

theorem Spare.retain (s : Spare V A b m p) (e : Pre A Z) :
    Chain Z m (Z.p b m) (V.p b m) := by
  rw [←e.eq s.base]
  exact s.back.pre e (Nat.le_trans (A.le _ _) s.base)

theorem Piece.detachChosen (w : Piece P m t u i j d y z s) :
    Detached (P.chosen m t u d z s) u m (P.n-1) :=
  w.trunk.detached.pre w.chosenPre w.kin.qy

theorem RoundFrame.useTree (w : RoundFrame P Q V m t u k α i j d l f)
    (piece : Piece P m t u i j d y z s)
    (tr : Trail (P.chosen m t u d z s) P u i (P.n-1) d c s g)
    (cj : c≤j) {F : Nat → Nat}
    (e : Rebase (P.chosen m t u d z s) X (P.n-1) B.n F)
    (same : ∀ x, x≤u → F x=f x) (b : Pre B X) (free : Detached X (f u) m B.n)
    (a : Stand Q B A (f u) (f i) m) (sp : Spare V A (f i) m (d+k-1)) :
    ∃ Z G, Hinge Z V (f i) m A.n (d+k-1) ∧ Pre A Z ∧ Z.Marked ∧ Z ≼ʳ V ∧
      Approach X Z (f u) s G ∧ G (f u)=f i ∧ G X.n=A.n+(c+k-(d+k-1)) := by
  obtain ⟨G,v⟩ := w.moveTrail tr piece.detachChosen e same cj piece.sm
  obtain ⟨h,mz,rk⟩ := sp.use
  have pre := V.stitch_pre A (d+k-1)
  have sh := a.slide
  rw [←b.take_eq] at sh
  obtain ⟨H,q⟩ := v.attach free w.stay w.di
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans cj w.later) _) w.endAt)
    piece.sm sh h pre (sp.retain pre)
  exact ⟨_,H,h,pre,mz,rk,q⟩

end BM.Table
