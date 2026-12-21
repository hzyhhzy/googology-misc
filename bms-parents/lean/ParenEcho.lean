import ParenIncident
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem LastSpan.earlier (e : LastSpan P i s u v) (w : Wall P i d) (l : d<v) :
    d≤u := Nat.le_of_not_gt fun g => Nat.not_le_of_lt l (e.span.force w e.left.base g)

structure Echo (P Q : Table h) (a b p q i t s d u v : Nat) : Prop
    extends History P Q a b p q i t where
  new : Incident Q i s u (q+v)
  old : Incident P i s d (p+v)
  td : t≤d
  live : 0<v

namespace History
variable (w : History P Q a b p q i t)
include w

theorem ia : i≤a := Nat.le_trans w.root.base w.before

theorem echo (h : Incident Q i s u (q+v)) (l : 0<v) :
    Echo P Q a b p q i t s (P.prevWall i (p+v)) u v := by
  have g := (w.rightWall w.ia).mpr h.right
  have c := (w.rightCap w.ia).mpr h.capped
  have ctrl := w.ctrl l h.right.le
  have a := w.ia;have := w.ap;have := w.aq;have := w.before
  have lv : i<p+v := by omega
  obtain ⟨z,d⟩ := P.prevWall_spec lv g.le
  have f := prevWall_ge w.root (by omega : t<p+v)
  refine ⟨w,h,.locate g lv h.high c (by rw [ctrl];exact h.low) ?_
    (by rw [ctrl];exact h.pos) ?_,f,l⟩
  · rw [ctrl]
    exact (w.eq (w.edge l h.right.le h.pos) (.fixed w.ia)).mpr h.back
  intro cap
  rcases Nat.le_total (P.prevWall i (p+v)) p with e|e
  · obtain ⟨k,hk,y,j⟩ := w.bound h.high f e d cap
    exact h.noEarlier y (by omega) j
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le e
  rw [hk] at d cap z
  exact h.noEarlier ((w.rightWall w.ia).mp d) (by omega) ((w.rightCap w.ia).mp cap)

end History

namespace Echo
variable (w : Echo P Q a b p q i t s d u v)
include w

theorem earlyLeft (h : d≤a) : d≤u :=
  w.new.earlier (w.retain w.td h w.old.left) (by have := w.aq;have := w.live;omega)

theorem rightLeft (c : u<q+k) (hk : 0<k) : d<p+k := by
  by_cases e : p≤d
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
    have b := (w.rightWall w.ia).mp w.old.left
    have := w.new.earlier b (by have := w.old.span.lt;omega)
    omega
  omega

theorem meets (l : u<q) : d<p := by
  by_cases e : p≤d
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
    have b := (w.rightWall w.ia).mp w.old.left
    have := w.new.earlier b (by have := w.old.span.lt;omega)
    omega
  omega

theorem calm (b0 : Watch P i t) (c : u<q+k) (hk : 0<k) (l : k≤v) :
    Calm P i (p+k) := w.old.calm b0 w.td (w.rightLeft c hk) (by omega)

end Echo

end BM.Table
