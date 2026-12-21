import ParenQuietBed
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {N : Nat} {c' c₀ F H : Nat → Nat}

/-- The retained part of a run of siblings begins at p+1. The
outer suffix is attached to the new copy of this root at a+1. -/
structure PoolJoin (P Q U : Table h) (a p x : Nat) (f : Nat → Nat) : Prop where
  mp : P.Marked
  mq : Q.Marked
  ap : a<p
  px : p<x
  left : Wall P (a+1) x
  stop : Capped P (a+1) 1 x
  pre : Pre U Q
  right : Wall Q (a+1) U.n
  halt : Capped Q (a+1) 1 U.n
  part : Slot (P.take x) U a h p a
  used : ¬Auxiliary P (p+1)
  free : f (a+1)≤p

namespace PoolJoin
variable (w : PoolJoin P Q U a p x f)
include w

theorem size : x+a=U.n+p := by
  have e := w.part.size;rw [take_n,Nat.min_eq_left w.left.le] at e;exact e

theorem outer (v : Tended P f) : ClearAt f x :=
  v.clear w.left (fun _ => Nat.le_trans w.free (Nat.le_of_lt w.px))

theorem inner (v : Tended P f) : ClearAt f p :=
  v.clear ((w.part.detached.wall.mono (Nat.le_succ _) w.ap).extendLeft w.left) (fun _ => w.free)

theorem house (old : Tended P f) (hu : 0<u) (n : a+u≤U.n) :
    Housed Q (joinEnds p a f f) (a+u) := by
  have := w.size;have := w.left.le;have := w.ap
  obtain ⟨i,t,l,r,b,d⟩ := old.house (by omega : 0<p+u) (by omega)
  have pi : p<i := Nat.lt_of_not_ge fun e => by
    have y := w.inner old b.pos e;rw [d (Nat.le_refl _) b.base] at y;omega
  have tx := w.outer old b.pos (by omega)
  rw [d (Nat.le_refl _) b.base] at tx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤i)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤t)
  have src := QuietPrefix.restrict w.mp w.left w.stop (by omega : a+1≤p+k) (by omega)
  have dst := QuietPrefix.extend w.pre w.mq w.right w.halt (by omega : a+1≤a+k) (by omega)
  have e := w.part.hinge.parallel.bed (w.mp.take _) (w.mq.pre w.pre) (by omega) (src.bed tx b)
  refine ⟨a+k,a+v,by omega,by omega,dst.bed (by omega) e,?_⟩
  intro y hy yt
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤y)
  rw [joinEnds.after (by omega : 0<j),d (by omega : p+k≤p+j) (by omega),Nat.add_sub_cancel_left]

end PoolJoin

end BM.Table
