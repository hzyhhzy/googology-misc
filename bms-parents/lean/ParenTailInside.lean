import ParenTailMirror
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace TailMirror
variable (w : TailMirror P Q i j p q)
include w

theorem over (mu : Q.Marked) (hu : 0<u) (n : q+u≤Q.n) (hr : 0<r)
    (e : j<Q.p (q+u) r) :
    ∃ t, 0<t ∧ P.p (p+u) r=p+t ∧ Q.p (q+u) r=q+t := by
  have l : q<Q.p (q+u) r := Nat.lt_of_not_ge (fun a =>
    Nat.not_le_of_lt e (w.right.limit mu (by omega) n hr a))
  obtain ⟨t,d⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  exact ⟨t,by omega,(w.body hu n (by omega : 0<t) hr).mpr d,d⟩

theorem overEq (mu : Q.Marked) (hu : 0<u) (n : q+u≤Q.n) (hr : 0<r)
    (e : j≤Q.p (q+u) r) : i≤P.p (p+u) r := by
  rcases Nat.eq_or_lt_of_le e with h|h
  · exact Nat.le_of_eq ((w.hit hu n hr).mpr h.symm).symm
  obtain ⟨t,_,_,_⟩ := w.over mu hu n hr h
  have := w.left.base;omega

theorem path (hu : 0<u) (n : q+u≤Q.n) (hv : 0<v) (hr : 0<r)
    (c : Chain Q r (q+u) (q+v)) : Chain P r (p+u) (p+v) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rcases Nat.eq_or_lt_of_le c.le with e|l
    · rw [show u=v by omega];exact .refl _
    have t := c.next (Nat.ne_of_gt l)
    have a := t.le
    have b := Q.lt (by omega : 0<q+u) r
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : q≤Q.p (q+u) r)
    apply Chain.step
    rw [(w.body hu n (by omega : 0<k) hr).mpr hk]
    rw [hk] at t
    exact ih k (by omega) (by omega) (by omega) t

theorem inner (mp : P.Marked) (mq : Q.Marked) (n : q+v≤Q.n)
    (c : Interior P i (p+u) (p+v)) : Interior Q j (q+u) (q+v) := by
  have ij := w.left.base
  have jq := w.right.base
  have len := w.size
  constructor
  · intro x y hx nx jx hy yx xy jy
    rcases Nat.eq_or_lt_of_le jx with l|l
    · rw [←l];exact jy
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
    obtain ⟨t,ht,a,b⟩ := w.over mq (by omega) (by omega : q+m≤Q.n) (by omega : 0<1) l
    have z := c.first (by omega : p+u<p+m) (by omega) (by omega) (by omega : p+u<p+k)
      (by omega) (by omega) (w.overEq mq (by omega) (by omega) (by omega) jy)
    obtain ⟨_,_,_,_⟩ := w.flip.over mp (by omega) (by omega : p+k≤P.n) (by omega : 0<1) (by omega)
    omega
  intro x y r hx nx hr jx xy yx l
  rcases Nat.eq_or_lt_of_le jx with g|g
  · rw [←g]
    by_cases lo : y≤q
    · have yy := (mq.mono (by omega : x≤Q.n) l (by omega : 1≤r-1))
      exact False.elim (w.right.stop (by omega : q<x) (by omega) (by omega) lo yy)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
    have t := (w.hit (by omega) (by omega : q+m≤Q.n) (by omega : 0<r)).mpr g.symm
    have z := c.higher (by omega) (by omega) hr (by omega) (by omega) (by omega)
      (w.path (by omega) (by omega : q+m≤Q.n) (by omega : 0<k) (by omega) l)
    exact w.flip.overEq mp (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  obtain ⟨t,ht,a,b⟩ := w.over mq (by omega) (by omega : q+m≤Q.n) (by omega : 0<r) g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  have z := c.higher (by omega) (by omega) hr (by omega) (by omega) (by omega)
    (w.path (by omega) (by omega : q+m≤Q.n) (by omega : 0<k) (by omega) l)
  obtain ⟨_,_,_,_⟩ := w.flip.over mp (by omega) (by omega : p+k≤P.n) (by omega : 0<r) (by omega)
  omega

end TailMirror

end BM.Table
