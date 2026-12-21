import ParenHouseBuild
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem localBlock (hi : 0<i) (b : LocalBlock P (p+i) (p+t)) :
    LocalBlock Q (q+i) (q+t) := by
  have n := b.le
  have l := b.base
  have z := w.size
  refine ⟨by omega,by omega,by omega,?_,?_,?_,w.screen hi (by omega) b.screen⟩
  · intro x ix xt
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    exact (w.comp (w.atPos hi) (w.edge (by omega) (by omega) (Nat.succ_pos 0))).mp
      (b.line (by omega) (by omega))
  · intro x ix xt
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    have c := b.first (by omega : p+i<p+v) (by omega)
    have a := b.line (by omega : p+i<p+v) (by omega)
    rw [Nearby,base] at c ⊢
    have e : L (p+v-1) (q+v-1) := by
      rw [show p+v-1=p+(v-1) by omega,show q+v-1=q+(v-1) by omega]
      exact w.atPos (by omega)
    exact w.path e (w.edge (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega) c
  intro x y r iy yx xt hr v c
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  have u := w.atPos (by omega : 0<k)
  have t := w.atPos (by omega : 0<j)
  have g := w.edge (by omega) (by omega : q+k≤Q.n) (by omega : 0<r)
  apply (w.comp g (w.edge (by omega) (by omega) (by omega))).mp
  exact b.high (by omega) (by omega) (by omega) hr ((w.lt g t).mpr v)
    (w.flip.path u t (by omega) (by omega) (by omega) c)

theorem bed (mp : P.Marked) (mq : Q.Marked) (hi : 0<i) (b : Bed P (p+i) (p+t)) :
    Bed Q (q+i) (q+t) := by
  have e := w.localBlock hi b.toLocalBlock
  exact ⟨e,w.wall hi b.wall,w.watch mp mq hi (by have := e.base;omega) e.le b.watch⟩

theorem house (mp : P.Marked) (mq : Q.Marked) (old : Tended P f) (c : ClearAt f p)
    (next : ∀ ⦃v⦄, 0<v → q+v≤Q.n → g (q+v)=q+(f (p+v)-p))
    (hu : 0<u) (n : q+u≤Q.n) : Housed Q g (q+u) := by
  have z := w.size
  obtain ⟨a,t,l,r,b,d⟩ := old.house (by omega : 0<p+u) (by omega)
  have h : p<a := Nat.lt_of_not_ge fun e => by
    have y := c b.pos e;rw [d (Nat.le_refl _) b.base] at y;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤a)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤t)
  have t := w.bed mp mq (by omega) b
  refine ⟨q+i,q+v,by omega,by omega,t,?_⟩
  intro x hx xt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  rw [next (by omega : 0<k) (Nat.le_trans xt t.le),
    d (by omega : p+i≤p+k) (by omega),Nat.add_sub_cancel_left]

end Parallel

end BM.Table
