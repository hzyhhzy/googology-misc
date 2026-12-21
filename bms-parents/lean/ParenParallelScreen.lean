import ParenParallelOrder
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem topEq (nt : q<Q.n) : P.top=Q.top := by
  have v := w.ctrl (by omega : 0<Q.n-q) (by omega)
  rw [show p+(Q.n-q)=P.n by have := w.size;omega,Nat.add_sub_of_le (Nat.le_of_lt nt)] at v
  exact v

theorem erase (_nt : q<Q.n) (hm : 0<m) : Parallel (P.erase m) (Q.erase m) p q L := by
  have := w.size
  refine ⟨w.toCoordinate,w.le,w.ge,this,?_⟩
  intro u r hu hv hr
  rw [erase_n] at hv
  by_cases ch : q+u=Q.n ∧ m≤r
  · rw [show p+u=P.n by omega,ch.1,P.erase_above hm ch.2,Q.erase_above hm ch.2]
    exact w.zero
  rw [P.erase_below (by omega : p+u≤P.n) (by omega),Q.erase_below hv (by omega)]
  exact w.edge hu hv hr

theorem live (nt : q<Q.n) (l : P.Live) : Q.Live := by
  unfold Live;rw [←w.topEq nt];exact l

theorem roots (nt : q<Q.n) (l : P.Live) : L P.root Q.root := by
  rw [l.root_eq,(w.live nt l).root_eq,←w.topEq nt];exact w.last nt l

theorem innerLower (nt : q<Q.n) (l : P.Live) (h : p<P.root) :
    Parallel P.lower Q.lower p q L := by
  have z := w.size
  have t := w.live nt l
  refine ⟨w.toCoordinate,by rw [l.lower_n];exact w.le,by rw [t.lower_n];exact w.ge,
    by rw [l.lower_n,t.lower_n];exact z,?_⟩
  intro u r hu hv hr
  rw [t.lower_n] at hv
  rcases Nat.eq_or_lt_of_le hv with e|e
  · rw [e,show p+u=P.n by omega]
    have := w.topEq nt
    rcases Nat.lt_or_ge r P.top with lo|hi
    · rw [l.lower_parent lo,t.lower_parent (by omega : r<Q.top)]
      exact w.last nt hr
    rw [l.lower_inherit hi,t.lower_inherit (by omega : Q.top≤r)]
    exact w.edgeAt (w.roots nt l) h (Nat.le_of_lt t.lt) hr
  rw [lower_old e,lower_old (by omega : p+u<P.n)]
  exact w.edge hu (Nat.le_of_lt e) hr

theorem boundary (hi : 0<i) (nt : q<Q.n) (b : Boundary P (p+i)) : Boundary Q (q+i) := by
  rcases b with ⟨l,h,o⟩|⟨r,hr,hp,h,o⟩
  · exact .inl ⟨w.live nt l,(w.comp (w.atPos hi) (w.roots nt l)).mp h,
      (w.innerLower nt l (by omega)).ordered hi o⟩
  have a := w.last nt hr
  exact .inr ⟨r,hr,(w.pos a).mp hp,(w.lt a (w.atPos hi)).mp h,(w.erase nt hr).ordered hi o⟩

theorem drop (nt : q<Q.n) : Parallel P.drop Q.drop p q L := by
  have := w.size
  refine ⟨w.toCoordinate,by rw [drop_n];omega,by rw [drop_n];omega,by rw [drop_n,drop_n];omega,?_⟩
  intro u r hu hv hr
  rw [drop_n] at hv
  rw [drop_p (by omega : p+u<P.n),drop_p (by omega : q+u<Q.n)]
  exact w.edge hu (by omega) hr

theorem screen (hi : 0<i) (hv : q+v≤Q.n) (b : Screen P (p+i) (p+v)) :
    Screen Q (q+i) (q+v) := by
  intro h
  have z := w.keep v
  have nt : q<(Q.take (q+v)).n := by rw [take_n];omega
  obtain ⟨pre,tip⟩ := b (by omega)
  exact ⟨(z.drop nt).ordered hi pre,z.boundary hi nt tip⟩
end Parallel

end BM.Table
