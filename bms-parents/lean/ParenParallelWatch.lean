import ParenTailEnding
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {L M : Nat → Nat → Prop}

namespace Parallel
variable (w : Parallel P Q p q L)
include w

theorem wall (hi : 0<i) (c : Wall P (p+i) (p+v)) : Wall Q (q+i) (q+v) := by
  have := c.base
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤v)
  rw [←Nat.add_assoc] at c ⊢
  exact (w.inner hi (by have := c.le;have := w.size;omega)).wall c

theorem cap (hi : 0<i) (c : Capped P (p+i) s (p+v)) : Capped Q (q+i) s (q+v) := by
  intro y r hy n hr hit
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤y)
  exact c (by omega : p+v<p+u) (by have := w.size;omega) hr
    ((w.eq (w.edge (by omega) n (by omega)) (w.atPos hi)).mpr hit)

theorem forbidden (hi : 0<i) (z : Forbidden P (p+i) (p+t) (p+v)) :
    Forbidden Q (q+i) (q+t) (q+v) := by
  have d := w.wall hi z.right
  have n := d.le
  have := w.size
  refine ⟨d,by have := z.after;omega,w.cap hi z.capped,?_⟩
  intro x r ix xv hr lo lt
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have a := w.edge (by omega) (by omega : q+u≤Q.n) hr
  have b := w.edge hi (by omega) (Nat.succ_pos 0)
  obtain ⟨e,l⟩ := z.avoid (by omega) (by omega) hr ((w.comp b a).mpr lo)
    ((w.lt a (w.atPos hi)).mpr lt)
  refine ⟨(w.eq a b).mp e,?_⟩
  rcases l with ⟨eq,lead⟩|⟨eq,top⟩
  · exact .inl ⟨by omega,w.lead hi (by omega) (by omega) lead⟩
  exact .inr ⟨by omega,by rw [←w.ctrl (by omega) (by omega : q+u≤Q.n)];exact top⟩

theorem watch (mp : P.Marked) (mq : Q.Marked) (hi : 0<i) (it : i≤t)
    (n : q+t≤Q.n) (z : Watch P (p+i) (p+t)) :
    Watch Q (q+i) (q+t) := by
  have len := w.size
  have b := w.edge hi (by omega) (Nat.succ_pos 0)
  constructor
  · intro x r ix hx hr hit
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    have g := (w.eq (w.edge (by omega) hx (by omega)) (w.atPos hi)).mpr hit
    obtain ⟨hp,l⟩ := z.stem (by omega) (by omega) hr g
    exact ⟨(w.pos b).mp hp,fun _ h e => (w.eq (w.edge hi (by omega) h) b).mp (l h e)⟩
  · intro no
    obtain ⟨l,y⟩ := z.zone (fun a => no (w.cap hi a))
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by have := y.after;omega : p≤l)
    exact ⟨q+v,w.forbidden hi y⟩
  intro s x l hs ht h
  exact (w.inner hi (by omega)).ending mp mq z (by omega) (by omega) hs h

end Parallel

end BM.Table
