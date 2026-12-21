import ParenSeeded
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fence
variable (w : Fence P Q a t l)
include w

theorem fromAbove (b : a<x) (n : x≤P.n) (hr : 0<r)
    (hit : Q.p (x+1) r=a+1) : P.p x r=a := by
  rw [w.shift b n r hr] at hit
  have h := w.lim_hi (i:=x) (r:=r)
  unfold move at hit
  split at hit <;> omega

theorem throughTip (b : a<x) (n : x≤l) (h : t<r) (hit : P.p x r=a) :
    Q.p (x+1) r=a+1 := by
  rcases Nat.eq_or_lt_of_le n with e|e
  · subst x;rw [w.last (by omega : 0<r),if_neg (by
      intro y;have := y.2.2;omega : ¬(r=(P.take l).top ∧ (P.take l).Except a t)),hit,move_self]
  rw [w.inner b e (by omega : 0<r),hit,move_self]

theorem down : Q.incoming a=t := by
  have p := w.pos
  have t0 := w.row
  have c := incoming_hi p t0 (w.low t0 (Nat.le_refl _))
  refine Nat.le_antisymm (Nat.le_of_not_gt ?_) c
  intro bad
  obtain ⟨x,hx,n,hit⟩ := incoming_of_edge p (by omega : 0<Q.incoming a)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤x)
  rw [Nat.add_comm 1 i] at n hit
  rw [w.len] at n
  rcases Nat.eq_or_lt_of_le (by omega : a≤i) with e|e
  · subst i;rw [w.high bad] at hit;have := P.lt p (Q.incoming a);omega
  have n' : i≤P.n := by omega
  have g : P.p i (Q.incoming a)=a := by
    rw [w.shift e n' _ (by omega)] at hit
    have := w.lim_lo (i:=i) (r:=Q.incoming a)
    unfold move at hit
    split at hit <;> omega
  have il : i≤l := Nat.le_of_not_gt fun y => w.late y bad g
  have := w.throughTip e il bad g
  omega

theorem freshUpper (max : P.incoming a=t+1) : Capped Q (a+1) (t+1) (a+1) := by
  intro j r h n b hit
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
  rw [Nat.add_comm] at hz
  subst j;rw [w.len] at n
  have e := w.fromAbove (by omega : a<z) (by omega) (by omega) hit
  have := incoming_hi w.pos (by omega) e
  omega

theorem beyond : Capped Q (a+1) 1 (l+1) := by
  intro j r jl n hr hit
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (by omega : 1≤j)
  rw [Nat.add_comm] at hz
  subst j;rw [w.len] at n
  rw [w.outer (by omega : l<z) (by omega) (by omega)] at hit
  unfold move at hit;split at hit <;> omega

end Fence

end BM.Table
