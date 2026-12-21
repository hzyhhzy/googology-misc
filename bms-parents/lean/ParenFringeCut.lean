import ParenFringe
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


namespace Fringe
variable (w : Fringe P Q a b p q)
include w

theorem early : P.take a=Q.take a :=
  take_same _ (Nat.le_trans w.ap w.le) (Nat.le_trans w.aq w.ge) (fun _ h => w.past h)

theorem atRight (e : Port a b p q x y) (u : Nat) : x≤p+u ↔ y≤q+u := by
  have := w.ap;have := w.aq
  rcases e with h|h|⟨_,h⟩ <;> omega

theorem rightWall (ia : i≤a) : Wall P i (p+u) ↔ Wall Q i (q+u) := by
  have := w.ap;have := w.aq;have := w.size
  constructor
  · intro h
    refine ⟨by omega,by have := h.le;omega,?_⟩
    intro x hx n l
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    have e := w.edge (by omega) n (by omega : 0<1)
    exact (w.comp e (.fixed ia)).mp (h.edge (by omega : p+u<p+v)
      (by omega) ((w.atRight e u).mpr l))
  intro h
  refine ⟨by omega,by have := h.le;omega,?_⟩
  intro x hx n l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤x)
  have e := w.edge (by omega) (by omega : q+v≤Q.n) (by omega : 0<1)
  exact (w.comp e (.fixed ia)).mpr (h.edge (by omega : q+u<q+v)
    (by omega) ((w.atRight e u).mp l))

theorem rightCap (ia : i≤a) : Capped P i s (p+u) ↔ Capped Q i s (q+u) := by
  have := w.size
  constructor
  · intro h x r hx n hr e
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
    exact h (by omega : p+u<p+v) (by omega) hr
      ((w.eq (w.edge (by omega) n (by omega)) (.fixed ia)).mpr e)
  intro h x r hx n hr e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p≤x)
  exact h (by omega : q+u<q+v) (by omega) hr
    ((w.eq (w.edge (by omega) (by omega) (by omega)) (.fixed ia)).mp e)

theorem middle (ia : i≤a) (ad : a≤d) (dp : d≤p) (h : Wall P i d)
    (safe : b≤d ∨ a=q) : Wall Q i q := by
  have := w.aq
  refine ⟨by omega,w.ge,?_⟩
  intro x hx n l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q≤x)
  have t := w.edge (by omega) n (by omega : 0<1)
  apply (w.comp t (.fixed ia)).mp
  apply h.edge (by omega : d<p+v) (by have := w.size;omega)
  rcases t with g|g|⟨_,g⟩ <;> omega

theorem later (ia : i≤a) (d : Nat) (l : d≤p) (c : Capped P i s d) :
    Capped Q i s q :=
  (w.rightCap (u := 0) ia).mp (fun _ _ u => c (Nat.lt_of_le_of_lt l u))

end Fringe

end BM.Table
