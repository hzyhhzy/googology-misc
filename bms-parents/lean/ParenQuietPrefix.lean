import ParenGateSeats
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- When the two tails use at most the first row of a root and
do not reach inside its interval, protection depends only on
the common prefix. -/
structure QuietPrefix (P Q : Table h) (i a : Nat) : Prop where
  left : Wall P i a
  right : Wall Q i a
  stop : Capped P i 1 a
  halt : Capped Q i 1 a
  eq : ∀ ⦃j⦄, j≤a → ∀ r, P.p j r=Q.p j r

namespace QuietPrefix
variable (w : QuietPrefix P Q i a)
include w

theorem flip : QuietPrefix Q P i a :=
  ⟨w.right,w.left,w.halt,w.stop,fun _ l r => (w.eq l r).symm⟩

theorem wall (h : Wall P i t) : Wall Q i (min t a) := by
  have := w.right.base;have := w.right.le;have := h.base
  refine ⟨by omega,by omega,?_⟩
  intro y e n l
  rcases Nat.lt_or_ge a y with k|k
  · exact w.right.edge k n (by omega)
  rw [←w.eq k] at l ⊢
  exact h.edge (by omega) (Nat.le_trans k w.left.le) (by omega)

theorem wallAt (ta : t≤a) (h : Wall P i t) : Wall Q i t := by
  have g := w.wall h;rw [Nat.min_eq_left ta] at g;exact g

theorem cap (hs : 0<s) (h : Capped P i s t) : Capped Q i s (min t a) := by
  intro y r e n hr eq
  rcases Nat.lt_or_ge a y with k|k
  · exact w.halt k n (by omega) eq
  rw [←w.eq k] at eq
  exact h (by omega : t<y) (Nat.le_trans k w.left.le) hr eq

theorem capAt (ta : t≤a) (hs : 0<s) (h : Capped P i s t) : Capped Q i s t := by
  have g := w.cap hs h;rw [Nat.min_eq_left ta] at g;exact g

theorem forbid (ta : t≤a) (z : Forbidden P i t l) : Forbidden Q i t (min l a) := by
  have := z.after
  have g := w.eq w.left.base
  refine ⟨w.wall z.right,by omega,w.cap (Nat.succ_pos 0) z.capped,?_⟩
  intro y r iy e hr lo h
  have f := w.eq (by omega : y≤a)
  rw [←f,←g] at lo ⊢
  rw [←f] at h
  obtain ⟨p,⟨u,d⟩|⟨u,d⟩⟩ := z.avoid iy (by omega) hr lo h
  · exact ⟨p,.inl ⟨u,d.same (fun _ _ => g _) (fun _ _ => f _)⟩⟩
  exact ⟨p,.inr ⟨by omega,(control_eq f).symm.trans d⟩⟩

theorem ends (z : Incident P i s u l) : l≤a := by
  obtain ⟨y,r,uy,yl,hr,h⟩ := z.hit
  have ya : y≤a := Nat.le_of_not_gt fun g =>
    w.stop g (Nat.le_trans yl z.right.le) (Nat.lt_trans z.high hr) h
  exact z.span.force w.left z.left.base (by omega)

theorem incident (z : Incident P i s u l) : Incident Q i s u l := by
  have la := w.ends z;have ua := Nat.le_trans (Nat.le_of_lt z.span.lt) la
  have right := w.wallAt la z.right
  have e := control_eq (w.eq la)
  refine ⟨⟨w.wallAt ua z.left,right,z.span.same right.le
    (fun _ h => (w.eq (by omega) _).symm),?_,w.capAt la (by have := z.high;omega) z.capped⟩,
    z.high,by rw [←e];exact z.low,by rw [←e,←w.eq la];exact z.back,by rw [←e];exact z.pos⟩
  obtain ⟨y,r,h,l,g,t⟩ := z.hit
  exact ⟨y,r,h,l,g,by rw [←w.eq (by omega : y≤a)];exact t⟩

end QuietPrefix

end BM.Table
