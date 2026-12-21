import ParenGroveState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure Transplant [Rank h] (P Q Y U A V : Table h) (x b m u t k y v s : Nat) : Prop where
  rc : ReturnCase P x b m u t
  weak : Y=P.inheritAt x m b
  part : Piece Y m t u b Y.n (k+1) y (k+v) s
  cut : Severed Y A b (k+v) s
  raw : V=Y.actualTree m t u (k+1) (k+v) s
  place : Slot V U u m (Y.n-1) b
  pre : Pre U Q

variable [R : Rank h]
namespace Transplant
variable (w : Transplant P Q Y U A V x b m u t k y v s)
include w

theorem ny : Y.n=x := by rw [w.weak,w.rc.lowerCrown.size]

theorem kn : b≤k ∧ 0<v ∧ k+v≤Y.n := by
  have := w.part.arm.gt;have := w.part.dz;have := w.part.zn;omega

theorem old (j0 : i<Y.n) (r : Nat) : Y.p i r=P.p i r := by
  rw [w.weak,w.rc.lowerCrown.old (by have := w.ny;omega : i<x)]

theorem target : Chain P 1 x (k+1) ∧ k+1<x := by
  have a := w.part.arm.path
  have e := w.part.arm.edge
  rw [w.ny,w.weak,w.rc.lowPath w.rc.row] at a
  have n := a.le
  have h := w.rc.deeper
  by_cases eq : k+1=x
  · rw [eq,w.weak,w.rc.lowerCrown.under w.rc.row] at e;omega
  exact ⟨a,by omega⟩

theorem trunk : Trunk V Y.n u m := by rw [w.raw];exact w.part.trunk

theorem width : k+(U.n-b)≤x := by
  have l : V.n≤Y.n+(Y.n-(k+1)) := by rw [w.raw];exact w.part.width
  have := w.place.size;have := w.place.right;have := w.kn;have := w.ny;omega

theorem choices : (s=m ∧ U.n=b+v) ∨ (s<m ∧ U.n=b+v+1) := by
  have l := w.place.size
  have h := w.kn
  rw [w.raw] at l
  rcases Nat.eq_or_lt_of_le w.part.sm with e|e
  · rw [w.part.sameTree e,w.part.actual.n] at l;exact .inl ⟨e,by omega⟩
  rw [w.part.budTree e,bud_n,w.part.actual.n] at l
  exact .inr ⟨e,by omega⟩

theorem span : b+v≤U.n := by rcases w.choices with e|e <;> omega

theorem count : (Q.take (b+v)).n=b+v := Nat.min_eq_left (Nat.le_trans w.span w.pre.le)

theorem full (hi : 0<i) (n : b+i≤U.n) (hr : 0<r) :
    Link u m (Y.n-1) b r (V.p (Y.n-1+i) r) (Q.p (b+i) r) := by
  rw [←w.pre.eq n]
  exact w.place.tail hi n r hr

theorem retained (_i0 : 0<i) (iv : i≤v) (r : Nat) :
    V.p (Y.n-1+i) r=(Y.chosen m t u (k+1) (k+v) s).p (k+i+(Y.n-(k+1))) r := by
  have := w.kn
  rw [w.raw,show Y.n-1+i=k+i+(Y.n-(k+1)) by omega]
  exact (w.part.chosenPre.eq (by rw [w.part.actual.n];omega) _).symm

end Transplant

end BM.Table
