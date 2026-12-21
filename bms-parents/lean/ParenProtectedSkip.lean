import ParenWatch
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


structure Watched (P : Table h) (f : Nat → Nat) : Prop where
  endAt : ∀ ⦃i⦄, 0<i → i≤P.n → Wall P i (f i)
  mono : ∀ ⦃i j⦄, 0<i → i≤j → j≤P.n → f i≤f j
  watch : ∀ ⦃i⦄, 0<i → i≤P.n → Watch P i (f i)

theorem Watched.soon (w : Watched P f) (hi : 0<i) (l : i<y)
    (hx : x≤P.n) (a : f i<x) (c : Chain P 1 x y) : f i<y :=
  Nat.lt_of_not_ge fun h => (w.endAt hi (by have := c.le;omega)).stop a hx l h c

theorem Watched.zone (w : Watched P f) (hi : 0<i)
    (fx : f i<x) (hx : x≤P.n) (hr : 1<r) (hit : P.p x r=i) :
    ∃ l, Forbidden P i (f i) l ∧ x≤l := by
  have ix : i≤P.n := Nat.le_trans (by rw [←hit];exact P.le x r) hx
  obtain ⟨l,h⟩ := (w.watch hi ix).zone (fun q => q fx hx hr hit)
  exact ⟨l,h,Nat.le_of_not_gt fun e => h.capped e hx hr hit⟩

theorem Watched.cap (w : Watched P f) (hi : 0<i) (t : i≤P.n)
    (m0 : 0<m) (bad : P.p i m<P.p i 1) (fp : f i≤p) : Capped P i m p := by
  intro y s h l hs hit
  have v := (w.watch hi t).stem (by omega : f i<y) l (by omega) hit
  exact Nat.ne_of_lt bad (v.2 m0 hs)

theorem control_take (P : Table h) (hi : i≤P.n) : (P.take i).top=P.control i := by
  rw [top,show (P.take i).n=i by rw [take_n,Nat.min_eq_left hi]]
  exact control_eq (P.take_p (Nat.le_refl _))

structure FreeSkip (P : Table h) (x b m u : Nat) (f : Nat → Nat) : Prop
    extends Skip P x b m u, Watched P f where
  free : f b<x

namespace FreeSkip
variable (w : FreeSkip P x b m u f)
include w

theorem ubx : u<b ∧ b<x ∧ x≤P.n := ⟨w.ub,w.bx,w.le⟩
theorem exposed (ha : 0<a) (ab : a≤b) : f a<x :=
  Nat.lt_of_le_of_lt (w.mono ha ab w.crown.le) w.free
theorem uc : f u<P.child u x := w.soon w.ux w.routeChild.gt w.le
  (w.exposed w.ux (Nat.le_of_lt w.ub)) w.routeChild.path
theorem anchor (_hi : u≤i) (c : Chain P (m-1) x i) (low : P.p i m<u) : i≤b := by
  have y := c.le
  by_cases e : i=x
  · subst i;rw [w.edge] at low;omega
  exact Nat.le_of_not_gt fun l => Nat.not_lt_of_ge (w.latest _ l (by omega) c) low

theorem gate (ui : u<i) (ix : i<x) (c : Chain P (m-1) x i) (low : P.p i m<u) :
    Capped P i m (f i) := by
  have h := w.row
  have z := w.xb.trans w.bu
  have v := z.squeeze c (Nat.le_of_lt ui)
  have y := w.mp.mono (Nat.le_trans (Nat.le_of_lt ix) w.le) v (by omega : 1≤m-1)
  exact w.cap (by omega) (Nat.le_trans (Nat.le_of_lt ix) w.le) (by omega)
    (Nat.lt_of_lt_of_le low (y.next (Nat.ne_of_gt ui)).le) (Nat.le_refl _)

theorem capped : Capped P b m (P.prevWall b x) := by
  have f0 := prevWall_ge (w.endAt (Nat.lt_trans w.ux w.ub) w.crown.le) w.free
  intro y r hy hn hr
  exact w.gate w.ub w.bx w.xb w.low (Nat.lt_of_le_of_lt f0 hy) hn hr

theorem roof (ui : u<i) (ix : i<x) (c : Chain P (m-1) x i) (low : P.p i m<u)
    (dy : P.child i x≤y) (yx : y<x) (_hr : 0<r) (e : P.p y r=i) : r≤m := by
  have h := w.row
  have z := (w.mp.mono w.le c (by omega : 1≤m-1)).branch ix
  have v := w.soon (by omega : 0<i) z.gt w.le (w.exposed (by omega) (w.anchor (Nat.le_of_lt ui) c low)) z.path
  exact Nat.le_of_not_gt fun l => w.gate ui ix c low (by omega : f i<y)
    (Nat.le_trans (Nat.le_of_lt yx) w.le) l e

end FreeSkip

end BM.Table
