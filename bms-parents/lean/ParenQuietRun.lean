import ParenProtectedSkip
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Forbidden.protect (w : Forbidden P i a l) (u : a<y)
    (iy : i<y) (yx : y≤x) (xl : x≤l) (hr : 0<r)
    (endAt : i≤P.p x (P.control x))
    (lo : P.p i 1≤P.p y r) : i≤P.p y r := by
  apply Nat.le_of_not_gt; intro bad
  obtain ⟨_,h⟩ := w.avoid iy (by omega) hr lo bad
  rcases h with ⟨g,_⟩|⟨g,b⟩
  · omega
  have e : y=x := by omega
  rw [←b,e] at bad;omega

namespace FreeSkip
variable (w : FreeSkip P x b m u f)
include w

theorem zoneAt : ∃ l, Forbidden P u (f u) l ∧ x≤l :=
  w.zone w.ux (w.exposed w.ux (Nat.le_of_lt w.ub)) w.le w.row w.edge

theorem quietPath (ht : (P.take x).top=m) (walk : RunBack P m a t)
    (ap : 0<a) (au : a≤u) (chain : Chain P 1 x a)
    (active : ∃ l, Forbidden P a (f a) l ∧ x≤l) :
    ∀ ⦃y r⦄, P.child u x≤y → y≤x → 0<r → t≤P.p y r → a≤P.p y r := by
  rw [control_take P w.le] at ht
  have ux := w.lastCrown.lt
  have xn := w.le
  have fx := w.uc
  have hu := w.routeChild.gt
  have lt := w.bx
  induction walk with
  | same => exact fun _ _ _ _ _ l => l
  | @prev i j e l v ih =>
    have z := P.lt ap m
    have ix := chain.le
    have high := w.row
    have d := w.mono ap au (by omega)
    have z0 := w.soon l z w.le (w.exposed l (by have := w.ub;omega)) chain
    obtain ⟨p,k,g⟩ := w.zone l z0 (by omega : i≤P.n) high (rfl : P.p i m=P.p i m)
    have h : x≤p := Nat.le_of_not_gt fun b => k.right.stop b xn z g chain
    have c : Chain P 1 x (P.p i m) := chain.trans (by rw [e];exact .one _ _ _)
    obtain ⟨_,guard,reach⟩ := active
    intro y r cy yx hr ty
    have old := ih l (by omega) c ⟨_,k,h⟩ cy yx hr ty
    rw [e] at old
    exact guard.protect (by omega) (by omega) yx reach hr (by rw [ht,w.edge];exact au) old

theorem avoids (ht : (P.take x).top=m) (walk : RunBack P m u t) : Avoids P x t u :=
  w.quietPath ht walk w.ux (Nat.le_refl _) w.routeChild.ancestor w.zoneAt

theorem lands (ht : (P.take x).top=m) (b0 : b<P.p x 1) (walk : RunBack P m u t) :
    Landing P x b m u t := by
  refine ⟨w.toSkip,ht,b0,walk,?_⟩
  exact Nat.lt_of_not_ge fun l => Nat.not_le_of_lt w.low
    (w.avoids ht walk w.childBefore (Nat.le_of_lt w.bx) (by have := w.row;omega) l)

end FreeSkip

end BM.Table
