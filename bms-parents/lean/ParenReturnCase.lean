import ParenHighChild
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


def Avoids (X : Table h) (x t u : Nat) :=
  ∀ ⦃y s⦄, X.child u x≤y → y≤x → 0<s → t≤X.p y s → u≤X.p y s

/-- Only the original table occurs in the side conditions, apart
from the standardness test of the weak prefix. -/
structure ReturnCase (X : Table h) (x i m u t : Nat) : Prop extends Landing X x i m u t where
  same : X.inheritAt i m t=X.take i
  standard : (X.inheritAt x m i).Standard
  quiet : Avoids X x t u
  after : Detached X i m x
  ceiling : ∀ ⦃a y r⦄, u<a → a<x → Chain X (m-1) x a → X.p a m<u →
    X.child a x≤y → y<x → 0<r → X.p y r=a → r≤m
  highUse : X.p (X.child u x) (m+1)=u → t<u ∧ (UsesAfter X u i x ∨ ¬Capped X u m x)

namespace ReturnCase
variable (w : ReturnCase X x i m u t)
include w

theorem route0 : Route (X.inheritAt x m i) m t u := by
  have v := w.lowerCrown
  have ux := w.lastCrown.lt
  have tu := w.route.path.le
  have hl := w.row
  have c := w.target.eq.mp w.same
  refine ⟨w.standard.good,w.row,w.hh,w.positive,?_,by rw [v.size];omega,?_,?_,?_⟩
  · exact w.route.path.same fun _ _ hy => v.old (by omega) _
  · rw [v.size];exact (w.lowPath (by omega)).mpr w.lastCrown.path
  · intro r hr
    rw [v.size,v.high (by omega : m≤r),v.old (by omega : t<x),c _ hr]
  intro y s dy yn hs l
  rw [w.weakChild] at dy
  rw [v.size] at yn
  rcases Nat.eq_or_lt_of_le yn with a|a
  · subst y
    rcases Nat.lt_or_ge s m with b|b
    · rw [v.under b] at l ⊢;exact w.quiet dy yn hs l
    rw [v.high b,c _ (by omega)] at l
    have := X.lt w.positive s;omega
  rw [v.old a] at l ⊢;exact w.quiet dy yn hs l

theorem context : Context (X.inheritAt x m i) X m t u i := by
  refine ⟨w.route0,w.station,w.ub,by rw [w.lowerCrown.size];exact w.bx,?_,w.mp,?_⟩
  · rw [w.weakFront w.topX];exact X.take_pre _
  rw [w.lowerCrown.size];exact w.after

theorem leg (q : Crossing (X.inheritAt x m i) m t u a j d) (ua : u<a) :
    Leg (X.inheritAt x m i) m t u a j d := by
  have v := w.lowerCrown
  have jj := q.jn;rw [v.size] at jj
  have ax := Nat.lt_of_lt_of_le q.lt jj
  have k := q.src.2.1;rw [v.size,w.lowPath (by have := w.row;omega)] at k
  have l := q.src.2.2;rw [v.old ax] at l
  have e := q.arm.child_eq
  rw [v.size,w.firstChild (w.mp.mono w.le k (by have := w.row;omega)) ax] at e
  refine ⟨q,?_⟩
  intro y r dy yj hr hit
  rw [v.old (by omega : y<x)] at hit
  exact w.ceiling ua ax k l (by omega) (by omega) hr hit

theorem track (no : X.p (X.child u x) (m+1)≠u) :
    Track (X.inheritAt x m i) m t u := by
  refine ⟨w.route0,?_⟩
  intro a j d q
  rcases Nat.eq_or_lt_of_le q.ui with l|l
  · subst a
    exact q.firstRoof (by rw [w.weakChild,w.lowerCrown.old
      (Nat.lt_of_le_of_lt w.childBefore w.bx)];exact no)
  exact w.leg q l

end ReturnCase

end BM.Table
