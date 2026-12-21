import ParenAttach
/-!
Place a marked prefix in front of a continuation. A stored
prefix can be used without increasing the rank. It supplies an
image for the smaller side in the generalized context theorem.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {p q : Nat} {f : Nat → Nat}

theorem Hinge.point (e : Hinge P Q a s a Q.n) (ha : 0 < a)
    (touch : ∀ r, r < s → Chain Q r Q.n a)
    (high : ∀ r, 0 < r → s ≤ r → Chain Q r Q.n (P.p a r)) :
    Image P Q a s (move a (Q.n-a)) := by
  have hq := e.right
  have hp : P.n = a := by have := e.size;omega
  have hit : move a (Q.n-a) a = Q.n := by rw [move_self];omega
  refine ⟨ha,e.le,by rw [hp,hit],fun _ _ h _ => move_mono h,fun _ hi => move_lt hi _,
    fun _ hr => by rw [hit];exact touch _ hr,?_⟩
  intro i r hi hr
  left
  rcases Nat.eq_or_lt_of_le (by omega : i ≤ a) with eq|lt
  · subst i
    rw [hit,move_lt (P.lt ha _)]
    rcases Nat.lt_or_ge r s with lo|up
    · rw [e.same (Nat.le_refl _) lo]
      exact (touch r lo).trans (.one _ _ _)
    exact high r hr up
  rw [move_lt lt,move_lt (Nat.lt_of_le_of_lt (P.le _ _) lt),e.past lt]
  exact .one _ _ _

variable [R : Rank h]

structure Stored (P : Table h) (p : Nat) (X : Table h) : Prop where
  pre : Pre (P.take p) X
  mark : X.Marked
  rank : X.insert P p ≼ʳ P

namespace Stored

theorem span (sp : Span P p l) (mp : P.Marked) (px : p ≤ x) (xl : x < l) :
    Stored P p (P.take x) :=
  ⟨take_pre_of_le P px,mp.take _,(sp.insert mp px xl).1⟩

theorem image (w : Stored P p X) (e : Hinge Q P a s q p)
    (mp : P.Marked) (mq : Q.Marked)
    (im : Image (Q.take q) X a s f) : Q ≼ʳ P := by
  have d := insert_slot w.pre e.ge
  have mm := insert_marked w.pre e.ge w.mark mp
  exact ((e.joined d).image mq mm (by rw [(X.insert_pre P p).take_eq];exact im :
    Image (Q.take q) ((X.insert P p).take X.n) a s f)).trans w.rank

theorem point (w : Stored P p X) (e : Hinge Q P a s a p)
    (mp : P.Marked) (mq : Q.Marked) (ha : 0 < a)
    (touch : ∀ r, r < s → Chain X r X.n a)
    (high : ∀ r, 0 < r → s ≤ r → Chain X r X.n (Q.p a r)) : Q ≼ʳ P := by
  apply w.image e mp mq (f := move a (X.n-a))
  have slot := (e.joined (insert_slot w.pre e.ge)).keep 0
  rw [Nat.add_zero,Nat.add_zero,(X.insert_pre P p).take_eq] at slot
  exact slot.point ha touch (fun r hr hs => by rw [Q.take_p (Nat.le_refl _)];exact high r hr hs)

theorem single (w : Stored P p X) (e : Hinge Q P a 1 a p) (mp : P.Marked) (mq : Q.Marked)
    (ha : 0 < a) (hit : Q.p a 1 = X.p X.n 1) (clear : ∀ r, 1 < r → Q.p a r = 0) :
    Q ≼ʳ P := by
  have ad := Nat.le_trans e.right (Nat.le_trans (show p ≤ (P.take p).n by
    rw [take_n];have := e.ge;omega) w.pre.le)
  apply w.point e mp mq ha
  · intro r hr;rw [show r=0 by omega];exact .base _ ad
  intro r hr _
  rcases Nat.eq_or_lt_of_le hr with eq|gt
  · change 1=r at eq;rw [←eq,hit];exact .one _ _ _
  rw [clear r gt];exact .zero _ _ _

end Stored

end BM.Table
