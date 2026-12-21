import ParenGapState
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem FreeSkip.bn (z : FreeSkip P x b m u f) : 0<b := Nat.lt_trans z.ux z.ub

theorem FreeSkip.startAt (z : FreeSkip P x b m u f) : Start f b := by
  intro i hi ib
  exact Nat.le_sub_one_of_lt (z.soon hi (by omega : i<b) z.le
    (z.exposed hi (by omega)) z.firstPath)

theorem FreeSkip.rootUsed (z : FreeSkip P x b m u f) : ¬Auxiliary P b :=
  fun g => g.leaf z.bx z.le z.firstPath

theorem Skip.pastWall (w : Skip P x b m u) (ib : i<b) (bd : b≤d) (v : Wall P i d) :
    x≤d := Nat.le_of_not_gt fun g => v.stop g w.le ib bd w.firstPath

theorem Skip.ascend (w : Skip P x b m u) : Chain P 1 b u :=
  w.mp.mono w.crown.le w.bu (by have := w.row;omega)

theorem Skip.stops (w : Skip P x b m u) (e : t=P.land b m u)
    (n : P.inheritAt b m t≠P.take b) : ¬(P.p t m=P.p t 1 ∧ 0<P.p t m) := by
  have := w.ub
  unfold land at e
  split at e
  · rename_i h;exact False.elim (n (by rw [e];exact h))
  rw [e];exact (P.bend_spec m u).2

/-- The retained column either raises the errant row, or inherits
a suffix from the last column reached on the backward walk. -/
def RowChoice (P Q : Table h) (x b m u p q : Nat) :=
  (Q.p b m=u ∧ (∀ ⦃r⦄, m<r → Q.p b r=0) ∧
    ((p=x ∧ P.control x=m) ∨ (q=b ∧ p<x ∧ (¬Wall P b x ∨ m<P.control x)))) ∨
  (q=b ∧ p<x ∧ ∃ t, Landing P x b m u t ∧ ¬(P.p t m=P.p t 1 ∧ 0<P.p t m) ∧
    ∀ ⦃r⦄, m≤r → Q.p b r=P.p t r)

structure SkipPatch (P Q : Table h) (x b m u p q : Nat) (f : Nat → Nat) : Prop
    extends FreeSkip P x b m u f where
  hinge : Hinge P Q b m p q
  mq : Q.Marked
  cut : Wall P b p
  fp : f b≤p
  px : p≤x
  choice : RowChoice P Q x b m u p q

namespace SkipPatch
variable (w : SkipPatch P Q x b m u p q f)
include w

theorem fringe : Fringe P Q (b-1) b p q := by
  have e := w.hinge
  have eq := Nat.sub_add_cancel w.bn
  rw [←eq] at e
  have g := e.fringe w.mp w.mq
  rw [eq] at g;exact g

theorem one : P.p b 1=Q.p b 1 := w.hinge.same (Nat.le_refl _) w.row

theorem rise : P.p b m≤Q.p b m ∧ Q.p b m≤u := by
  rcases w.choice with ⟨e,_⟩|⟨_,_,t,d,_,e⟩
  · rw [e];exact ⟨Nat.le_of_lt w.low,Nat.le_refl _⟩
  rw [e (Nat.le_refl _)]
  exact ⟨(d.target.bridge (w.toFocus.prior w.bx) d.clear).le,
    Nat.le_trans (P.le _ _) d.route.path.le⟩

theorem rear (hr : m≤r) : Q.p b r≤u :=
  Nat.le_trans (w.mq.row_le (Nat.le_trans w.hinge.right w.hinge.ge) hr) w.rise.2

theorem cover (e : p=x) : Q.p b m=u ∧ Q.control b=m ∧ P.control x=m := by
  rcases w.choice with ⟨g,v,⟨_,s⟩|⟨_,l,_⟩⟩|⟨_,y,_⟩
  · exact ⟨g,Q.control_unique (.inr (by rw [g];exact Nat.ne_of_gt w.ux)) (fun _ hr => v hr),s⟩
  · omega
  omega

end SkipPatch

end BM.Table
