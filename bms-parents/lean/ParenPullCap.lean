import ParenRetarget
/-!
Before expanding at the original cut, lower just the controller.
The lower rows of the last column keep the new addresses.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

theorem Live.crown (l : P.Live) (mp : P.Marked) :
    Crown P P.n P.top P.root :=
  ⟨mp,l.pos,l.lt,Nat.le_refl _,l,P.top_le,.step (l.root_chain mp (Nat.sub_le _ _))⟩

theorem Live.cap_self (l : P.Live) (mp : P.Marked) :
    P.capAt P.n P.top P.root=P := by
  have c := l.crown mp
  refine Table.ext c.n ?_
  intro i _ hi r _ _
  rw [c.n] at hi
  rcases Nat.eq_or_lt_of_le hi with e|lt
  · subst i
    rcases Nat.lt_trichotomy r P.top with lt|eq|gt
    · exact c.beforeRow lt
    · rw [eq,c.hit,l.root_eq]
    rw [c.above gt,top_zero gt]
  exact c.prior lt _

theorem Live.toCap [R : Rank h] (l : P.Live) (mp : P.Marked)
    (a : Chain P P.top P.root t) (ht : 0<t) : Fall P (P.capAt P.n P.top t) := by
  have f := (l.crown mp).cap_fall a ht
  rwa [l.cap_self mp] at f

theorem Target.top (w : Target P n t m u) (l : P.Live) :
    (P.repin n t u).top=P.top := by
  refine control_unique _ (.inr ?_) ?_
  · rw [repin_n,P.repin_new w.pos w.lt w.start l,←l.root_eq,redirect]
    have := w.tu;have := w.pos;have := l.pos;split <;> omega
  intro r hr
  rw [repin_n,P.repin_new w.pos w.lt w.start (by omega),top_zero hr,
    redirect,if_neg (Nat.ne_of_lt w.pos)]

theorem Target.live (w : Target P n t m u) (l : P.Live) : (P.repin n t u).Live := by
  unfold Live;rw [w.top l];exact l

theorem Target.cut (w : Target P n t m u) (l : P.Live) :
    (P.repin n t u).root=redirect t u P.root := by
  rw [(w.live l).root_eq,w.top l,repin_n,P.repin_new w.pos w.lt w.start l,l.root_eq]

theorem Target.unpin [R : Rank h] (w : Target P n t m u) (l : P.Live) :
    Fall (P.repin n t u) ((P.repin n t u).capAt P.n P.top P.root) := by
  have c : Chain (P.repin n t u) (P.repin n t u).top (P.repin n t u).root P.root := by
    rw [w.top l,w.cut l,redirect]
    split
    · rename_i eq
      rw [eq]
      have le := w.toBand.root l (by rw [eq];exact w.before)
      exact w.back (le.limit l.pos eq)
    exact .refl _
  have f := (w.live l).toCap w.mark c l.pos
  rwa [repin_n,w.top l] at f

theorem Target.unpinned (w : Target P n t m u) (l : P.Live) :
    Crown (P.repin n t u) P.n P.top P.root := by
  refine ⟨w.mark,l.pos,l.lt,Nat.le_refl _,l,P.top_le,?_⟩
  exact w.chain (Nat.le_refl _) (l.crown w.mp).path

structure TurnBack (P Q : Table h) (n t m u : Nat) : Prop extends Target P n t m u where
  ready : P.Live
  old : ∀ ⦃i⦄, i<P.n → ∀ r, Q.p i r=(P.repin n t u).p i r
  low : ∀ ⦃r⦄, r<P.top → Q.p P.n r=(P.repin n t u).p P.n r
  ht : Q.top=P.top
  rootEq : Q.root=P.root
  len : Q.n=P.n

theorem Target.turnBack (w : Target P n t m u) (l : P.Live) :
    TurnBack P ((P.repin n t u).capAt P.n P.top P.root) n t m u := by
  have c := w.unpinned l
  exact ⟨w,l,fun _ => c.prior,fun _ => c.beforeRow,c.top,c.root,c.n⟩

end BM.Table
