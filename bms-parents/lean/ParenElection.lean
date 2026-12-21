import ParenBallotPiece
/-!
Compute the maximum in virtual coordinates. The inductive
certificate records which whole segments participated, so it
can later be traversed in either rank argument.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def larger (A B : Table h) := if A ≺ₗ B then B else A

theorem larger_left (A B : Table h) : ¬larger A B ≺ₗ A := by
  unfold larger;split
  · exact Lex.asymm (by assumption)
  exact Lex.irrefl _

theorem larger_right (A B : Table h) : ¬larger A B ≺ₗ B := by
  unfold larger;split
  · exact Lex.irrefl _
  assumption

theorem lex_ge_trans (e : ¬A ≺ₗ B) (f : ¬B ≺ₗ X) : ¬A ≺ₗ X := by
  rcases (lex_total A B).resolve_left e with rfl|l
  · exact f
  exact fun g => f (l.trans g)

def vote (P : Table h) (m t u i j d : Nat) :=
  let q := P.piece m u i j d
  P.reduced m t d q.1 q.2

def elect (P : Table h) (m t u j : Nat) : Table h :=
  if _h : u<j then
    let i := P.prevStation m u j
    larger (P.elect m t u i) (P.vote m t u i j (P.child i P.n))
  else P.single m t
termination_by j
decreasing_by
  have l : P.prevStation m u j ≤ j-1 := lastHit.le _ _
  omega

structure Track (P : Table h) (m t u : Nat) : Prop extends Route P m t u where
  thin : ∀ ⦃i j d⦄, Crossing P m t u i j d → Leg P m t u i j d

variable [R : Rank h]

inductive Poll (P : Table h) (m t u : Nat) : Nat → Table h → Prop
| unit : Route P m t u → Poll P m t u u (P.single m t)
| step {i j d y z s : Nat} {A : Table h} : Poll P m t u i A → Piece P m t u i j d y z s →
    Poll P m t u j (larger A (P.reduced m t d z s))

theorem Track.elect (w : Track P m t u) (c : P.Station m u j) :
    Poll P m t u j (P.elect m t u j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [Table.elect]
    split
    · rename_i gt
      have l := w.thin (w.previous c gt)
      exact .step (ih _ l.lt l.src) l.piece
    rename_i ng
    have e : j=u := by have := c.1;omega
    subst j;exact .unit w.toRoute

namespace Poll
theorem candidate (w : Poll P m t u j A) : Candidate P A m t u := by
  induction w with
  | unit r => exact r.unit
  | step _ p ih =>
    unfold larger;split
    · exact p.selected
    exact ih

theorem win (w : Poll P m t u j A) : ¬A ≺ₗ P.single m t := by
  induction w with
  | unit => exact Lex.irrefl _
  | step _ _ ih => exact lex_ge_trans (larger_left _ _) ih
end Poll

omit R in
theorem Ballot.strict (w : Ballot P X m t u) (q : Ballot P Y m t u) (lt : X ≺ₗ Y) :
    X.repin P.n t u ≺ₗ Y.repin P.n t u := by
  rcases lt with ⟨l,e⟩|⟨_,_,d⟩
  · exact .inl ⟨l,e.repin w.pos w.length⟩
  exact (w.band.repin_diff q.band w.tu w.length d).lex

omit R in
theorem Ballot.equal_head (w : Ballot P X m t u) (big : ¬X ≺ₗ P.single m t)
    (hr : 0<r) (rh : r≤m) : X.p P.n r=t := by
  have s := w.small
  have n := w.length
  have ne : P.drop.n+1=P.n := by rw [drop_n];omega
  have unit : ∀ y, 0<y → y≤m → (P.single m t).p P.n y=t := by
    intro y hy yl
    have q := s.hit hy yl;rw [ne] at q;exact q
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have l := w.band.mp.row_le w.band.start hr
    rw [w.head] at l
    apply Nat.le_antisymm l
    apply Nat.le_of_not_gt;intro f
    apply big
    refine (show Diff X (P.single m t) P.n r from
      ⟨by omega,w.band.start,w.unit.band.start,?_,?_,by rw [unit r hr rh];exact f⟩).lex
    · intro i hi y;rw [w.old hi,w.unit.old hi]
    intro y hy
    by_cases z : y=0
    · rw [z,base,base]
    rw [unit _ (by omega) (by omega),ih _ hy (by omega) (by omega)]

theorem Poll.head (w : Poll P m t u j A) (hr : 0<r) (rh : r≤m) :
    (A.repin P.n t u).p P.n r=u := by
  have c := w.candidate
  rw [A.repin_new c.pos c.length (Nat.le_refl _) hr,c.equal_head w.win hr rh,
    redirect,if_pos rfl]

end BM.Table
