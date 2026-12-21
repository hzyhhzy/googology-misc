import ParenSiblingChoice
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

/-- On a strict win of the last segment, append its raw tree.
The contraction was used only to make the comparison. -/
def decideAt (P : Table h) (m t u i d z s : Nat) (X : Table h) :=
  let S := P.capAt i m u
  if X ≺ₗ P.reduced m t d z s then
    (P.actualTree m t u d z s).stitch S (P.n-1)
  else S

variable [R : Rank h]
namespace Piece

theorem rawVs (w : Piece P m t u i j d y z s) (c : Candidate P X m t u)
    (lt : X ≺ₗ P.reduced m t d z s) :
    Mutual ((P.actualTree m t u d z s).stitch (X.repin P.n t u) (P.n-1))
      ((P.reduced m t d z s).repin P.n t u) (P.n-1) := by
  have a := w.selected.sibling c lt
  have r := w.trunk.detached.relax
  have tx : Mutual (P.actualTree m t u d z s) ((P.reduced m t d z s).repin P.n t u)
      (P.n-1) := ⟨w.tucked.outward,w.tucked.inward⟩
  have eq := c.actual.trans w.actualOld.symm
  have e := Nat.le_trans (Nat.sub_le _ 1) c.trunk.start
  rw [r.sameInsert eq e]
  exact ((tx.inserted c.trunk.mx e eq).earlier e).trans a.portable

theorem afterWin (w : Piece P m t u i j d y z s) (poll : Poll P m t u i X)
    (ui : u<i) (lt : X ≺ₗ P.reduced m t d z s) :
    Mutual ((P.actualTree m t u d z s).stitch (P.capAt i m u) (P.n-1))
      ((P.reduced m t d z s).repin P.n t u) (P.child u P.n-1) := by
  have a := poll.stable w.src ui
  have l := w.ground.lastBase
  have v := w.trunk.detached.relax
  have h : Detached (P.actualTree m t u d z s) (P.child u P.n-1) h (P.n-1) := by
    refine ⟨l,v.le,?_⟩
    intro x r hx hu hr hp
    by_cases rh : r≤h
    · exact .of_le (Nat.le_trans (v.safe hx hu hr hp).le w.ground.start) rh
    rw [Table.above _ (by omega : h<r)];exact .zero _ _ _
  have e := same_pre (poll.candidate.actual.trans w.actualOld.symm) l
  exact (a.append h w.trunk.mx (a.out.old.trans e)).trans ((w.rawVs poll.candidate lt).earlier l)

theorem decideRank (w : Piece P m t u i j d y z s) (poll : Poll P m t u i X)
    (ui : u<i) :
    Mutual (P.capAt j m u) (P.decideAt m t u i d z s X) (P.child u P.n-1) := by
  have a := (poll.step w).stable w.dst w.uj
  unfold decideAt;dsimp only
  unfold larger at a
  split
  · rename_i lt;rw [if_pos lt] at a;exact a.trans (w.afterWin poll ui lt).flip
  rename_i ge;rw [if_neg ge] at a;exact a.trans (poll.stable w.src ui).flip
end Piece

def chooseAt (P : Table h) (m t u j : Nat) :=
  let i := P.prevStation m u j
  let d := P.child i P.n
  let z := P.piece m u i j d
  P.decideAt m t u i d z.1 z.2 (P.elect m t u i)

theorem Track.chooseRank (w : Track P m t u) (pt : P.Station m u j)
    (gt : u<P.prevStation m u j) (uj : u<j) :
    Mutual (P.capAt j m u) (P.chooseAt m t u j) (P.child u P.n-1) := by
  have l := w.thin (w.previous pt uj)
  exact l.piece.decideRank (w.elect l.src) gt

end BM.Table
