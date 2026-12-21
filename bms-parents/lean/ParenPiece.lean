import ParenPrune
/-!
The part that can be moved to the common background.
A cut before the pruned end is encoded by a smaller row s.
The parameter y is kept only in the proofs.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def piece (P : Table h) (m u i j d : Nat) :=
  let e := P.escapeCol u i d j
  let y := P.prune m u i j d
  if 0<e ∧ e<y then (e,P.escapeRow u i e) else (y,m)

def SpanChoice (P : Table h) (m t u i j d y z s : Nat) :=
  (z=y ∧ s=m ∧ ClosedTo P u i d y) ∨
    (z<y ∧ Escape P m t u i j d z s ∧ P.escapeCol u i d j≠0)

variable [R : Rank h]
structure Piece (P : Table h) (m t u i j d y z s : Nat) : Prop
    extends Pruned P m t u i j d y where
  choice : SpanChoice P m t u i j d y z s

theorem Leg.piece (w : Leg P m t u i j d) :
    Piece P m t u i j d (P.prune m u i j d)
      (P.piece m u i j d).1 (P.piece m u i j d).2 := by
  have v := w.pruned
  refine ⟨v,?_⟩
  unfold Table.piece
  dsimp
  split
  · rename_i g
    exact .inr ⟨g.2,w.escape (Nat.ne_of_gt g.1),Nat.ne_of_gt g.1⟩
  rename_i c
  refine .inl ⟨rfl,rfl,?_⟩
  intro x r dx xy hr ge
  by_cases e : P.escapeCol u i d j=0
  · exact w.noEscape e dx (Nat.lt_of_lt_of_le xy v.yj) hr ge
  have a := w.escape e
  exact a.earlier dx (by omega) hr ge

namespace Piece
theorem closed (w : Piece P m t u i j d y z s) : ClosedTo P u i d z := by
  rcases w.choice with ⟨rfl,_,c⟩|⟨_,a,_⟩
  · exact c
  exact a.earlier
theorem dz (w : Piece P m t u i j d y z s) : d≤z := by
  rcases w.choice with ⟨rfl,_⟩|⟨_,a,_⟩
  · exact w.dy
  exact a.de
theorem zy (w : Piece P m t u i j d y z s) : z≤y := by
  rcases w.choice with ⟨f,_⟩|⟨f,_⟩ <;> omega
theorem zj (w : Piece P m t u i j d y z s) : z≤j := Nat.le_trans w.zy w.yj
theorem zn (w : Piece P m t u i j d y z s) : z≤P.n := Nat.le_trans w.zj w.jn

theorem tall (w : Piece P m t u i j d y z s) : 1<s := by
  rcases w.choice with ⟨_,rfl,_⟩|⟨_,a,_⟩
  · exact w.high
  exact a.tall
theorem sm (w : Piece P m t u i j d y z s) : s≤m := by
  rcases w.choice with ⟨_,e,_⟩|⟨_,a,_⟩
  · omega
  exact Nat.le_of_lt a.low
theorem sh (w : Piece P m t u i j d y z s) : s≤h := Nat.le_trans w.sm w.height

theorem nearZ (w : Piece P m t u i j d y z s) : Chain P s (P.p z (s-1)) i := by
  rcases w.choice with ⟨rfl,rfl,_⟩|⟨_,a,_⟩
  · exact w.nearEnd
  exact a.through.1

theorem lowerZ (w : Piece P m t u i j d y z s) (lr : r<s) : i≤P.p z r :=
  Nat.le_trans w.nearZ.le (w.mp.row_le w.zn (by omega))

theorem clean (w : Piece P m t u i j d y z s) (dx : d≤x) (xz : x≤z) (hr : 0<r)
    (lo : x=z → r<s) : Clean t i d (P.p x r) := by
  have xn := Nat.le_trans xz w.zn
  rcases Nat.lt_or_ge (P.p x r) t with l|l
  · exact .inl l
  have ge := w.avoid (Nat.le_trans w.vd dx) xn hr l
  have le : i≤P.p x r := by
    rcases Nat.eq_or_lt_of_le xz with e|f
    · subst x;exact w.lowerZ (lo rfl)
    exact w.closed dx f hr ge
  exact .inr ((w.safe dx xn hr).resolve_left (Nat.not_lt_of_ge le))

theorem rise (w : Piece P m t u i j d y z s) (e : s=m) :
    z=y ∧ ClosedTo P u i d y := by
  rcases w.choice with ⟨g,_,q⟩|⟨_,a,_⟩
  · exact ⟨g,q⟩
  have := a.low;omega

theorem power (w : Piece P m t u i j d y z s) (l : s<m) :
    z<y ∧ Escape P m t u i j d z s ∧ P.escapeCol u i d j≠0 := by
  rcases w.choice with ⟨_,e,_⟩|q
  · omega
  exact q

end Piece
end BM.Table
