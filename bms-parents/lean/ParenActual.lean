import ParenSprig
/-!
Recover the real parent u. The uncapped external entries
of either copy are strictly before t.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat}

def chosen (P : Table h) (m t u d z s : Nat) :=
  (P.branchTip m t d z s).repin P.n t u

def actualTree (P : Table h) (m t u d z s : Nat) := (P.raw m t d z s).repin P.n t u

variable [R : Rank h]
namespace Piece

theorem ud (w : Piece P m t u i j d y z s) : u<d := Nat.lt_of_le_of_lt w.ui w.arm.gt

theorem actual (w : Piece P m t u i j d y z s) :
    Sprig P (P.chosen m t u d z s) u d z (P.n-d) s := by
  have v := w.virtual
  have n := w.dn
  have ge : P.n≤z+(P.n-d) := by have := w.dz;omega
  unfold chosen
  refine ⟨w.up,w.ud,w.dz,w.tall,v.n,?_,?_,?_,?_⟩
  · intro x hx r
    rw [repin_old _ _ _ (by omega : x<P.n),v.old hx]
  · rw [repin_new _ w.pos w.length ge (by have := w.tall;omega : 0<s),v.hit,
      redirect,if_pos rfl]
  · intro r hr
    rw [repin_new _ w.pos w.length ge (by omega : 0<r),v.zero hr,
      redirect,if_neg (by have := w.pos;omega)]
  intro x r dx xz hr lo
  rw [repin_new _ w.pos w.length (by omega : P.n≤x+(P.n-d)) hr,v.read dx xz hr lo]
  have q := w.tu
  have l := w.ud
  have p := w.ui
  rcases w.clean dx xz hr lo with f|f|f
  · rw [squash_lt v.lt f,squash_lt l (by omega : P.p x r<u),redirect,if_neg (by omega)]
  · rw [f,squash_mid (Nat.le_trans q p) w.arm.gt,squash_mid p w.arm.gt,
      redirect,if_pos rfl]
  rw [squash_hi _ _ f,squash_hi _ _ f,redirect,if_neg (by omega)]

theorem trunk (w : Piece P m t u i j d y z s) :
    Trunk (P.actualTree m t u d z s) P.n u m := w.rawBallot.trunk

theorem actualOld (w : Piece P m t u i j d y z s) :
    (P.actualTree m t u d z s).take (P.n-1)=P.drop := w.rawBallot.actual

theorem sameTree (_w : Piece P m t u i j d y z s) (eq : s=m) :
    P.actualTree m t u d z s=P.chosen m t u d z s := by
  unfold actualTree raw chosen;dsimp only;rw [if_pos eq]

theorem budTree (w : Piece P m t u i j d y z s) (lt : s<m) :
    P.actualTree m t u d z s=(P.chosen m t u d z s).bud P.n 1 := by
  have b := w.commonPower lt
  have hh := w.height
  have p := w.high
  have a := w.length
  unfold actualTree raw chosen branchTip
  simp only [if_neg (Nat.ne_of_lt lt)]
  let L := P.limb m t d z s
  have dn : P.n≤L.n := b.start
  have q : 1≤h := by omega
  change (L.bud P.n 1).repin P.n t u = (L.repin P.n t u).bud P.n 1
  refine Table.ext rfl ?_
  intro x hx hu r hr rh
  change x≤L.n+1 at hu
  rcases Nat.eq_or_lt_of_le hu with e|l
  · subst x
    have e := bud_at (a:=P.n) (P:=L.repin P.n t u) dn q hr
    rw [repin_n] at e
    rw [e,repin_new _ w.pos a (by omega : P.n≤L.n+1) hr,bud_at dn q hr]
    have := w.tu;have := w.pos
    unfold redirect;split <;> split <;> omega
  have e : x≤L.n := by omega
  rw [←((L.repin P.n t u).bud_pre P.n 1).eq e]
  exact repin_past _ w.pos a ((L.bud_pre P.n 1).eq e r).symm

theorem chosenPre (w : Piece P m t u i j d y z s) :
    Pre (P.chosen m t u d z s) (P.actualTree m t u d z s) := by
  rcases Nat.eq_or_lt_of_le w.sm with e|l
  · rw [w.sameTree e];exact .refl _
  rw [w.budTree l];exact bud_pre _ _ _

theorem marked (w : Piece P m t u i j d y z s) : (P.chosen m t u d z s).Marked :=
  w.trunk.mx.pre w.chosenPre

theorem width (w : Piece P m t u i j d y z s) :
    (P.actualTree m t u d z s).n≤j+(P.n-d) := by
  rcases Nat.eq_or_lt_of_le w.sm with e|l
  · rw [w.sameTree e,w.actual.n];have := w.zj;omega
  rw [w.budTree l,bud_n,w.actual.n];have := (w.power l).2.1.ej;omega

end Piece
end BM.Table
