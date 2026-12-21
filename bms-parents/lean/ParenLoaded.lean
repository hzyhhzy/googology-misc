import ParenSavedPath
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


/-- A later occurrence can use a complete earlier copy, even
if its own prefix has gaps or a different low part at i. -/
structure Loaded (P Q : Table h) (m t u i k : Nat) (f g : Nat → Nat) : Prop
    extends Route P m t u where
  loc : Positioned P Q i m k f
  mq : Q.Marked
  pt : P.Station m u i
  ui : u<i
  lastLt : i<P.n
  saved : Saved (P.capAt P.n m u) Q u (P.child u P.n) (i+k) f g

namespace Loaded
variable (w : Loaded P Q m t u i k f g)
include w

theorem sh : Crown Q (i+k) m (f u) := by
  rw [←w.loc.atEnd]
  exact ⟨w.mq,w.loc.toChart.pos w.up (Nat.le_of_lt w.length),
    w.loc.mono w.ui w.loc.source,w.loc.size w.loc.source,w.row,w.height,w.loc.toChart.path w.loc.source (w.fromU w.pt)⟩

theorem full : Crown Q (P.n+k) m (f u) :=
  (show Stretch P Q m t u k i f from
    ⟨w.toRoute,Nat.le_of_lt w.ui,by have := w.lastLt;omega,w.loc.toChart,w.mq⟩).crown
      w.last w.length w.lastLt

theorem slid (v : Slide Q Y (f u) d m) (my : Y.Marked) :
    Loaded P Y m t u i (k+d) (move (f u) d ∘ f) (move (f u) d ∘ g) := by
  have l := w.sh.lt
  refine ⟨w.toRoute,w.loc.slid v (.inl l),my,w.pt,w.ui,w.lastLt,?_⟩
  rw [←Nat.add_assoc]
  exact w.saved.slide v (Nat.le_of_lt l) w.loc.target

theorem oldCopy :
    Emb (P.capAt P.n m u) (Q.capAt (i+k) m (f u)).drop g := by
  have c := w.sh
  have y := w.saved.earlier
  rw [c.dropPre]
  exact w.saved.emb.cut (Q.take_pre _) (by rw [take_n];have := c.le;omega)

theorem start : f u < g (P.child u P.n) := by
  rw [←w.saved.old u (Nat.le_refl _)]
  exact w.saved.emb.mono w.child.gt (by rw [w.endCap.n];exact w.child.path.le)

theorem first : Chain (Q.capAt (i+k) m (f u)) 1 (i+k) (g (P.child u P.n)) := by
  apply w.saved.chain.same
  intro x _ hx
  rcases Nat.eq_or_lt_of_le hx with e|l
  · subst x;exact w.sh.beforeRow w.high
  exact w.sh.prior l _

theorem agree (hx : x<i+k ∨ x=i+k ∧ r<m) :
    ((Q.capAt (i+k) m (f u)).expand 1).p x r=Q.p x r := by
  have c := w.sh
  rcases hx with l|⟨hx,h⟩
  · rw [expand_old (by rw [c.n];omega : x<(Q.capAt (i+k) m (f u)).n),c.prior l]
  subst x
  have e := c.live.expand_seam (Nat.zero_lt_succ 0) r
  rw [seam,c.n,if_pos (by rw [c.top];omega : r<(Q.capAt (i+k) m (f u)).top),c.beforeRow h] at e
  exact e

variable [R : Rank h]

theorem refill :
    Renovate Q ((Q.capAt (i+k) m (f u)).expand 1) (i+k) m := by
  have c := w.sh
  let S := Q.capAt (i+k) m (f u)
  have l := c.live.shiftTerm c.mark 0
  rw [expand_zero,c.root,c.top] at l
  have b : i+k≤(S.expand 1).n := by
    unfold S;rw [c.live.expand_n,c.n,Nat.one_mul];have := c.live.wpos;omega
  have e := w.oldCopy.comp l.emb
  have d := e.pre ((P.capAt P.n m u).take_pre (P.n-1))
  rw [w.endCap.takeOld (by have := w.length;omega : P.n-1<P.n)] at d
  have y := w.supply w.pt w.ui (w.loc.toChart.toEmb.lowCover w.loc.source (by rw [w.loc.atEnd];exact b)
    (by rw [w.loc.atEnd];exact fun {_ _} h => w.agree h)) d (by
      intro x hx
      rw [Function.comp_apply,w.saved.old _ (Nat.le_of_lt hx),
        move_lt (w.loc.mono hx (Nat.le_of_lt w.length))]) (by
      rw [Function.comp_apply,w.saved.old _ (Nat.le_refl _),move_self,w.loc.atEnd,c.width,Nat.add_sub_of_le (Nat.le_of_lt c.lt)])
  refine ⟨w.loc.target,b,fun {x r} hx => (w.agree (x:=x) (r:=r) (by have := c.lt;have := w.high;unfold Safe at hx;omega)).symm,?_⟩
  intro A B a b s ma mb
  have p := y
  rw [←b.take_eq] at p
  exact p.apply s ma mb w.loc.atEnd (by rw [a.take_eq];exact w.loc.toRebase)
    (by rw [←a.small w.loc.target];exact w.loc.maskAt)

end Loaded

end BM.Table
