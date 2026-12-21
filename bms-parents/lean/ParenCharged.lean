import ParenHeldTail
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {F G' : Nat → Nat}

/-- The last cap points to an earlier occurrence of the anchor.
Both the current occurrence and the stored long suffix reach it. -/
structure Charged (P Q A : Table h) (m t u i k : Nat) (f F g : Nat → Nat) : Prop
    extends Route P m t u where
  loc : Positioned P Q i m k f
  mq : Q.Marked
  pt : P.Station m u i
  ui : u<i
  lastLt : i<P.n
  early : t<u
  rep : Replacement P A m u i
  sameOld : ∀ x, x<u → f x=F x
  reach : Chain Q m (f u) (F u)
  held : HeldTail A Q u m i (i+k) F g

namespace Charged
variable (w : Charged P Q A m t u i k f F g)
include w

theorem ua : u≤A.n := by
  have c := w.rep.before.le
  rw [(w.ground.origin w.pt w.ui).n] at c;have := w.ui;omega

theorem first : Emb (P.take u) Q F := by
  have a := w.rep.before.small (by rw [(w.ground.origin w.pt w.ui).n];exact Nat.le_of_lt w.ui :
    u≤(P.capAt i m u).n)
  rw [(w.ground.origin w.pt w.ui).takeOld w.ui] at a
  rw [a];exact w.held.front

theorem fu : F u≤f u := w.reach.le

theorem wayTo : Chain Q (m-1) (f u) (F u) :=
  w.mq.mono (w.loc.size (Nat.le_of_lt w.length)) w.reach (Nat.sub_le _ _)

theorem sh : Crown Q (i+k) m (F u) := by
  rw [←w.loc.atEnd]
  refine ⟨w.mq,w.first.pos w.up (by rw [take_n];have := w.length;omega),
    Nat.lt_of_le_of_lt w.fu (w.loc.mono w.ui w.loc.source),w.loc.size w.loc.source,
    w.row,w.height,?_⟩
  exact (w.loc.path w.loc.source (w.fromU w.pt)).trans w.wayTo

theorem full : Crown Q (P.n+k) m (F u) := by
  rw [←w.loc.shift w.lastLt]
  refine ⟨w.mq,w.sh.pos,Nat.lt_of_le_of_lt w.fu (w.loc.mono w.length (Nat.le_refl _)),
    w.loc.bound,w.row,w.height,?_⟩
  exact (w.loc.path (Nat.le_refl _) w.path).trans w.wayTo

theorem slid (v : Slide Q Y (F u) d m) (my : Y.Marked) :
    Charged P Y A m t u i (k+d) (move (F u) d ∘ f) (move (F u) d ∘ F) (move (F u) d ∘ g) := by
  have l := w.sh.lt
  refine ⟨w.toRoute,w.loc.slid v (.inl l),my,w.pt,w.ui,w.lastLt,w.early,w.rep,
    fun x hx => congrArg (move (F u) d) (w.sameOld x hx),
    v.emb.path (w.loc.size (Nat.le_of_lt w.length)) w.reach,?_⟩
  have e := w.held.lift w.ua v.emb w.loc.target
  rw [move_ge (Nat.le_of_lt l),Nat.add_assoc] at e
  exact e

theorem agree (hx : x<i+k ∨ x=i+k ∧ r<m) :
    ((Q.capAt (i+k) m (F u)).expand 1).p x r=Q.p x r := by
  have c := w.sh
  rcases hx with l|⟨hx,h⟩
  · rw [expand_old (by rw [c.n];omega : x<(Q.capAt (i+k) m (F u)).n),c.prior l]
  subst x
  have e := c.live.expand_seam (Nat.zero_lt_succ 0) r
  rw [seam,c.n,if_pos (by rw [c.top];omega : r<(Q.capAt (i+k) m (F u)).top),c.beforeRow h] at e
  exact e


end Charged

end BM.Table
