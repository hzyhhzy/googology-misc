import ParenTrunkMove
/-!
The same enlarged background for the weak table and
a winning candidate. It can contain all earlier rounds.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

structure Ground (P Q : Table h) (m t u k : Nat) (f : Nat → Nat) : Prop
    extends Route P m t u where
  chart : Chart P Q (P.child u P.n-1) k f
  mq : Q.Marked

namespace Ground

theorem start (w : Ground P Q m t u k f) : u≤P.child u P.n-1 :=
  by have := w.child.gt;omega
theorem lastBase (w : Ground P Q m t u k f) : P.child u P.n-1≤P.n-1 :=
  Nat.sub_le_sub_right w.child.path.le _
theorem past (w : Ground P Q m t u k f) : Rebase P Q (P.n-1) (P.n-1+k) f :=
  w.chart.through w.lastBase (Nat.sub_le _ _)
theorem before (w : Ground P Q m t u k f) : f u≤P.n-1+k :=
  w.past.old (by have := w.length;omega)
theorem ad (w : Ground P Q m t u k f) (dx : P.child u P.n≤d) : f u<d+k :=
  by have := w.chart.old w.start;have := w.child.gt;omega
theorem anchor (w : Ground P Q m t u k f) : 0<f u :=
  w.chart.pos w.up (Nat.le_of_lt w.length)
theorem gap (w : Ground P Q m t u k f) (c : P.Station m u i) (l : u<i) :
    P.child u P.n-1<i := by
  have := w.child.low (w.mp.mono (Nat.le_refl _) c.2.1 (by have := w.high;omega)) l
  omega
theorem reach (w : Ground P Q m t u k f) (c : P.Station m u i) :
    Chain Q (m-1) (f i) (f u) :=
  w.chart.path c.2.1.le (w.fromU c)
theorem crown (w : Ground P Q m t u k f) (c : P.Station m u i) (l : u<i) :
    Crown Q (i+k) m (f u) := by
  have f0 := w.chart.shift (w.gap c l)
  rw [←f0]
  exact ⟨w.mq,w.anchor,w.chart.mono l c.2.1.le,w.chart.size c.2.1.le,
    w.row,w.height,w.reach c⟩

theorem fresh (w : Ground P Q m t u k f) (x : Ballot P X m t u) :
    ∃ U, Rebase (X.repin P.n t u) U (P.n-1) (P.n-1+k) f ∧
      Q.take (P.n-1+k)=U.take (P.n-1+k) ∧ U.Marked := by
  have e : Chart P Q (P.n-1) k f :=
    ⟨w.past,fun _ h => w.chart.shift (Nat.lt_of_le_of_lt w.lastBase h)⟩
  obtain ⟨U,b,d⟩ := e.freshWith (show P.take (P.n-1)=(X.repin P.n t u).take (P.n-1)
    from x.actual.symm) (Nat.le_trans (Nat.sub_le _ _) x.trunk.start)
  exact ⟨_,b.toRebase,d,b.marked x.trunk.mx (by rw [←d];exact w.mq.take _)⟩

end Ground

structure Arena (P Q X U : Table h) (m t u k : Nat) (f : Nat → Nat) : Prop
    extends Ground P Q m t u k f where
  ballot : Ballot P X m t u
  win : ¬ X ≺ₗ P.single m t
  entry : Rebase (X.repin P.n t u) U (P.n-1) (P.n-1+k) f
  bg : Q.take (P.n-1+k)=U.take (P.n-1+k)
  mu : U.Marked

namespace Arena
theorem trunk (w : Arena P Q X U m t u k f) : Trunk U (P.n-1+k+1) (f u) m :=
  w.ballot.trunk.moved w.entry w.mu

theorem stand (w : Arena P Q X U m t u k f) (c : P.Station m u i) :
    ∃ V, Stand Q U V (f u) (f i) m := by
  rcases Nat.eq_or_lt_of_le c.1 with e|l
  · subst i
    refine ⟨U,Nat.le_refl _,?_,w.mu,?_⟩
    · rw [Nat.sub_self];exact .zero U w.anchor (by have := w.trunk.lt;have := w.trunk.start;omega) _
    intro x r hx;exact (common_initial w.bg (by have := w.before;omega) _).symm
  rw [w.chart.shift (w.gap c l)]
  exact Stand.build (w.crown c l) w.mu (by have := w.trunk.lt;have := w.trunk.start;omega)
    (same_pre w.bg w.before)

theorem shift (w : Arena P Q X U m t u k f) (v : Stand Q U V (f u) b m)
    (s : Stand Q Q Y (f u) b m) :
    Arena P Y X V m t u (k+(b-f u)) (move (f u) (b-f u) ∘ f) := by
  refine ⟨⟨w.toRoute,w.chart.moved s.slide (w.chart.old w.start),s.mv⟩,
    w.ballot,w.win,?_,?_,v.mv⟩
  · rw [←Nat.add_assoc];exact w.entry.slide v.slide w.before
  rw [←Nat.add_assoc]
  exact s.same v w.bg w.before w.past.target w.entry.target

end Arena
end BM.Table
