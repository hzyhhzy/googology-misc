import ParenCrownSlide
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable {α : Nat}

/-- The background may be enlarged through any cut after the
anchor. For an intermediate stopping point the entire route
has to be present. At the last station only the final leg is needed. -/
structure Stretch (P Q : Table h) (m t u k α : Nat) (f : Nat → Nat) : Prop
    extends Route P m t u where
  start : u≤α
  lastBase : α≤P.n-1
  chart : Chart P Q α k f
  mq : Q.Marked

def RoomFor (P : Table h) (u α j : Nat) : Prop :=
  α=P.child u P.n-1 ∨ j=P.n

theorem Ground.stretch (w : Ground P Q m t u k f) :
    Stretch P Q m t u k (P.child u P.n-1) f :=
  ⟨w.toRoute,w.start,w.lastBase,w.chart,w.mq⟩

namespace Stretch

theorem past (w : Stretch P Q m t u k α f) : Rebase P Q (P.n-1) (P.n-1+k) f :=
  w.chart.through w.lastBase (Nat.sub_le _ _)
theorem before (w : Stretch P Q m t u k α f) : f u≤P.n-1+k :=
  w.past.old (by have := w.length;omega)

theorem anchor (w : Stretch P Q m t u k α f) : 0<f u :=
  w.chart.pos w.up (Nat.le_of_lt w.length)

theorem gap (w : Stretch P Q m t u k α f) (pt : P.Station m u j) (uj : u<j)
    (ok : RoomFor P u α j) : α<j := by
  rcases ok with rfl|rfl
  · exact (Ground.gap ⟨w.toRoute,w.chart,w.mq⟩ pt uj)
  have := w.lastBase;omega

theorem reach (w : Stretch P Q m t u k α f) (c : P.Station m u i) :
    Chain Q (m-1) (f i) (f u) :=
  w.chart.path c.2.1.le (w.fromU c)
theorem crown (w : Stretch P Q m t u k α f) (c : P.Station m u i) (l : u<i) (ai : α<i) :
    Crown Q (i+k) m (f u) := by
  have f0 := w.chart.shift (ai)
  rw [←f0]
  exact ⟨w.mq,w.anchor,w.chart.mono l c.2.1.le,w.chart.size c.2.1.le,
    w.row,w.height,w.reach c⟩

theorem fresh (w : Stretch P Q m t u k α f) (x : Ballot P X m t u) :
    ∃ U, Rebase (X.repin P.n t u) U (P.n-1) (P.n-1+k) f ∧
      Q.take (P.n-1+k)=U.take (P.n-1+k) ∧ U.Marked := by
  have e : Chart P Q (P.n-1) k f :=
    ⟨w.past,fun _ h => w.chart.shift (Nat.lt_of_le_of_lt w.lastBase h)⟩
  obtain ⟨U,b,d⟩ := e.freshWith (show P.take (P.n-1)=(X.repin P.n t u).take (P.n-1)
    from x.actual.symm) (Nat.le_trans (Nat.sub_le _ _) x.trunk.start)
  exact ⟨_,b.toRebase,d,b.marked x.trunk.mx (by rw [←d];exact w.mq.take _)⟩

theorem moved (w : Stretch P Q m t u k α f) (s : Slide Q Y (f u) d m) (my : Y.Marked) :
    Stretch P Y m t u (k+d) α (move (f u) d ∘ f) :=
  ⟨w.toRoute,w.start,w.lastBase,w.chart.moved s (w.chart.old w.start),my⟩

theorem atStation (w : Stretch P Q m t u k α f) (pt : P.Station m u i) (ok : u<i → α<i) :
    ∃ Y, Stand Q Q Y (f u) (f i) m := by
  rcases Nat.eq_or_lt_of_le pt.1 with e|lt
  · subst i
    exact ⟨Q,Nat.le_refl _,by rw [Nat.sub_self];exact .zero _ w.anchor (Nat.le_trans w.before w.past.target) _,w.mq,fun {_ _} _ => rfl⟩
  rw [w.chart.shift (ok lt)]
  exact Stand.build (w.crown pt lt (ok lt)) w.mq (Nat.le_trans w.before w.past.target) rfl

variable [R : Rank h]

theorem restoreDrop (w : Stretch P Q m t u k α f)
    (pt : P.Station m u j) (uj : u<j) (ok : RoomFor P u α j) :
    Renovate Q.drop ((Q.capAt (j+k) m (f u)).expand P.n) (f u) m := by
  rcases ok with e|rfl
  · subst α;exact Ground.restoreDrop ⟨w.toRoute,w.chart,w.mq⟩ pt uj
  have c := w.crown pt uj (by have := w.lastBase;omega)
  have q := w.chart.len
  have le := w.before
  have l := w.length
  apply Pre.renovate _ _ (by rw [drop_n,q];omega)
  have g := (Q.capAt (P.n+k) m (f u)).expand_pre (Nat.zero_le P.n)
  rw [expand_zero,c.dropPre] at g;rw [drop,q];exact g
end Stretch

end BM.Table
