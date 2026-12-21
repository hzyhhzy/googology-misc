import ParenUpperChild
namespace BM.Table
set_option autoImplicit false
variable {α : Nat}
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Stretch.bridge (w : Stretch P Q m t u k α f)
    (pt : P.Station m u i) (ok : u<i → α<i) : Chain Q m (Q.p (f u) m) (Q.p (f i) m) := by
  rcases Nat.eq_or_lt_of_le pt.1 with eq|l
  · rw [eq];exact .refl _
  have g := ok l
  rw [w.chart.exact g pt.2.1.le _ w.row,w.atRow pt l]
  have c := w.chart.path (Nat.le_of_lt w.length) (w.link.trans (Chain.one P m t))
  exact c.next (Nat.ne_of_gt (w.chart.mono (Nat.lt_of_lt_of_le (P.lt w.pos m) w.tu)
    (Nat.le_of_lt w.length)))

/-- A segment i..j considered below the possibly later controller l. -/
structure RoundSite (P Q : Table h) (m t u k α i j d l : Nat) (f : Nat → Nat) : Prop
    extends Stretch P Q m t u k α f where
  leg : Leg P m t u i j d
  stop : P.Station m u l
  later : j≤l
  room : RoomFor P u α l
  near : u<i → α<i
  freeAt : α<d

namespace RoundSite
variable (w : RoundSite P Q m t u k α i j d l f)
include w

theorem ul : u<l := Nat.lt_of_lt_of_le w.leg.uj w.later
theorem al : α<l := w.gap w.stop w.ul w.room
theorem aj : α<j := Nat.lt_of_lt_of_le w.freeAt w.leg.dj
theorem cap : Crown Q (l+k) m (f u) := w.crown w.stop w.ul w.al
theorem di : f i<d+k := by
  rw [←w.chart.shift w.freeAt]
  exact w.chart.mono w.leg.arm.gt w.leg.dn
theorem dl : d+k≤l+k := Nat.add_le_add_right (Nat.le_trans w.leg.dj w.later) _
theorem stay : f u≤f i := (w.reach w.leg.src).le
theorem low (hr : r<m) : Chain Q r (l+k) (f i) := by
  rw [←w.chart.shift w.al]
  apply w.chart.path w.stop.2.1.le
  exact w.mp.mono w.stop.2.1.le
    (w.leg.src.2.1.squeeze w.stop.2.1 (by have := w.leg.lt;have := w.later;omega)) (by omega)

theorem startAt : Chain (Q.capAt (l+k) m (f u)) 1 (l+k) (d+k) := by
  have c := w.cap
  have e := w.chart.path w.stop.2.1.le
    (w.leg.stem (Nat.le_trans w.leg.dj w.later) w.stop.2.1.le)
  rw [w.chart.shift w.al,w.chart.shift w.freeAt] at e
  apply e.same
  intro x _ hx
  rcases Nat.eq_or_lt_of_le hx with rfl|lt
  · exact c.beforeRow w.high
  exact c.prior lt _

theorem free : Detached (Q.capAt (l+k) m (f u)) (f i) m (d+k-1) := by
  have c := w.cap
  have di := w.di
  have dl := w.dl
  have gt := w.freeAt
  refine ⟨by omega,by rw [c.n];omega,?_⟩
  intro x r dx xl hr hp
  rw [c.n] at xl
  by_cases lo : x=l+k → r<m
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k≤x)
    have dv : d≤v := by omega
    have vn := Nat.le_trans (by omega : v≤l) w.stop.2.1.le
    have e : (Q.capAt (l+k) m (f u)).p (k+v) r=f (P.p v r) := by
      rw [Nat.add_comm k v,←w.chart.outside (by omega : α<v) vn hr]
      rcases Nat.eq_or_lt_of_le (by omega : v+k≤l+k) with eq|lt
      · rw [eq,c.beforeRow (lo (by omega))]
      exact c.prior lt _
    rw [e] at hp ⊢
    rcases w.leg.safe dv vn hr with l|e|h
    · exact .inl (w.chart.mono l w.leg.src.2.1.le)
    · rw [e];exact .of_le (Nat.le_refl _) (w.leg.allRows dv vn hr e)
    rw [w.chart.shift (by omega : α<P.p v r)] at hp;omega
  rw [show x=l+k by omega]
  rcases Nat.eq_or_lt_of_le (by omega : m≤r) with eq|lt
  · rw [←eq,c.hit];exact .of_le w.stay (Nat.le_refl _)
  rw [c.above lt];exact .zero _ _ _

end RoundSite
end BM.Table
