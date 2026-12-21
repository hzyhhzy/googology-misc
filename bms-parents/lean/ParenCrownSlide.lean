import ParenRestoreDrop
/-!
The cap is compatible with a simultaneous shift of its
root and last column. In particular this applies when the
earlier background consists of whole turns.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Crown.slid (c : Crown P i m a) (d0 : Slide P Q a d m) (mq : Q.Marked) :
    Crown Q (i+d) m (a+d) := by
  have h := c.lt
  refine ⟨mq,by have := c.pos;omega,by omega,by rw [d0.len];have := c.le;omega,c.row,c.hh,?_⟩
  have y := d0.emb.path c.le c.path
  rw [move_ge (by omega : a≤i),move_self] at y;exact y

theorem Crown.slidCap (c : Crown P i m a) (e : Slide P Q a d m) (mq : Q.Marked) :
    Slide (P.capAt i m a) (Q.capAt (i+d) m (a+d)) a d m := by
  have l := c.lt
  have z := c.slid e mq
  refine ⟨c.pos,by rw [c.n];omega,by rw [c.n,z.n],?_,?_,?_,?_⟩
  · intro x r h
    rw [c.prior (by omega : x<i),z.prior (by omega : x<i+d),e.old h]
  · intro r hr
    rw [c.prior l,z.prior z.lt,e.high hr]
  · intro r hr;exact (e.low hr).same fun _ _ hi => z.prior (Nat.lt_of_le_of_lt hi z.lt) _
  intro x hx hi r
  rw [c.n] at hi
  rcases Nat.eq_or_lt_of_le hi with u|u
  · subst x
    rcases Nat.lt_trichotomy r m with h|h|h
    · rw [c.beforeRow h,z.beforeRow h,e.copy hx c.le]
    · rw [h,c.hit,z.hit,move_self]
    rw [c.above h,z.above h,move_lt c.pos]
  rw [c.prior u,z.prior (by omega : x+d<i+d),e.copy hx (Nat.le_trans hi c.le)]

theorem Slide.paired (e : Slide X U a d m) (z : Slide X V a d m)
    (same : ∀ ⦃i r⦄, i<a+d ∨ i=a+d ∧ r<m → U.p i r=V.p i r) : U=V := by
  refine Table.ext (e.len.trans z.len.symm) ?_
  intro i _ hi r _ _
  by_cases h : i<a+d ∨ i=a+d ∧ r<m
  · exact same h
  rcases Nat.eq_or_lt_of_le (by omega : a+d≤i) with u|u
  · subst i;rw [e.high (by omega : m≤r),z.high (by omega : m≤r)]
  have := e.len
  rw [show i=i-d+d by omega,e.copy (by omega : a<i-d) (by omega),
    z.copy (by omega : a<i-d) (by omega)]

theorem Stand.agree (v : Stand P X U a b m) (z : Stand P X V a b m) : U=V := by
  apply v.slide.paired z.slide
  rw [Nat.add_sub_of_le v.le]
  exact fun {_ _} h => (v.atPoint h).trans (z.atPoint h).symm

theorem Ground.moved (w : Ground P Q m t u k f) (s : Slide Q Y (f u) d m) (my : Y.Marked) :
    Ground P Y m t u (k+d) (move (f u) d ∘ f) :=
  ⟨w.toRoute,w.chart.moved s (w.chart.old w.start),my⟩

theorem Ground.atStation (w : Ground P Q m t u k f) (pt : P.Station m u i) :
    ∃ Y, Stand Q Q Y (f u) (f i) m := by
  rcases Nat.eq_or_lt_of_le pt.1 with e|lt
  · subst i
    exact ⟨Q,Nat.le_refl _,by rw [Nat.sub_self];exact .zero _ w.anchor (Nat.le_trans w.before w.past.target) _,w.mq,fun {_ _} _ => rfl⟩
  rw [w.chart.shift (w.gap pt lt)]
  exact Stand.build (w.crown pt lt) w.mq (Nat.le_trans w.before w.past.target) rfl

end BM.Table
