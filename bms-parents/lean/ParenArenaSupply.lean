import ParenGain
/-!
Recover the old prefix at the current station. The first
station already has it. At later stations we use the strong
copy of the old drop and the provision from the route.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Slide.still (v : Slide U V a 0 m) : U=V := by
  have c := v.len
  refine Table.ext (by omega) ?_
  intro x _ hx r _ _
  by_cases l : x<a ∨ x=a ∧ r<m
  · exact (v.old l).symm
  rcases Nat.eq_or_lt_of_le (by omega : a≤x) with e|e
  · subst x;exact (v.high (by omega : m≤r)).symm
  have t := v.copy e hx r
  rw [move_zero] at t;exact t.symm

theorem Ground.walk (w : Ground P Q m t u k f)
    (l : Crossing P m t u i j d) (pr : Pre (Q.take (d+k-1)) A)
    (c : Stand Q U Y (f u) (j+k) m) : Walk P Y A d j m k (f u) f id := by
  have dx := l.vd
  have id0 := l.arm.gt
  have dj := l.dj
  refine ⟨w.ad dx,c.bn,?_,fun _ _ => rfl,?_⟩
  · apply Emb.initial
    have eq : Y.take (d+k-1)=Q.take (d+k-1) := by
      apply take_same _ (by have := c.bn;omega) (by rw [w.chart.len];have := l.jn;omega)
      intro x hx r;exact c.atPoint (.inl (by omega))
    rw [eq];exact pr
  intro x r dx0 xj hr lo
  have xi := Nat.le_trans xj l.jn
  have xv : P.child u P.n-1<x := by omega
  rw [c.atPoint (by omega : x+k<j+k ∨ x+k=j+k ∧ r<m),w.chart.outside xv xi hr]
  split
  · exact ⟨by rw [←w.chart.shift (by omega : P.child u P.n-1<d)]
              exact w.chart.mono (by assumption) l.dn,rfl⟩
  exact w.chart.shift (by omega)

theorem Arena.oldMap (w : Arena P Q X U m t u k f)
    (_c : P.Station m u i) (x : Nat) (hx : x<u) :
    f x=(move (f u) (f i-f u) ∘ f) x := by
  have l := w.chart.mono hx (Nat.le_of_lt w.length)
  rw [Function.comp_apply,move_lt l]

theorem Arena.hit (w : Arena P Q X U m t u k f)
    (c : P.Station m u i) : (move (f u) (f i-f u) ∘ f) u=f i := by
  rw [Function.comp_apply,move_self,Nat.add_sub_of_le (w.reach c).le]

variable [R : Rank h]

theorem Arena.setup (w : Arena P Q X U m t u k f) (l : Leg P m t u i j d)
    (v : Stand Q U V (f u) (f i) m) :
    ∃ H, H.Marked ∧ Pre (Q.take (d+k-1)) H ∧
      Emb (P.take (d+P.offset u i d-1)) H f ∧ Chain H (m-1) (f i) (f u) ∧
      Renovate H (V.take (P.n-1+k+(f i-f u))) (f i) m := by
  have gt := l.arm.gt
  have dn := l.dn
  have ul := l.length
  have st := v.stock w.entry w.ballot.trunk rfl
  have d0 := st.target
  have b := w.hit l.src
  have fi := st.old (by omega : u≤P.n-1)
  rw [b] at fi
  have sz : f i≤(V.take (P.n-1+k+(f i-f u))).n := by rw [take_n];omega
  rcases Nat.eq_or_lt_of_le l.ui with eq|lt
  · subst i
    rw [l.startAt,if_pos rfl,Nat.sub_self,Nat.add_zero]
    have s := v.slide
    rw [Nat.sub_self] at s
    rw [←s.still,←w.bg]
    refine ⟨_,w.mq.take _,take_pre_of_le _ (by omega),w.past.background,.refl _,.refl _ ?_ _⟩
    rw [take_n];have := w.before;have := w.past.target;omega
  have low : ∀ ⦃x r⦄, x<f i ∨ x=f i ∧ r<m →
      (V.take (P.n-1+k+(f i-f u))).p x r=Q.p x r := by
    intro x r hx
    rw [V.take_p (by omega : x≤P.n-1+k+(f i-f u)),v.atPoint hx]
  have g := st.background
  rw [w.ballot.actual] at g
  have z := w.supply l.src lt (w.chart.toEmb.lowCover l.src.2.1.le sz low)
    g (w.oldMap l.src) b
  rw [l.startAt,if_neg (by omega : ¬i=u),Nat.add_sub_cancel,P.take_all (Nat.le_refl _)]
  refine ⟨Q,w.mq,Q.take_pre _,w.chart.toEmb,w.reach l.src,?_⟩
  have gi := w.gap l.src lt
  have e : Renovate Q (V.take (P.n-1+k+(f i-f u))) (i+k) m := by
    refine z.renovate w.chart gi ?_
    intro x r hx
    have p := w.high
    rw [←w.chart.shift gi] at hx
    exact (low (by unfold Safe at hx;have := w.anchor;have := v.le;omega)).symm
  rw [←w.chart.shift gi] at e
  exact e

end BM.Table
