import ParenArenaUpper
/-!
The short controller supplies the full weak drop. For a
strictly earlier virtual parent the new m-edge gives an
offer. With coincident parents lift a finite descent.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

namespace Ground

theorem origin (w : Ground P Q m t u k f) (pt : P.Station m u j) (l : u<j) :
    Crown P j m u :=
  ⟨w.mp,w.up,l,pt.2.1.le,w.row,w.height,w.fromU pt⟩

theorem capChart (w : Ground P Q m t u k f) (pt : P.Station m u j) (l : u<j) :
    Chart (P.capAt j m u) (Q.capAt (j+k) m (f u)) (P.child u P.n-1) k f := by
  have e := w.origin pt l
  have c := w.crown pt l
  have g := w.gap pt l
  have le := pt.2.1.le
  apply w.chart.rebuild _ (by rw [e.n];omega) _ (by rw [e.n,c.n])
  · intro i hi li r hr
    rw [e.n] at li
    rcases Nat.eq_or_lt_of_le li with h|h
    · subst i
      rcases Nat.lt_trichotomy r m with a|a|a
      · rw [c.beforeRow a,e.beforeRow a,w.chart.outside g le hr]
      · rw [a,c.hit,e.hit]
      rw [c.above a,e.above a,w.chart.zero]
    rw [c.prior (by omega : i+k<j+k),e.prior h,w.chart.outside hi (by omega) hr]
  · apply take_same _ (by omega) (by rw [e.n];omega)
    intro x hx r;rw [e.prior (by omega : x<j)]
  apply take_same _ (by rw [w.chart.len];omega) (by rw [c.n];omega)
  intro x hx r;rw [c.prior (by omega : x<j+k)]

theorem refillPath (w : Ground P Q m t u k f) (pt : P.Station m u j) (l : u<j) (lt : t<u) :
    Chain ((Q.capAt (j+k) m (f u)).expand P.n) m (f j) (f t) := by
  have c := w.crown pt l
  have a := w.chart.path (Nat.le_of_lt w.length) w.link
  have b := c.lt
  have t0 := w.length
  rw [w.chart.shift (w.gap pt l)]
  have seam := c.live.expand_seam (by omega : 0<P.n) m
  rw [c.n,Table.seam,if_neg (by rw [c.top];omega : ¬m<(Q.capAt (j+k) m (f u)).top),c.root,c.prior b] at seam
  apply Chain.step
  rw [seam]
  have step := a.next (Nat.ne_of_gt (w.chart.mono lt (Nat.le_of_lt t0)))
  exact step.same fun x _ hx => by
    have := Q.le (f u) m
    rw [expand_old (by rw [c.n];omega : x<(Q.capAt (j+k) m (f u)).n),c.prior (by omega : x<j+k)]

variable [R : Rank h]

theorem refill (w : Ground P Q m t u k f) (pt : P.Station m u j)
    (l : u<j) (jn : j<P.n) :
    Provision P.drop ((Q.capAt (j+k) m (f u)).expand P.n) j m f := by
  have h := w.high
  have e := w.origin pt l
  have c := w.crown pt l
  have dj : j≤P.drop.n := by rw [drop_n];omega
  have st : P.drop.Standard := w.good.standard.take _
  refine ⟨st,by omega,dj,w.row,?_⟩
  rcases Nat.eq_or_lt_of_le w.tu with eq|lt
  · subst t
    have low := pt.2.2
    have v : Diff P (P.capAt j m u) j m :=
      ⟨by omega,pt.2.1.le,Nat.le_of_eq e.n.symm,fun _ g _ => (e.prior g _).symm,
        fun _ g => (e.beforeRow g).symm,by rw [e.hit];exact low⟩
    have z := e.mark.go w.good.standard v.lex P.n (Nat.le_refl _)
    have pos := c.live
    have a := (w.capChart pt l).mask (by rw [e.n];exact w.gap pt l) (m-1)
    obtain ⟨g,up,fix⟩ := a.terms (by rw [e.top];omega) c.mark P.n
    have d := e.live.lower_pre (by omega : 0<P.n)
    have i := e.eq.mpr (w.same pt l)
    change (P.capAt j m u).lower=P.take j at i
    rw [i] at d
    have bg := d.take_eq
    rw [e.nt] at bg
    exact .inl ⟨_,_,e.mark.expand _,by have := d.le;rw [e.nt] at this;omega,
      bg.trans (take_drop jn).symm,z.trans (P.desc_take _),up,fun _ hi => fix _ (by rw [e.n];omega)⟩
  have y := w.refillPath pt l lt
  have x : Crown P.drop j m t := by
    refine ⟨w.mp.take _,w.pos,by omega,dj,w.row,w.height,?_⟩
    exact (w.fromT pt).cut (P.take_pre _) dj
  right
  refine ⟨t,x,by rw [P.drop_p jn];exact w.weak pt l,?_⟩
  apply LowCover.cap _ x y
  apply (w.chart.toEmb.pre (P.take_pre (P.n-1))).lowCover dj (by
    have v := c.live.lower_pre (by omega : 0<P.n)
    have b := v.le
    rw [c.live.lower_n,c.n] at b
    rw [w.chart.shift (w.gap pt l)];exact b)
  intro i r hi
  rw [w.chart.shift (w.gap pt l)] at hi
  rcases hi with a|⟨rfl,b⟩
  · rw [expand_old (by rw [c.n];omega : i<(Q.capAt (j+k) m (f u)).n),c.prior a]
  have s := c.live.expand_seam (by omega : 0<P.n) r
  rw [seam,c.n,if_pos (by rw [c.top];omega : r<(Q.capAt (j+k) m (f u)).top),
    c.beforeRow b] at s
  exact s

end Ground
end BM.Table
