import ParenRefill
/-!
Move an interval comparison to a smaller anchor. No edge
into the extra part of the shared prefix has to be added.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Hinge.enlarge (e : Hinge X Y a m p q) (ab : a≤b) (bp : b≤p) (bq : b≤q)
    (same : ∀ ⦃x r⦄, Safe b (m-1) r x → X.p x r=Y.p x r) :
    Hinge X Y b m p q := by
  refine ⟨bp,bq,e.le,e.ge,e.len,fun h => same h,?_⟩
  intro z hz h r hr
  rcases e.tail hz h r hr with ⟨u,v⟩|g
  · exact .inl ⟨u,by unfold Safe at *;omega⟩
  exact .inr g

variable [R : Rank h]
theorem Renovate.earlier (w : Renovate P Q b m) (ab : a≤b) : Renovate P Q a m := by
  refine ⟨Nat.le_trans ab w.ax,Nat.le_trans ab w.ay,
    fun {_ _} h => w.same (by unfold Safe at *;omega),?_⟩
  intro X Y x y e mx my
  apply w.rank x y _ mx my
  apply e.enlarge ab w.ax w.ay
  intro i r h
  rw [←x.eq (Nat.le_trans h.le w.ax),←y.eq (Nat.le_trans h.le w.ay),w.same h]

theorem Pre.renovate (w : Pre P Q) (a : Nat) (ha : a≤P.n) (m : Nat) :
    Renovate P Q a m := by
  refine ⟨ha,Nat.le_trans ha w.le,fun {_ _} h => w.eq (Nat.le_trans h.le ha) _,?_⟩
  intro X Y x y e _ my
  exact (e.emb (f:=id) (by rw [x.take_eq,y.take_eq];exact .initial w) (fun _ _ => rfl)).rank my

theorem Renovate.weak (w : Renovate P Q a m) (mp : P.Marked) (mq : Q.Marked) : P ≼ʳ Q :=
  w.rank (Pre.refl P) (Pre.refl Q) ⟨w.ax,w.ay,Nat.le_refl _,Nat.le_refl _,by omega,
    fun h => w.same h,fun _ h => by omega⟩ mp mq

theorem Ground.restoreDrop (w : Ground P Q m t u k f)
    (pt : P.Station m u j) (uj : u<j) :
    Renovate Q.drop ((Q.capAt (j+k) m (f u)).expand P.n) (f u) m := by
  have c := w.crown pt uj
  have q := w.chart.len
  have le := w.before
  have l := w.length
  rcases Nat.eq_or_lt_of_le pt.2.1.le with e|lt
  · subst j
    apply Pre.renovate _ _ (by rw [drop_n,q];omega)
    have g := (Q.capAt (P.n+k) m (f u)).expand_pre (Nat.zero_le P.n)
    rw [expand_zero,c.dropPre] at g;rw [drop,q];exact g
  apply Renovate.earlier (b:=j+k) (ab:=Nat.le_of_lt c.lt)
  have a := w.refill pt uj lt
  have h := w.high
  have b := w.gap pt uj
  have z := w.chart.frontAt w.lastBase (Nat.sub_le _ _)
  rw [show P.n-1+k=Q.n-1 by omega] at z
  refine a.renovate z b ?_
  intro x r hx
  have xn : x<Q.n := by have := hx.le;omega
  rw [Q.drop_p xn]
  rcases hx with lo|⟨rfl,o⟩
  · rw [expand_old (by rw [c.n];omega : x<(Q.capAt (j+k) m (f u)).n),c.prior lo]
  have y := c.live.expand_seam (by omega : 0<P.n) r
  rw [seam,c.n,if_pos (by rw [c.top];omega : r<(Q.capAt (j+k) m (f u)).top),
    c.beforeRow (by omega : r<m)] at y
  exact y.symm

end BM.Table
