import ParenMutual
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Slot.chart (s : Slot X Y a h p q) (l : Chart X P a k f) (r : Chart Y Q a k f)
    (eq : P.take (a+k)=Q.take (a+k)) : Slot P Q (a+k) h (p+k) (q+k) := by
  have x := s.left
  have y := s.right
  have n := s.size
  have b := r.len
  have c := l.len
  refine ⟨by omega,by omega,by have := s.le;omega,by have := s.ge;omega,by omega,
    fun hi => common_initial eq hi.le _,?_⟩
  intro v hv hi i hr
  rw [Nat.add_right_comm p k v,Nat.add_right_comm q k v,
    l.outside (by omega : a<p+v) (by omega) hr,r.outside (by omega : a<q+v) (by omega) hr]
  rcases s.tail hv (by omega) i hr with ⟨e,sm⟩|⟨u,hu,e,h'⟩
  · rw [←e]
    by_cases lo : i≤h
    · exact .fixed (.of_le (l.old sm.le) lo)
    rw [X.above (by omega : h<i),l.zero];exact .fixed (.zero _ _ _)
  rw [e,h',l.shift (by omega : a<p+u),l.shift (by omega : a<q+u)]
  exact .inr ⟨u,hu,by omega,by omega⟩

variable [R : Rank h]

theorem Slot.carry (s : Slot X Y a h p q) (mx : X.Marked) (my : Y.Marked)
    (w : Mutual (X.take p) (Y.take q) a) : Mutual X Y a := by
  apply Mutual.build mx my (Nat.le_trans s.left s.le) (Nat.le_trans s.right s.ge) s.common
  intro P Q k f l r eq mp mq
  have v := s.chart l r eq
  exact Guard.equal (W:=portableRule) (z:=0)
    ⟨v,mp,mq,v.ge,a+k,_,_,a,f,f,.inl ⟨rfl,rfl⟩,w,(l.frontAt s.left s.le).toRebase,
      (r.frontAt s.right s.ge).toRebase,fun _ _ => rfl⟩ portable_lifts portable_bound

theorem Mutual.append (w : Mutual X Y a) (free : Detached Z a h p) (mz : Z.Marked)
    (old : X.take a=Z.take a) :
    Mutual (Z.stitch X p) (Z.stitch Y p) a := by
  have x := free.slot w.out.ax (fun {_ _} h => common_initial old h.le _)
  have y := free.slot w.out.ay (fun {_ _} h => common_initial (w.out.old.symm.trans old) h.le _)
  have a0 := (Z.stitch_pre X p).take_eq
  have a1 := (Z.stitch_pre Y p).take_eq
  apply (x.flip.trans y).carry (x.flip.marked mz (by rw [a0];exact w.out.mx))
    (y.flip.marked mz (by rw [a1];exact w.out.my))
  rw [a0,a1];exact w

theorem Poll.stable (q : Poll P m t u j X) (pt : P.Station m u j) (uj : u<j) :
    Mutual (P.capAt j m u) (X.repin P.n t u) (P.child u P.n-1) := by
  have w := q.candidate
  have g := w.ground
  have c := g.origin pt uj
  have h0 := g.gap pt uj
  have le := g.lastBase
  have xy : (P.capAt j m u).take (P.child u P.n-1)=P.take (P.child u P.n-1) := c.earlier h0
  have y : P.take (P.n-1)=(X.repin P.n t u).take (P.n-1) := w.actual.symm
  have b := w.trunk.start
  apply Mutual.build c.mark w.trunk.mx (by rw [c.n];omega) (by omega) (xy.trans (same_pre y le))
  intro U V k f x v bg mu mv
  obtain ⟨Q,a,z⟩ := x.freshWith xy (Nat.le_trans le (Nat.sub_le _ _))
  have mq := a.marked w.mp (by rw [←z];exact mu.take _)
  have ground : Ground P Q m t u k f := ⟨w.toRoute,a,mq⟩
  have e := ground.capChart pt uj
  have old : Q.take (P.child u P.n-1+k)=(Q.capAt (j+k) m (f u)).take (P.child u P.n-1+k) :=
    (ground.crown pt uj).earlier (by omega : P.child u P.n-1+k<j+k) |>.symm
  rw [x.unique e.toRebase (z.trans old) (fun _ _ => rfl)]
  exact ground.elected q pt uj (v.through le (by omega)) (a.common v (z.symm.trans bg) y
    le (Nat.sub_le _ _) (by omega)) mv

end BM.Table
