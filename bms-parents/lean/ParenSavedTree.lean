import ParenRetainEnd
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable [R : Rank h]

theorem Piece.recoverTree (w : Piece P m t u i P.n d y z s) (ui : u<i)
    (e : Emb (P.capAt P.n m u) B f) (mb : B.Marked)
    (rk : B.join (P.capAt P.n m u) (P.child u P.n-1) f ≺ʳ X) :
    ∃ V, Veneer (P.chosen m t u d z s) B V (P.n-1) f ∧ V ≺ʳ X := by
  let a := P.child u P.n-1
  have ap : a<i := w.ground.gap w.src ui
  have ua : u≤a := w.ground.start
  have ip := w.lt
  have l : a≤(P.capAt P.n m u).n := by rw [w.endCap.n];omega
  have j := (e.pre (take_pre _ _)).join l
  have mj := j.marked w.endCap.mark (by rw [join_take];exact mb)
  obtain ⟨l0,eq⟩ := Nat.exists_eq_add_of_le j.le
  have j0 := j
  generalize he : B.join (P.capAt P.n m u) a f = U at j0
  rw [eq] at j0
  obtain ⟨Z,v,pr,mz,vr⟩ := w.extract ua ap j0.chart (by rw [←he];exact mj)
  have len := j0.chart.len
  rw [w.endCap.n] at len
  have bg : Pre B Z := by
    have p : Pre B U := by rw [←he];exact B.join_pre _ _ _
    exact (show Pre B U.drop from by
      rw [←p.take_eq]
      exact take_pre_of_le _ (by omega)).trans pr
  have b : Emb ((P.actualTree m t u d z s).take (P.n-1)) B f := by
    rw [w.actualOld]
    have r := e.pre (take_pre _ (P.n-1))
    rw [w.endCap.takeOld (by omega : P.n-1<P.n)] at r;exact r
  have q := w.kin.qy
  have b' : Emb ((P.chosen m t u d z s).take (P.n-1)) B f := by
    rw [w.chosenPre.small q];exact b
  refine ⟨_,.join b' q w.marked mb,?_⟩
  have t0 := b.join (Nat.le_trans (Nat.sub_le _ _) w.trunk.start)
  have cover := w.trunk.detached.cover t0 (by rw [join_take];exact bg) v (by omega) (by
    intro x r _ sm
    rw [retarget_old (by have := sm.le;omega : x≤a),retarget_old (by have := sm.le;omega : x≤a),
      retarget_old (by have := sm.le;omega : x≤P.n-1)]
    exact .refl _)
  change B.join (P.capAt P.n m u) a f ≺ʳ X at rk
  rw [he] at rk
  exact (w.chosenPre.join q b').desc.weak.thenBelow ((cover.rank mz).thenBelow (vr.thenBelow rk))

theorem Loaded.tree (w : Loaded P Q m t u i k f g)
    (v : Piece P m t u i P.n d y z s) (n : Nat) :
    let S := Q.capAt (i+k) m (f u)
    ∃ V F, Veneer (P.chosen m t u d z s) (S.expand (n+1)) V (P.n-1) F ∧
      V ≺ʳ S ∧ (∀ x, x<u → f x=F x) ∧ F u=f i := by
  have c := w.sh
  let S := Q.capAt (i+k) m (f u)
  have ht : 1<S.top := by unfold S;rw [c.top];exact w.high
  have e' := w.oldCopy.comp ((c.live.slide c.mark).cut
    (by have : S.root<S.n := c.live.lt;omega : S.root≤S.n-1) (Nat.sub_le _ _)).emb
  change Emb (P.capAt P.n m u) (S.turn.take (S.n-1+S.w)) (move S.root S.w ∘ g) at e'
  rw [show S.n-1+S.w=S.turn.n-1 by rw [turn_n];have : 0<S.n := c.live.npos;omega] at e'
  have way : Chain S.turn 1 S.turn.n (move S.root S.w (g (P.child u P.n))) := by
    have y := (c.live.slide c.mark).emb.path (Nat.le_refl _) (by unfold S;rw [c.n];exact w.first :
      Chain S 1 S.n (g (P.child u P.n)))
    rw [move_ge (Nat.le_of_lt c.live.lt),←turn_n] at y;exact y
  have a : P.child u P.n-1<(P.capAt P.n m u).n := by
    rw [w.endCap.n];have := w.ground.gap w.pt w.ui;have := w.lastLt;omega
  have m0 := c.mark.turn c.live
  have rk := c.live.turn.keepSuffix m0 (by rw [c.live.turn_top];exact ht) e' a
    (by rw [Nat.sub_add_cancel (by have := w.child.gt;omega : 1≤P.child u P.n)];exact way) n
  have pr : Pre S.turn.drop (S.turn.expand n) := by
    rw [←expand_zero];exact S.turn.expand_pre (Nat.zero_le _)
  obtain ⟨V,tv,hv⟩ := v.recoverTree w.ui (e'.extend pr) (m0.expand _) rk
  change Veneer _ (S.turn.expand n) _ _ _ at tv
  rw [c.live.after_turn] at tv
  refine ⟨V,_,tv,hv.thenWeak (c.live.pump_eq 1).1,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,w.saved.old _ (Nat.le_of_lt hx),c.root,
      move_lt (w.loc.mono hx (Nat.le_of_lt w.length))]
  rw [Function.comp_apply,w.saved.old _ (Nat.le_refl _),c.root,move_self,c.width,w.loc.atEnd,
    Nat.add_sub_of_le (Nat.le_of_lt c.lt)]

end BM.Table
