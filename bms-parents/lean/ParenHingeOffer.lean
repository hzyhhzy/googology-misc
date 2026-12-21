import ParenHingeDesc
/-!
A strong column in the supplying prefix may only cover
the requested higher parents. Give it the exact high rows
before applying the high-row comparison.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

variable [R : Rank h]

theorem Hinge.liftOffer (w : Hinge P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (ha : 0<a) (hs : 0<s) (md : Y.Marked) (offer : Offer Y X (s-1) k)
    (up : Emb Y (Q.take a) f) (last : f Y.n=a)
    (b : Rebase X (P.take p) Y.n a f) (low : Mask (X.take Y.n) (P.take a) (s-1) f)
    (back : Chain Y s (Y.p Y.n s) (X.p Y.n s)) : P ≼ʳ Q := by
  have aq := w.right
  have al := Nat.le_trans aq w.ge
  have qn : (Q.take a).n=a := Nat.min_eq_left al
  have pn : (P.take a).n=a := Nat.min_eq_left (Nat.le_trans w.left w.le)
  let U := Y.clad (Q.take a) (s-1) f
  have un : U.n=a := qn
  have ft := last.trans qn.symm
  have mu : U.Marked := up.clad_marked ft (s-1) md (mq.take _)
  have mask : Mask Y U (s-1) f := up.clad_mask ft _
  let V := P.stitch U p
  have e : Hinge P V a s p a := by
    suffices Hinge P V a s p U.n by rwa [un] at this
    apply w.detached.hinge (Nat.le_of_eq un.symm)
    intro i r safe
    have h := safe.le
    unfold U;rw [clad_fixed _ _ (by omega : i≤(Q.take a).n)
      (by rw [qn];unfold Safe at safe;omega),Q.take_p h,w.fixed safe]
  have vf : V.take a=U := by
    have a := (P.stitch_pre U p).take_eq
    rw [un] at a;exact a
  have br : Chain V s (V.p a s) (P.p a s) := by
    have t := mask.path (Y.le Y.n s) back
    have vs := mask.exact (by omega : s-1<s)
    have ps := low.exact (by omega : s-1<s)
    rw [un] at vs
    rw [pn,P.take_p (Nat.le_refl _),take_n,Nat.min_eq_left b.source,
      X.take_p (Nat.le_refl _)] at ps
    rw [←vs,←ps] at t
    have h := (P.stitch_pre U p)
    rw [←h.eq (by omega : a≤U.n)]
    exact t.pre h (Nat.le_trans (U.le _ _) (Nat.le_of_eq un.symm))
  have mv := e.flip.marked mp (by rw [vf];exact mu) br
  have lo : P ≼ʳ V := by
    refine Joint.rank (W:=grantRule) (g:=0) (a:=a) (s:=s) (p:=p) (q:=a) ?_ grant_lifts grant_bound
    refine ⟨e,mp,mv,e.ge,?_⟩
    change grantRule (P.take p) (V.take a) a s p a 0
    rw [vf]
    exact ⟨rfl,un,_,_,k,f,md,offer,mask,b,by rw [take_take,Nat.min_eq_right w.left];exact low⟩
  have bg : Emb (V.take a) (Q.take q) id := by
    rw [vf]
    exact (up.clad_emb ft (s-1)).extend (take_pre_of_le _ aq)
  exact lo.trans (((e.flip.trans w).emb bg (fun _ _ => rfl)).rank mq)

theorem Crown.offer (w : Crown P i m t) (st : P.Standard) (lt : P.p i m<t) :
    Offer (P.capAt i m t) P (m-1) P.n := by
  have e := w.row
  apply w.mark.offer st (by rw [w.n];exact w.le)
  · rw [w.n]
    exact (show Diff (P.take i) (P.capAt i m t) i m from
      ⟨by have := w.lt;omega,Nat.le_of_eq w.nt.symm,Nat.le_of_eq w.n.symm,
        fun _ hi _ => by rw [w.prior hi,P.take_p (Nat.le_of_lt hi)],
        fun _ hr => by rw [w.beforeRow hr,P.take_p (Nat.le_refl _)],
        by rw [w.hit,P.take_p (Nat.le_refl _)];exact lt⟩).lex
  rw [w.n]
  exact ⟨(P.take i).weaken_common m t |>.flip,fun _ hr => by
    rw [w.nt,w.n,w.beforeRow (by omega),P.take_p (Nat.le_refl _)]⟩

omit R in
theorem Crown.oldBack (w : Crown P i m t) (o : P.Ordinary) (lt : P.p i m<t) :
    Chain (P.capAt i m t) m ((P.capAt i m t).p (P.capAt i m t).n m)
      (P.p (P.capAt i m t).n m) := by
  rw [w.n,w.hit]
  exact (o.route w.row w.le (.one _ _ _) w.path (Nat.le_of_lt lt)).same fun _ _ hi =>
    w.prior (Nat.lt_of_le_of_lt hi w.lt) _

end BM.Table
