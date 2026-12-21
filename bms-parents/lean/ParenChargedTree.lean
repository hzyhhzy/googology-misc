import ParenCharged
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


variable {F G' : Nat → Nat}

namespace Charged
variable [R : Rank h] (w : Charged P Q A m t u i k f F g)
include w

theorem refill :
    Renovate Q ((Q.capAt (i+k) m (F u)).expand 1) (i+k) m := by
  have c := w.sh
  let S := Q.capAt (i+k) m (F u)
  have b : i+k≤(S.expand 1).n := by
    unfold S;rw [c.live.expand_n,c.n,Nat.one_mul];have := c.live.wpos;omega
  have pc : Crown P i m t := ⟨w.mp,w.pos,Nat.lt_trans w.early w.ui,w.loc.source,
    w.row,w.height,w.fromT w.pt⟩
  have low := w.loc.toChart.toEmb.lowCover (Q:=S.expand 1) (m:=m) w.loc.source
    (by rw [w.loc.atEnd];exact b)
    (by rw [w.loc.atEnd];exact fun {_ _} h => w.agree h)
  have y : Provision P (S.expand 1) i m f := by
    refine ⟨w.good.standard,Nat.lt_trans w.pos pc.lt,w.loc.source,w.row,
      .inr ⟨t,pc,w.weak w.pt w.ui,low.cap pc ?_⟩⟩
    have len : u≤(P.take u).n := by rw [take_n];have := w.length;omega
    have a := w.first.path len (w.link.cut (P.take_pre _) len)
    rw [w.loc.atEnd,w.sameOld t w.early]
    have seam := c.live.expand_seam (Nat.zero_lt_succ 0) m
    rw [c.n,Table.seam,if_neg (by rw [c.top];omega : ¬m<(Q.capAt (i+k) m (F u)).top),c.root,c.prior c.lt] at seam
    apply Chain.step
    unfold S
    rw [seam]
    have step := a.next (Nat.ne_of_gt (w.first.mono w.early len))
    exact step.same fun x _ hx => by
      have := Q.le (F u) m
      have := c.lt
      rw [expand_old (by rw [c.n];omega : x<(Q.capAt (i+k) m (F u)).n),c.prior (by omega : x<i+k)]
  refine ⟨w.loc.target,b,fun {x r} hx => (w.agree (x:=x) (r:=r) (by have := c.lt;have := w.high;unfold Safe at hx;omega)).symm,?_⟩
  intro U B a b s ma mb
  have p := y
  rw [←b.take_eq] at p
  exact p.apply s ma mb w.loc.atEnd (by rw [a.take_eq];exact w.loc.toRebase)
    (by rw [←a.small w.loc.target];exact w.loc.maskAt)


theorem tree (v : Piece P m t u i P.n d y z s)
    (r : Slot (P.actualTree m t u d z s) A u m (P.n-1) i) (n : Nat) :
    let S := Q.capAt (i+k) m (F u)
    ∃ V H, Veneer (P.chosen m t u d z s) (S.expand (n+1)) V (P.n-1) H ∧
      V ≺ʳ S ∧ (∀ x, x<u → f x=H x) ∧ H u=f i := by
  have c := w.sh
  let S := Q.capAt (i+k) m (F u)
  have ht : 1<S.top := by unfold S;rw [c.top];exact w.high
  have e : HeldTail A S u m i S.n F g := by
    change HeldTail A S u m i (Q.capAt (i+k) m (F u)).n F g
    rw [c.n];exact w.held.cap w.ua c w.high
  have t0 := e.lift w.ua (c.live.slide c.mark).emb (Nat.le_refl _)
  change HeldTail A S.turn u m i (move S.root S.w S.n) (move S.root S.w ∘ F)
    (move S.root S.w ∘ g) at t0
  have eq : move S.root S.w S.n=S.turn.n := by
    rw [move_ge (Nat.le_of_lt c.live.lt),turn_n]
  obtain ⟨V,tv,hv⟩ := t0.supply w.ui w.up w.rep.det r v.chosenPre v.kin.qy w.rep.my
    c.live.turn (c.mark.turn c.live) (by rw [c.live.turn_top];exact ht) eq n
  rw [c.live.after_turn] at tv
  refine ⟨V,_,tv,hv.thenWeak (c.live.pump_eq 1).1,?_,?_⟩
  · intro x hx
    have d : u≤(P.take u).n := by rw [take_n];have := w.length;omega
    unfold S
    rw [Function.comp_apply,w.sameOld _ hx,c.root,move_lt (w.first.mono hx d)]
  unfold S
  rw [Function.comp_apply,c.root,move_self,c.width,w.loc.atEnd,Nat.add_sub_of_le (Nat.le_of_lt c.lt)]

end Charged

end BM.Table
