import BMRepeat
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b p q v x y t r s u d m : Nat} {P Q U V : Table h}

theorem Slot.lower_pair (w : Slot P Q a h p q) (ht : q < Q.n) (hl : Q.Live) :
    Slot P.lower Q.lower a h p q := by
  have hp := w.live ht hl
  have hn := w.size
  have := w.left
  have := w.right
  refine ⟨w.left,w.right,by rw [hp.lower_n];omega,by rw [hl.lower_n];omega,
    by rw [hp.lower_n,hl.lower_n,w.len],?_,?_⟩
  · intro i r hi
    have := hi.le
    rw [lower_old (by omega : i < P.n),lower_old (by omega : i < Q.n),w.fixed hi]
  intro u hu hv r hr
  rw [hl.lower_n] at hv
  rcases Nat.eq_or_lt_of_le hv with e|e
  · rw [show p+u=P.n by omega,e,hp.lower_last,hl.lower_last,seam,seam,w.top ht]
    by_cases hm : r < Q.top
    · rw [if_pos hm,if_pos hm];exact w.last ht hr
    rw [if_neg hm,if_neg hm]
    by_cases b : q < Q.root
    · obtain ⟨v,hu',he,hq,_⟩ := w.inner_roots ht hl b
      rw [he,hq]
      exact w.tail hu' (by have := hl.lt;omega) _ hr
    obtain ⟨eq,safe⟩ := (w.roots ht hl).symm.same (by omega)
    rw [←eq,common_initial w.common safe.le]
    exact .fixed (.inl (Nat.lt_of_lt_of_le (Q.lt hl.pos _) safe.le))
  rw [lower_old (by omega : p+u < P.n),lower_old e]
  exact w.tail hu hv r hr

namespace Repeat

theorem lower (w : P.Repeat Q a p) (hl : Q.Live) (e : Q.Reg a p) :
    P.lower.Repeat Q.lower a p :=
  w.renewed hl e (w.lower_pair w.nt hl) w.markQ.lower_table
    (take_lower (by have := w.nt;have := w.size;omega) (w.live w.nt hl))
    (take_lower w.active hl) (Nat.le_of_eq hl.lower_n.symm)
    (fun _ hi => lower_old hi _) (hl.lower_last _)

theorem second (w : P.Repeat Q a p) (o : Outer P Q a h p a) :
    (P.blend Q).Repeat Q.turn (a+Q.w) (p+Q.w) := by
  have hl := o.liveQ
  have := w.lenpos
  have := w.active
  have := o.safe.le
  have := w.size
  have := hl.root_w
  refine ⟨o.second,w.markQ.turn hl,by omega,by rw [turn_n];omega,?_,?_⟩
  · apply take_same _ (by rw [blend_n];omega) (by rw [turn_n];omega)
    intro i hi r
    by_cases old : i ≤ a+Q.w
    · exact common_initial o.second.common old r
    let x := i-Q.w
    have hx : Q.root < x := by unfold x;omega
    have hx' : x ≤ p := by unfold x;omega
    rw [show i=x+Q.w by unfold x;omega,o.copy hx (by omega),hl.turn_copy hx (by omega),
      common_initial w.equal hx']
  have c := (hl.slide w.markQ).emb.path w.active w.entered
  rw [move_ge (by omega : Q.root ≤ p+1),move_ge (by omega : Q.root ≤ a+1),
    show p+1+Q.w=p+Q.w+1 by omega,show a+1+Q.w=a+Q.w+1 by omega] at c
  exact c

theorem steps (w : P.Repeat Q a p) (hl : Q.Live) (e : Q.Reg a p) :
    Path Stable P.turn Q.turn := by
  have := w.size
  have := w.nt
  have := w.active
  have eh := take_turn (by omega : p < P.n)
  have hm := w.markQ.turn hl
  by_cases cut : a < Q.root
  · have t := w.renewed hl e (w.inner_turn w.nt hl cut) hm eh
      (take_turn w.active) (by rw [turn_n];omega)
      (fun _ hi => turn_old hi _) (hl.turn_seam _)
    exact .one ⟨_,_,t,.inl (by rw [turn_n];have := hl.wpos;omega)⟩
  have o := w.outer w.nt hl w.markQ (by omega)
  have ho := o.short
  have eq : (P.blend Q).take p = Q.take p :=
    take_same _ (by omega) (by omega) (fun _ hi => o.old (by omega))
  have t := w.renewed hl e o.first (o.marked w.markP) eh eq (by omega)
    (fun _ hi => o.old hi _) (by rw [o.seam,seam,o.fixed (o.safe.lower hl)])
  have hw := hl.root_w
  exact .trans (.one ⟨_,_,t,.inl (by omega)⟩)
    (.one ⟨_,_,w.second o,.inr (.inr (by rw [hl.turn_root];omega))⟩)

end Repeat
end BM.Table
