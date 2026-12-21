import ParenFirstUse
/-!
Compare the translated occurrence first. The old left prefix is
then available in the common background before the new seam.
-/
namespace BM.Table
set_option autoImplicit false

def KeepsLeft {h : Nat} (W : Rule h) : Prop :=
  ∀ ⦃P Q U V : Table h⦄ ⦃a s p q g u d m⦄,
    Hinge P Q a s p q → P.Marked → Q.Marked → Q.n = q+g → W P Q a s p q g →
    Safe a s m u → 0 < m → 0 < d →
    Slide P U u d m → Slide Q V u d m →
    Hinge U V (a+d) s (p+d) (q+d) → U.Marked → V.Marked →
    Pre P U → P.n < u+d → W U V (a+d) s (p+d) (q+d) g

variable {h i j k l a b c p q v x y t r s z u d m g : Nat}
  {P Q U V : Table h} {W : Rule h}

theorem Joint.kept (w : Joint (reverseRule W) P Q a s p q g) (o : Arch P Q a s p q) (lift : KeepsLeft W) (late : q+g<Q.n) :
    Joint (reverseRule W) (P.blend Q) Q.turn (a+Q.w) s (p+Q.w) (q+Q.w) g := by
  have hp := o.marked w.markP
  have hq := w.markQ.turn o.liveQ
  have := w.endP
  have := w.fits
  have := o.safe.le
  have := w.left
  have := w.right
  have new : Hinge ((P.blend Q).take (p+g+Q.w)) (Q.turn.take (q+g+Q.w))
      (a+Q.w) s (p+Q.w) (q+Q.w) := by
    rw [show p+g+Q.w=p+Q.w+g by omega, show q+g+Q.w=q+Q.w+g by omega]
    exact o.second.keep _
  refine ⟨o.second,hp,hq,by rw [turn_n];omega,?_⟩
  rw [show p+Q.w+g=p+g+Q.w by omega,show q+Q.w+g=q+g+Q.w by omega]
  have hpq := w.size
  have len : (Q.take (q+g)).n=q+g := Nat.min_eq_left w.fits
  refine lift (w.keep g).flip (w.markQ.take _) (w.markP.take _)
    (Nat.min_eq_left w.endP) w.witness o.safe o.liveQ o.liveQ.wpos
    ((o.liveQ.slide w.markQ).cut (by omega) w.fits) (o.slide.cut (by omega) w.endP)
    new.flip (hq.take _) (hp.take _) ?_ ?_
  · refine ⟨by rw [len,take_n,turn_n];omega,?_⟩
    intro x hx r
    rw [len] at hx
    rw [Q.take_p hx,Q.turn.take_p (by omega : x≤q+g+Q.w),turn_old (by omega : x<Q.n)]
  rw [len,o.liveQ.root_w];exact late

theorem OpenJoint.keepStep (lift : KeepsLeft W) (w : OpenJoint W P Q) (hl : Q.Live) :
    P.Live ∧ Path (OpenJoint W) P.turn Q.turn := by
  obtain ⟨a,s,p,q,g,w,e⟩ := w
  refine ⟨w.live (by omega) hl,?_⟩
  by_cases cut : q < Q.root
  · exact .one ((w.inner e hl cut).openAt (by rw [turn_n];omega))
  have o := w.flip.outer (by have := w.size;omega) (w.live (by omega) hl) w.markP
    (by have v := (w.toHinge.roots (by omega) hl).symm.same (Nat.le_of_not_gt cut);have := v.2.le;have := v.1;have := w.left;omega)
  have ep : p+g<P.n := by have := w.size;omega
  exact .trans (.one ((w.reverse.kept o lift ep).reverse.openAt
    (by rw [blend_n];have := o.liveQ.root_w;have := o.safe.le;have := w.left;omega)))
    (.one ((w.reverse.first o ep).reverse.openAt (by rw [turn_n];omega)))

theorem OpenJoint.keepPath (lift : KeepsLeft W) (w : OpenJoint W P Q) (k : Nat) :
    Path (Attached W) (P.expand k) (Q.expand k) := by
  by_cases hl : Q.Live
  · have hp := (w.keepStep lift hl).1
    rw [hp.expand,hl.expand]
    have f := (Path.one w).pump Live hl (fun _ h => h.turn)
      (fun _ _ e h => OpenJoint.keepStep lift e h) k
    exact f.map Table.drop (fun _ _ d => .one d.drop)
  have hn : ¬P.Live := by
    obtain ⟨_,_,_,_,_,d,h⟩ := w
    exact fun a => hl (d.flip.live (by have := d.size;omega) a)
  rw [inert hl,inert hn]
  exact .one w.drop

variable [R : Rank h]

theorem Attached.keepRank (w : Attached W P Q) (lift : KeepsLeft W) (base : JointBound W) :
    P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    obtain ⟨a,s,p,q,g,w⟩ := w
    rcases Nat.eq_or_lt_of_le w.fits with f|f
    · exact base w.toHinge w.markP w.markQ f.symm (w.exact f.symm)
    apply Weak.of_terms
    intro k _
    have path := (w.openAt f).keepPath lift k
    exact path.bound id (expand_below (by omega : 0 < Q.n) k)
      (fun _ _ hj lt => ih _ lt hj)


end BM.Table
