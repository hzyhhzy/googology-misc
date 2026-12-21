import ParenArch
/-!
A local comparison in the more general continuation. Both
markedness hypotheses are supplied independently.
-/
namespace BM.Table
set_option autoImplicit false

structure Joint {h : Nat} (W : Rule h) (P Q : Table h) (a s p q g : Nat) : Prop
    extends Hinge P Q a s p q where
  markP : P.Marked
  markQ : Q.Marked
  fits : q+g ≤ Q.n
  witness : W (P.take (p+g)) (Q.take (q+g)) a s p q g

def Attached {h : Nat} (W : Rule h) (P Q : Table h) :=
  ∃ a s p q g, Joint W P Q a s p q g

def OpenJoint {h : Nat} (W : Rule h) (P Q : Table h) :=
  ∃ a s p q g, Joint W P Q a s p q g ∧ q+g < Q.n

def StableRule {h : Nat} (W : Rule h) : Prop :=
  ∀ ⦃P Q U V : Table h⦄ ⦃a s p q g u d m⦄,
    Hinge P Q a s p q → P.Marked → Q.Marked → Q.n = q+g → W P Q a s p q g →
    Safe a s m u → 0 < m → 0 < d →
    Slide P U u d m → Slide Q V u d m →
    Hinge U V (a+d) s (p+d) (q+d) → U.Marked → V.Marked →
    W U V (a+d) s (p+d) (q+d) g

variable {h i j k l a b c p q v x y t r s z u d m g : Nat}
  {P Q U V : Table h} {W : Rule h}

namespace Joint

theorem endP (w : Joint W P Q a s p q g) : p+g ≤ P.n := by
  have := w.fits
  have := w.size
  omega

theorem exact (w : Joint W P Q a s p q g) (eq : Q.n = q+g) : W P Q a s p q g := by
  have f := w.witness
  have := w.size
  rw [take_all _ (by omega : P.n ≤ p+g),take_all _ (by omega : Q.n ≤ q+g)] at f
  exact f

theorem cut (w : Joint W P Q a s p q g) (hz : g ≤ z) :
    Joint W (P.take (p+z)) (Q.take (q+z)) a s p q g := by
  refine ⟨w.keep z,w.markP.take _,w.markQ.take _,by rw [take_n];have := w.fits;omega,?_⟩
  rw [take_take,take_take,Nat.min_eq_right (by omega : p+g ≤ p+z),
    Nat.min_eq_right (by omega : q+g ≤ q+z)]
  exact w.witness

theorem drop (w : Joint W P Q a s p q g) (e : q+g < Q.n) :
    Joint W P.drop Q.drop a s p q g := by
  have := w.size
  refine ⟨w.toHinge.drop (by omega),w.markP.take _,w.markQ.take _,by rw [drop_n];omega,?_⟩
  rw [take_drop (by omega : p+g < P.n),take_drop e]
  exact w.witness

theorem second (w : Joint W P Q a s p q g) (o : Arch P Q a s p q) (lift : StableRule W) :
    Joint W (P.blend Q) Q.turn (a+Q.w) s (p+Q.w) (q+Q.w) g := by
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
  exact lift (w.keep g) (w.markP.take _) (w.markQ.take _) (Nat.min_eq_left w.fits)
    w.witness o.safe o.liveQ o.liveQ.wpos
    (o.slide.cut (by omega) w.endP) ((o.liveQ.slide w.markQ).cut (by omega) w.fits)
    new (hp.take _) (hq.take _)

theorem first (w : Joint W P Q a s p q g) (o : Arch P Q a s p q) (e : q+g < Q.n) :
    Joint W P.turn (P.blend Q) a s p q g := by
  have := w.size
  have := o.short
  refine ⟨o.first,w.markP.turn o.liveP,o.marked w.markP,by omega,?_⟩
  have eq : (P.blend Q).take (q+g) = Q.take (q+g) :=
    take_same _ (by omega) (by omega) fun _ hj => o.old (by omega)
  rw [take_turn (by omega : p+g < P.n),eq]
  exact w.witness

theorem inner (w : Joint W P Q a s p q g) (e : q+g < Q.n)
    (hl : Q.Live) (hu : q < Q.root) : Joint W P.turn Q.turn a s p q g := by
  have := w.size
  refine ⟨w.inner_turn (by omega) hl hu,w.markP.turn (w.live (by omega) hl),
    w.markQ.turn hl,by rw [turn_n];omega,?_⟩
  rw [take_turn (by omega : p+g < P.n),take_turn e]
  exact w.witness

end Joint
theorem Joint.openAt (w : Joint W P Q a s p q g) (e : q+g < Q.n) :
    OpenJoint W P Q := ⟨_,_,_,_,_,w,e⟩

theorem Joint.guarded (w : Joint W P Q a s p q g) : Attached W P Q :=
  ⟨_,_,_,_,_,w⟩

theorem Hinge.outer (w : Hinge P Q a s p q) (e : q < Q.n)
    (hl : Q.Live) (hm : Q.Marked) (hu : Q.root ≤ q) : Arch P Q a s p q :=
  ⟨w,e,hl,hm,((w.roots e hl).symm.same hu).2⟩

theorem OpenJoint.step (lift : StableRule W) (w : OpenJoint W P Q) (hl : Q.Live) :
    P.Live ∧ Path (OpenJoint W) P.turn Q.turn := by
  obtain ⟨a,s,p,q,g,w,e⟩ := w
  refine ⟨w.live (by omega) hl,?_⟩
  by_cases cut : q < Q.root
  · exact .one ((w.inner e hl cut).openAt (by rw [turn_n];omega))
  have o := w.outer (by omega) hl w.markQ (by omega)
  exact .trans (.one ((w.first o e).openAt (by have := o.short;omega)))
    (.one ((w.second o lift).openAt (by rw [turn_n];omega)))

theorem OpenJoint.drop (w : OpenJoint W P Q) : Attached W P.drop Q.drop := by
  obtain ⟨_,_,_,_,_,d,h⟩ := w
  exact (d.drop h).guarded

theorem OpenJoint.path (lift : StableRule W) (w : OpenJoint W P Q) (k : Nat) :
    Path (Attached W) (P.expand k) (Q.expand k) := by
  by_cases hl : Q.Live
  · have hp := (w.step lift hl).1
    rw [hp.expand,hl.expand]
    have f := (Path.one w).pump Live hl (fun _ h => h.turn)
      (fun _ _ e h => OpenJoint.step lift e h) k
    exact f.map Table.drop (fun _ _ d => .one d.drop)
  have hn : ¬P.Live := by
    obtain ⟨_,_,_,_,_,d,h⟩ := w
    exact fun a => hl (d.flip.live (by have := d.size;omega) a)
  rw [inert hl,inert hn]
  exact .one w.drop

variable [R : Rank h]

def JointBound (W : Rule h) : Prop :=
  ∀ ⦃P Q a s p q g⦄, Hinge P Q a s p q → P.Marked → Q.Marked → Q.n = q+g →
    W P Q a s p q g → P ≼ʳ Q

theorem Attached.rank (w : Attached W P Q) (lift : StableRule W) (base : JointBound W) :
    P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    obtain ⟨a,s,p,q,g,w⟩ := w
    rcases Nat.eq_or_lt_of_le w.fits with f|f
    · exact base w.toHinge w.markP w.markQ f.symm (w.exact f.symm)
    apply Weak.of_terms
    intro k _
    have path := (w.openAt f).path lift k
    exact path.bound id (expand_below (by omega : 0 < Q.n) k)
      (fun _ _ hj lt => ih _ lt hj)

theorem Joint.rank (w : Joint W P Q a s p q g) (lift : StableRule W) (base : JointBound W) :
    P ≼ʳ Q := Attached.rank w.guarded lift base

omit R in
theorem StableRule.reverse (lift : StableRule W) : StableRule (reverseRule W) := by
  intro P Q U V a s p q g u d m slot mp mq len data safe pm pd lp lq new mu mv
  exact lift slot.flip mq mp (by have := slot.size;omega) data safe pm pd
    lq lp new.flip mv mu

omit R in
theorem Joint.reverse (w : Joint W P Q a s p q z) :
    Joint (reverseRule W) Q P a s q p z :=
  ⟨w.flip,w.markQ,w.markP,w.endP,w.witness⟩

def JointEqual (W : Rule h) : Prop :=
  ∀ ⦃P Q a s p q g⦄, Hinge P Q a s p q → P.Marked → Q.Marked → Q.n = q+g →
    W P Q a s p q g → P ≈ʳ Q

theorem Joint.equal (w : Joint W P Q a s p q z) (lift : StableRule W) (base : JointEqual W) :
    P ≈ʳ Q := by
  refine ⟨w.rank lift ?_,w.reverse.rank lift.reverse ?_⟩
  · intro P Q a s p q g d mp mq len data
    exact (base d mp mq len data).1
  intro P Q a s p q g d mp mq len data
  exact (base d.flip mq mp (by have := d.size;omega) data).2

end BM.Table
