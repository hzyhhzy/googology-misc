import ParenProjectSafe
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}


theorem Slot.recut (w : Slot P Q a h p q) (mp : P.Marked) (x0 : p≤x) (eq : x+q=y+p)
    (cut : Wall P a x) : Slot P Q a h x y := by
  have n := cut.le;have g := w.size
  refine ⟨cut.base,by have := w.right;omega,n,by omega,by omega,fun e => w.fixed e,?_⟩
  intro u hu n' r hr
  have e := w.tail (by omega : 0<x-p+u) (by omega) r hr
  rw [show p+(x-p+u)=x+u by omega,show q+(x-p+u)=y+u by omega] at e
  rcases e with l|⟨v,hv,f,t⟩
  · exact .inl l
  have z : x<p+v := by
    apply Nat.lt_of_not_ge
    intro l
    have := cut.limit mp (by omega : x<x+u) (by omega) hr (by omega)
    have := w.left;omega
  exact .inr ⟨p+v-x,by omega,by omega,by omega⟩

theorem Slot.rootGuard (w : Slot P Q a s p q) (mp : P.Marked) (mq : Q.Marked)
    (_hi : 0<i) (ia : i≤a) (h : Wall P i p) (old : Watch P i t) (tp : t≤p)
    (one : P.p i 1=Q.p i 1) : RootGuard P Q i t q p q := by
  refine w.hinge.guardRoot mp mq ia h old tp (Nat.le_refl _) one
    (fun _ _ l _ _ _ => l) ?_
  intro x r m hx n hr hit _ e
  rcases Nat.eq_or_lt_of_le ia with eq|lt
  · have l := w.flip.detached.safe hx n (by omega : 0<r) (by rw [hit];exact Nat.le_trans ia w.right)
    rw [hit] at l
    exact w.fixed (l.lower (Nat.le_of_lt e))
  exact w.fixed (.inl lt)

theorem ProjectPart.innerBed (w : ProjectPart P Q x Y Z U C G d)
    (z : Bed P i x) (ia : i≤G.root) (e : Z=P.take x) (v : Transmitted Z U G.root G.top)
    (sc : Screen Q i U.n) (mq : Q.Marked) (s0 : Slot P Q b s x U.n) (ib : i≤b) :
    Bed Q i U.n := by
  have g := s0.rootGuard w.mp mq z.pos ib z.wall z.watch (Nat.le_refl _) (w.rootEq ia)
  have u := w.block z.pos ia (fun _ l r => z.line l (Nat.le_trans r (Nat.le_of_lt w.anchor)))
    (w.shape.test w.toGateSource z.toLocalBlock.test) (fun _ => sc)
  exact ⟨u,g.right,g.watch (fun _ l h => w.safe e v z.pos ia h l)⟩

theorem GateInput.innerFit (v : GateInput P x f Y) (w : GateSource P x Y C G d)
    (z : Bed P i x) (ia : i≤G.root) (eq : f i=x) : Fits (P.take x) C i :=
  v.fit w z.pos ia (Nat.le_of_eq eq.symm) (z.screen (Nat.lt_of_le_of_lt ia w.anchor)).2

theorem Casting.innerBed (w : Casting P x Y Z C G d x f) (z : Bed P i x)
    (ia : i≤G.root) (eq : f i=x) (endZ : Z=P.take x) :
    Bed (P.stitch (Z.quotient G d) x) i (Z.quotient G d).n := by
  have fit := w.input.innerFit w.toGateSource z ia eq
  have e : Fits Z C i := by rw [endZ];exact fit
  exact w.part.innerBed z ia endZ w.pilot.transmit (w.view.screen w.slot.pre (w.pilot.fitAt ia e))
    w.slot.mq w.slot.toSlot ia

end BM.Table
