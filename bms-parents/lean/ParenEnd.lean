import ParenPair
/-!
The first use can itself be the final controller. Above row one
its first edge survives in the seam. The extra copy at the end
is needed so that dropping the last column keeps that edge.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {q g : Nat} {Z : Table h}

theorem Early.arch (w : Early P Q a q g) (s : Hinge P Q a 1 a q)
    (e : Q.n = q+g) (mq : Q.Marked) : Arch P Q a 1 a q := by
  have l := w.live e
  have := w.gap
  have h := s.use e w
  have lt := l.root_le mq (show 1 ≤ Q.top from l)
  have := s.right
  exact s.outer (by omega) l mq (by omega)

theorem Early.opened (w : Early P Q a q g) (o : Arch P Q a 1 a q)
    (e : Q.n = q+g) (mp : P.Marked) (hi : 1 < Q.top) :
    Joint earlyRule P.turn (P.blend Q) a 1 a q g := by
  have short := o.short
  apply Early.joint _ o.first (mp.turn o.liveP) (o.marked mp) (by omega)
  have := w.gap
  have := o.size
  have ap : a < P.n := by omega
  refine ⟨w.pos,w.gap,?_,?_,?_,?_,?_⟩
  · rw [turn_old ap,o.old (by omega : q+1 < Q.n),w.tip]
  · rw [turn_old ap];exact w.small
  · intro r hr;rw [turn_old ap,w.clear r hr]
  · intro i hi hi';rw [o.old (by omega : i < Q.n)];exact w.free i hi hi'
  rw [←e,o.seam,if_pos hi,e,w.use]

theorem Arch.lowers (o : Arch P Q a 1 a q) (hi : 1 < Q.top) :
    (P.blend Q).take Q.n = Q.lower := by
  have cut : Q.root < a := by have := o.safe;unfold Safe at this;have := o.liveQ.pos;omega
  have lt := o.short
  apply Table.ext (by rw [take_n,o.liveQ.lower_n];omega)
  intro i hi' hu r _ _
  rw [take_n] at hu
  rw [(P.blend Q).take_p (by omega : i ≤ Q.n)]
  rcases Nat.eq_or_lt_of_le (by omega : i ≤ Q.n) with eq|le
  · rw [eq,o.seam,o.liveQ.lower_last,Table.seam,o.fixed (.inl cut)]
  rw [o.old le,lower_old le]

theorem Live.turn_take (l : P.Live) : P.turn.take P.n = P.lower := by
  apply Table.ext (by rw [take_n,turn_n,l.lower_n];omega)
  intro i _ hi r _ _
  rw [take_n] at hi
  rw [P.turn.take_p (by omega : i ≤ P.n)]
  rcases Nat.eq_or_lt_of_le (by omega : i ≤ P.n) with eq|le
  · rw [eq,l.turn_seam,l.lower_last]
  rw [turn_old le,lower_old le]

variable [R : Rank h]

def EarlyIH (Z : Table h) := ∀ ⦃X Y⦄, Y ≺ʳ Z → Attached earlyRule X Y → X ≼ʳ Y

theorem Early.high (w : Early P Q a q g) (s : Hinge P Q a 1 a q)
    (e : Q.n = q+g) (mp : P.Marked) (mq : Q.Marked) (hi : 1 < Q.top)
    (bound : Q ≼ʳ Z) (earlier : EarlyIH Z) (k : Nat) : P.expand k ≺ʳ Z := by
  induction k generalizing P Q a q with
  | zero =>
    have o := w.arch s e mq
    have t := w.opened o e mp hi
    have n : P.n = a+g := by have := s.size;omega
    have v := t.cut (Nat.le_refl _)
    rw [←e,←n,o.liveP.turn_take,o.lowers hi] at v
    have lt := ((o.liveQ.lower_pre (by omega : 0 < 1)).desc.weak.thenBelow
      (expand_below o.liveQ.npos 1)).thenWeak bound
    rw [expand_zero]
    have pre : Pre P.drop P.lower := by
      rw [←(Fall.lower o.liveP).drop]
      exact P.lower.take_pre _
    exact pre.desc.weak.thenBelow ((earlier lt v.guarded).thenBelow lt)
  | succ k ih =>
    have o := w.arch s e mq
    have t := w.opened o e mp hi
    have v := (w.joint s mp mq (Nat.le_of_eq e.symm)).second o early_lifts
    have len : Q.turn.n = q+Q.w+g := by rw [turn_n];omega
    have raised := (v.exact len).2.2
    have mid := ih raised v.toHinge len v.markP v.markQ (by rw [o.liveQ.turn_top];exact hi)
      (o.liveQ.turn_eq.1.trans bound)
    have path := (t.openAt (by have := o.short;omega)).path early_lifts k
    rw [show k+1=1+k by omega,←o.liveP.expand_add]
    exact path.bound id mid (fun _ _ r lt => earlier lt r)

theorem early_bound (d : Attached earlyRule P Q) : P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    obtain ⟨a,s,p,q,g,w⟩ := d
    rcases Nat.eq_or_lt_of_le w.fits with e|e
    · obtain ⟨rfl,rfl,data⟩ := w.exact e.symm
      have hi : 0 < Q.top := data.live e.symm
      by_cases low : Q.top = 1
      · exact data.single w.toHinge e.symm low w.markQ
      apply Weak.of_terms
      intro k _
      exact data.high w.toHinge e.symm w.markP w.markQ (by omega) (.refl _)
        (fun _ _ lt u => ih _ lt u) k
    apply Weak.of_terms
    intro k _
    exact ((w.openAt e).path early_lifts k).bound id (expand_below (by omega : 0 < Q.n) k)
      (fun _ _ u lt => ih _ lt u)

end BM.Table
