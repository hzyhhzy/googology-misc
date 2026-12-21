import ParenFoldLast
namespace BM.Table
set_option autoImplicit false
variable {h i j k a b x y t r s m d u v z l : Nat} {P Q A B X Y : Table h}
variable {C G Z U V : Table h} {p q : Nat} {n c e : Nat} {f g : Nat → Nat}

theorem Receipt.outer (w : Receipt Q a m q z) (s : Slot P Q q h p q)
    (e : Q.n=q+z) (mq : Q.Marked) : Outer P Q q h p q := by
  have l : Q.Live := Nat.lt_of_lt_of_le w.row (w.live e)
  have h := l.root_le mq (w.live e)
  rw [e,w.use] at h
  exact s.outer (by have := w.gap;omega) l mq (Nat.le_trans h w.left)

theorem Receipt.opened (w : Receipt Q a m q z) (b : Fold P a m q p f)
    (o : Outer P Q q h p q) (e : Q.n=q+z) (mp : P.Marked) (hi : m<Q.top) :
    Guard foldRule P.turn (P.blend Q) q h p q z := by
  have short := o.short
  have lp := o.liveP
  have pp : p<P.n := by have := w.gap;have := o.size;omega
  have pre : Pre (P.take p) P.turn :=
    ⟨by rw [take_n,turn_n];omega,fun {_} k r => by
      rw [take_n] at k;rw [P.take_p (by omega),turn_old (by omega)]⟩
  apply (b.pre (P.take_pre p) (Nat.le_of_eq (Nat.min_eq_left b.bound).symm) |>.extend pre).guard _
    o.first (mp.turn lp) (o.marked mp) (by omega)
  refine ⟨w.pos,w.left,w.row,w.gap,?_,?_,?_⟩
  · intro i r hx lo hr h
    rw [o.old (by omega : i<Q.n)] at h ⊢;exact w.free hx lo hr h
  · intro r hr hm h
    rw [←e,o.seam,if_pos (by omega : r<Q.top),e] at h ⊢
    exact w.low hr hm h
  rw [←e,o.seam,if_pos hi,e,w.use]

theorem Outer.lowersAt (o : Outer P Q q h p q) : (P.blend Q).take Q.n=Q.lower := by
  have lt := o.short
  apply Table.ext (by rw [take_n,o.liveQ.lower_n];omega)
  intro i hi' hu r _ rh
  rw [take_n] at hu
  rw [(P.blend Q).take_p (by omega : i≤Q.n)]
  rcases Nat.eq_or_lt_of_le (by omega : i≤Q.n) with eq|le
  · rw [eq,o.seam,o.liveQ.lower_last,Table.seam,common_initial o.common o.safe.le]
  rw [o.old le,lower_old le]

variable [R : Rank h]
def FoldIH (Z : Table h) := ∀ ⦃X Y⦄, Y ≺ʳ Z → Guarded foldRule X Y → X ≼ʳ Y

theorem Receipt.high (w : Receipt Q a m q z) (b : Fold P a m q p f)
    (s : Slot P Q q h p q) (e : Q.n=q+z) (mp : P.Marked) (mq : Q.Marked) (hi : m<Q.top)
    (bound : Q ≼ʳ Z) (earlier : FoldIH Z) (k : Nat) : P.expand k ≺ʳ Z := by
  induction k generalizing P Q a p q f with
  | zero =>
    have o := w.outer s e mq
    have t := w.opened b o e mp hi
    have n : P.n=p+z := by have := s.size;omega
    have v := t.cut (Nat.le_refl _)
    rw [←e,←n,o.liveP.turn_take,o.lowersAt] at v
    have lt := ((o.liveQ.lower_pre (by omega : 0<1)).desc.weak.thenBelow
      (expand_below o.liveQ.npos 1)).thenWeak bound
    rw [expand_zero]
    have pre : Pre P.drop P.lower := by
      rw [←(Fall.lower o.liveP).drop]
      exact P.lower.take_pre _
    exact pre.desc.weak.thenBelow ((earlier lt v.guarded).thenBelow lt)
  | succ k ih =>
    have o := w.outer s e mq
    have t := w.opened b o e mp hi
    have v := (b.guard w s mp mq (Nat.le_of_eq e.symm)).second o fold_lifts
    have len : Q.turn.n=q+Q.w+z := by rw [turn_n];omega
    obtain ⟨F,b'⟩ := b.slide o.slide o.safe.le
    have raised := w.raise (o.liveQ.slide mq) o.safe.le (Nat.le_of_eq e.symm)
    have mid := ih raised b' v.toSlot len v.markP v.markQ (by rw [o.liveQ.turn_top];exact hi)
      (o.liveQ.turn_eq.1.trans bound)
    have path := (t.openAt (by have := o.short;omega)).path fold_lifts k
    rw [show k+1=1+k by omega,←o.liveP.expand_add]
    exact path.bound id mid (fun _ _ r lt => earlier lt r)

theorem fold_bound (d : Guarded foldRule P Q) : P ≼ʳ Q := by
  induction Q using (Below.wellFounded h).induction generalizing P with
  | h Q ih =>
    obtain ⟨c,s,p,q,z,w⟩ := d
    rcases Nat.eq_or_lt_of_le w.fits with e|e
    · obtain ⟨rfl,rfl,a,m,f,b,r⟩ := w.exact e.symm
      rcases Nat.eq_or_lt_of_le (r.live e.symm) with low|hi
      · exact r.exact b w.toSlot w.markQ e.symm low.symm
      apply Weak.of_terms
      intro k _
      exact r.high b w.toSlot e.symm w.markP w.markQ hi (.refl _) (fun _ _ lt u => ih _ lt u) k
    apply Weak.of_terms
    intro k _
    exact ((w.openAt e).path fold_lifts k).bound id (expand_below (by omega : 0<Q.n) k)
      (fun _ _ u lt => ih _ lt u)

end BM.Table
